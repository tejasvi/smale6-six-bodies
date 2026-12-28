import numpy as np


def _div(ar, ai, br, bi):
    """quotient of complex numbers in Smith's form, real numbers only, so that every step is one IEEE operation"""
    c = np.abs(br) >= np.abs(bi)
    p, q = np.where(c, br, bi), np.where(c, bi, br)
    r = q / p
    den = p + q * r
    return np.where(c, ar + ai * r, ar * r + ai) / den, np.where(c, ai - ar * r, ai * r - ar) / den


def _program(sysm):
    """the nodes in order, or None for a system of another form (more than 8 unknowns, other operations): there the numpy step stays"""
    Bd = getattr(sysm, 'Bd', None)
    if Bd is None or sysm.n > 8: return None
    outs = list(sysm.F) + [o for row in sysm.J for o in row]
    if any(o is None for o in outs): return None
    need, stack = set(), list(outs)
    while stack:
        v = stack.pop()
        if v in need: continue
        need.add(v)
        t = Bd.nodes[v]
        if t[0] in ('add', 'sub', 'mul'): stack += [t[1], t[2]]
        elif t[0] in ('neg', 'rcp'): stack.append(t[1])
        elif t[0] == 'smul': stack.append(t[2])
    prog = [(v, Bd.nodes[v]) for v in sorted(need)]
    if any(t[0] not in OPS or (t[0] == 'fv' and t[1] >= sysm.n) for _, t in prog): return None
    return prog, outs


OPS = ('fv', 'pv', 'cst', 'add', 'sub', 'neg', 'mul', 'smul', 'rcp')
_PROG = {}


def newton(numpy_step, sysm, z, pv, iters=6):
    """Newton steps for F = 0 at many points at once: elimination with the largest |re| + |im| as pivot, every operation in one fixed order"""
    hit = _PROG.get(id(sysm))
    if hit is None or hit[0] is not sysm: hit = _PROG[id(sysm)] = (sysm, _program(sysm))
    if hit[1] is None or iters < 1: return numpy_step(sysm, z, pv, iters)
    prog, outs = hit[1]
    n, ONE = sysm.n, sysm.Bd.ONE
    shp = np.broadcast(*z, *[np.asarray(p) for p in pv]).shape
    P = int(np.prod(shp, dtype=int)) if shp else 1
    col = lambda x: np.array(np.broadcast_to(np.asarray(x, dtype=complex), shp).reshape(-1))
    Z = [col(x) for x in z]; zr, zi = np.array([x.real for x in Z]), np.array([x.imag for x in Z])
    npv = max([t[1] + 1 for _, t in prog if t[0] == 'pv'] or [0]); Q = [col(pv[k]) for k in range(npv)]
    err = 0.0
    with np.errstate(all='ignore'):
        for _ in range(iters):
            R = {}
            for v, t in prog:
                o = t[0]
                if o == 'fv': x = (zr[t[1]], zi[t[1]])
                elif o == 'pv': x = (Q[t[1]].real, Q[t[1]].imag)
                elif o == 'cst': x = (np.full(P, t[1] / ONE), np.full(P, t[2] / ONE))
                elif o == 'smul': k = float(t[1]); a = R[t[2]]; x = (k * a[0], k * a[1])
                else:
                    a = R[t[1]]
                    if o == 'neg': x = (-a[0], -a[1])
                    elif o == 'rcp': x = _div(np.ones(P), np.zeros(P), a[0], a[1])
                    else:
                        b = R[t[2]]
                        if o == 'add': x = (a[0] + b[0], a[1] + b[1])
                        elif o == 'sub': x = (a[0] - b[0], a[1] - b[1])
                        elif o == 'mul': x = (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
                        else: raise KeyError(o)
                R[v] = x
            br, bi = np.array([R[o][0] for o in outs[:n]]), np.array([R[o][1] for o in outs[:n]])
            Ar = np.array([R[o][0] for o in outs[n:]]).reshape(n, n, P); Ai = np.array([R[o][1] for o in outs[n:]]).reshape(n, n, P)
            q = np.arange(P)
            for k in range(n):
                c = np.abs(Ar[k:, k]) + np.abs(Ai[k:, k]); c = np.where(np.isnan(c), np.where(np.arange(n - k)[:, None] == 0, np.inf, -1.0), c)
                piv = k + np.argmax(c, axis=0)
                if (c[piv - k, q] == 0.0).any(): raise np.linalg.LinAlgError('Singular matrix')
                for M in (Ar, Ai): t = M[k].copy(); s = M[piv, :, q].T.copy(); M[k] = s; M[piv, :, q] = t.T
                for M in (br, bi): t = M[k].copy(); s = M[piv, q].copy(); M[k] = s; M[piv, q] = t
                for r in range(k + 1, n):
                    fr, fi = _div(Ar[r, k], Ai[r, k], Ar[k, k], Ai[k, k])
                    for c_ in range(k + 1, n):
                        xr, xi = Ar[k, c_], Ai[k, c_]
                        Ar[r, c_] -= fr * xr - fi * xi; Ai[r, c_] -= fr * xi + fi * xr
                    br[r] -= fr * br[k] - fi * bi[k]; bi[r] -= fr * bi[k] + fi * br[k]
            dr, di = np.zeros((n, P)), np.zeros((n, P))
            for k in range(n - 1, -1, -1):
                sr, si = br[k].copy(), bi[k].copy()
                for c_ in range(k + 1, n):
                    xr, xi = Ar[k, c_], Ai[k, c_]
                    sr -= xr * dr[c_] - xi * di[c_]; si -= xr * di[c_] + xi * dr[c_]
                dr[k], di[k] = _div(sr, si, Ar[k, k], Ai[k, k])
            zr = zr - dr; zi = zi - di
            err = float(np.max(np.hypot(dr, di)))
    out = np.empty((n, P), complex); out.real, out.imag = zr, zi
    return [out[k].reshape(shp) for k in range(n)], np.float64(err)
