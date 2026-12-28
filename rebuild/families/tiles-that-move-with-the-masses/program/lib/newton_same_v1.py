import ctypes, os
import numpy as np
LIB = ctypes.CDLL(os.environ['NEWTON']) if os.path.exists(os.environ.get('NEWTON') or '') else None
OPS = {'fv': 0, 'pv': 1, 'cst': 2, 'add': 3, 'sub': 4, 'neg': 5, 'mul': 6, 'smul': 7, 'rcp': 8}
PROG = {}

def build(sysm):
    Bd = getattr(sysm, 'Bd', None)
    if Bd is None or sysm.n > 8:
        return None
    outs = list(sysm.F) + [o for row in sysm.J for o in row]
    if any((o is None for o in outs)) or sysm.n > 8:
        return None
    need, stack = (set(), list(outs))
    while stack:
        v = stack.pop()
        if v in need:
            continue
        need.add(v)
        t = Bd.nodes[v]
        if t[0] not in OPS:
            return None
        if t[0] in ('add', 'sub', 'mul'):
            stack += [t[1], t[2]]
        elif t[0] in ('neg', 'rcp'):
            stack.append(t[1])
        elif t[0] == 'smul':
            stack.append(t[2])
    order = sorted(need)
    pos = {v: i for i, v in enumerate(order)}
    code = []
    for v in order:
        t = Bd.nodes[v]
        o = OPS[t[0]]
        if o == 0 and t[1] >= sysm.n:
            return None
        code.append((o, t[1] / Bd.ONE, t[2] / Bd.ONE) if o == 2 else (o, t[1], 0) if o < 2 else (o, pos[t[1]], pos[t[2]]) if o in (3, 4, 6) else (o, pos[t[1]], 0) if o in (5, 8) else (o, float(t[1]), pos[t[2]]))
    return (code, [pos[o] for o in sysm.F], [[pos[o] for o in row] for row in sysm.J])

def mul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])

def div(a, b):
    ar, ai, br, bi = (a[0], a[1], b[0], b[1])
    big = np.abs(br) >= np.abs(bi)
    with np.errstate(all='ignore'):
        r = np.where(big, bi / br, br / bi)
        den = np.where(big, br + bi * r, bi + br * r)
        return (np.where(big, ar + ai * r, ar * r + ai) / den, np.where(big, ai - ar * r, ai * r - ar) / den)

def newton_same(old):

    def newton(sysm, z, pv, iters=6):
        hit = PROG.get(id(sysm))
        if hit is None or hit[0] is not sysm:
            hit = PROG[id(sysm)] = (sysm, build(sysm))
        if hit[1] is None or iters < 1:
            return old(sysm, z, pv, iters)
        code, fo, jo = hit[1]
        n = sysm.n
        shp = np.broadcast(*z, *[np.asarray(p) for p in pv]).shape
        Z = [np.broadcast_to(np.asarray(v, dtype=complex), shp).reshape(-1) for v in z]
        Z = [(v.real.copy(), v.imag.copy()) for v in Z]
        PV = [np.broadcast_to(np.asarray(v, dtype=complex), shp).reshape(-1) for v in pv]
        PV = [(v.real.copy(), v.imag.copy()) for v in PV]
        P = len(Z[0][0])
        q = np.arange(P)
        err = 0.0
        if LIB:
            if len(hit) == 2:
                I = lambda v: np.array(v, np.int32)
                hit = PROG[id(sysm)] = hit + ([I([c[0] for c in code]), I([0 if c[0] in (2, 7) else c[1] for c in code]), I([0 if c[0] == 2 else c[2] for c in code]), np.array([float(c[1]) if c[0] in (2, 7) else 0.0 for c in code]), np.array([float(c[2]) if c[0] == 2 else 0.0 for c in code]), I(fo), I([o for row in jo for o in row])],)
            f = lambda v: v.ctypes.data_as(ctypes.c_void_p)
            zr, zi = (np.array([v[0] for v in Z]), np.array([v[1] for v in Z]))
            wr, wi = (np.array([v[0] for v in PV]), np.array([v[1] for v in PV])) if PV else (np.zeros(1), np.zeros(1))
            e = ctypes.c_double()
            r = LIB.newton(P, n, len(code), *map(f, hit[2]), f(zr), f(zi), f(wr), f(wi), iters, ctypes.byref(e))
            if r == 1:
                raise np.linalg.LinAlgError('Singular matrix')
            if r == 0:
                return ([join(zr[k], zi[k]).reshape(shp) for k in range(n)], np.float64(e.value))
        for _ in range(iters):
            V = []
            for o, a, b in code:
                if o == 0:
                    V.append(Z[a])
                elif o == 1:
                    V.append(PV[a])
                elif o == 2:
                    V.append((np.full(P, a), np.full(P, b)))
                elif o == 3:
                    V.append((V[a][0] + V[b][0], V[a][1] + V[b][1]))
                elif o == 4:
                    V.append((V[a][0] - V[b][0], V[a][1] - V[b][1]))
                elif o == 5:
                    V.append((-V[a][0], -V[a][1]))
                elif o == 6:
                    V.append(mul(V[a], V[b]))
                elif o == 7:
                    V.append((a * V[b][0], a * V[b][1]))
                else:
                    V.append(div((np.ones(P), np.zeros(P)), V[a]))
            M = np.empty((2, n, n + 1, P))
            for r in range(n):
                for c in range(n):
                    M[0, r, c], M[1, r, c] = V[jo[r][c]]
                M[0, r, n], M[1, r, n] = V[fo[r]]
            for k in range(n):
                s = np.abs(M[0, k:, k]) + np.abs(M[1, k:, k])
                p = k + np.argmax(s, axis=0)
                if (s.max(axis=0) == 0).any():
                    raise np.linalg.LinAlgError('Singular matrix')
                top, low = (M[:, k, :, q].copy(), M[:, p, :, q].copy())
                M[:, k, :, q] = low
                M[:, p, :, q] = np.where((p == k)[:, None, None], low, top)
                for r in range(k + 1, n):
                    f = div(M[:, r, k], M[:, k, k])
                    for c in range(k + 1, n + 1):
                        x = mul(f, M[:, k, c])
                        M[0, r, c] -= x[0]
                        M[1, r, c] -= x[1]
            dz = [None] * n
            for k in range(n - 1, -1, -1):
                s = [M[0, k, n].copy(), M[1, k, n].copy()]
                for c in range(k + 1, n):
                    x = mul(M[:, k, c], dz[c])
                    s[0] -= x[0]
                    s[1] -= x[1]
                dz[k] = div(s, M[:, k, k])
            Z = [(Z[k][0] - dz[k][0], Z[k][1] - dz[k][1]) for k in range(n)]
            err = np.max([np.hypot(d[0], d[1]) for d in dz])
        return ([join(re, im).reshape(shp) for re, im in Z], np.float64(err))
    return newton

def join(re, im):
    v = np.empty(len(re), complex)
    v.real = re
    v.imag = im
    return v
