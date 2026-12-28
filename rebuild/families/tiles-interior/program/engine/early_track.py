"""early_track.py: Newton's method and the following of a class over its cell, as the early editions of the planner had them (tiles with a tag k..).

These editions do not round the radii of the tubes, so every binary digit of the points counts from which a tube is fitted. The points were computed by a compiled program; its arithmetic is written out here in real numbers: no fused
operation, elimination with the pivot of largest |re| + |im|, division by Smith's rule. Sums and products of numpy arrays of real numbers are the same on every processor, so the digits do not depend on the machine.

newton   takes the place of the function of the same name in ptm_pp_gen_v1
track    takes the place of the function of the same name in ptm_adisc_v1: a class is followed on every second point of the torus in each direction; its values are interpolated to all points (Fourier) and improved there by Newton's
         method. Where this does not converge, or a point jumps, the class is followed on all points."""
import hashlib, sys
import numpy as np
OPS = ('fv', 'pv', 'cst', 'add', 'sub', 'neg', 'mul', 'smul', 'rcp'); KEPT, PROGRAMS, EVEN = {}, {}, {}


def program(sysm):
    """the nodes that the equations and their derivatives need, in order; None for a system that has other operations"""
    hit = PROGRAMS.get(id(sysm))
    if hit is None or hit[0] is not sysm:
        Bd, outs = sysm.Bd, list(sysm.F) + [o for row in sysm.J for o in row]; need, stack = set(), list(outs); ok = all(o is not None for o in outs) and sysm.n <= 8
        while ok and stack:
            v = stack.pop()
            if v in need: continue
            need.add(v); t = Bd.nodes[v]
            if t[0] not in OPS or t[0] == 'fv' and t[1] >= sysm.n: ok = False
            elif t[0] in ('add', 'sub', 'mul'): stack += [t[1], t[2]]
            elif t[0] in ('neg', 'rcp'): stack.append(t[1])
            elif t[0] == 'smul': stack.append(t[2])
        PROGRAMS[id(sysm)] = hit = (sysm, [(v,) + tuple(Bd.nodes[v]) for v in sorted(need)] if ok else None)
    return hit[1]


def div(ar, ai, br, bi):
    m = np.abs(br) >= np.abs(bi); u, v = np.where(m, br, bi), np.where(m, bi, br); r = v / u; d = u + v * r
    return np.where(m, ar + ai * r, ar * r + ai) / d, np.where(m, ai - ar * r, ai * r - ar) / d


def solve(A, B, b, d):
    """(A + i B) x = b + i d at every point; A, B of shape (n, n, points)"""
    n, P = b.shape; at = np.arange(P); x, y = np.empty_like(b), np.empty_like(d)
    for k in range(n):
        size = np.abs(A[k:, k]) + np.abs(B[k:, k]); q = np.argmax(size, axis=0)
        if np.any(size[q, at] == 0.0): raise np.linalg.LinAlgError('Singular matrix')
        if q.any():
            q = q + k
            for M in (A, B): t = M[q, :, at].copy(); M[q, :, at] = M[k].T.copy(); M[k] = t.T
            for w in (b, d): t = w[q, at].copy(); w[q, at] = w[k].copy(); w[k] = t
        for r in range(k + 1, n):
            f, g = div(A[r, k], B[r, k], A[k, k], B[k, k]); u, v = A[k, k + 1:], B[k, k + 1:]
            A[r, k + 1:] -= f * u - g * v; B[r, k + 1:] -= f * v + g * u; b[r] -= f * b[k] - g * d[k]; d[r] -= f * d[k] + g * b[k]
    for k in range(n - 1, -1, -1):
        s, t = b[k], d[k]
        for c in range(k + 1, n): s, t = s - (A[k, c] * x[c] - B[k, c] * y[c]), t - (A[k, c] * y[c] + B[k, c] * x[c])
        x[k], y[k] = div(s, t, A[k, k], B[k, k])
    return x, y


def newton(sysm, z, pv, iters=6):
    prog = program(sysm) if iters >= 1 else None
    if prog is None: return KEPT['newton'](sysm, z, pv, iters)
    n, ONE = sysm.n, sysm.Bd.ONE; shp = np.broadcast(*z, *[np.asarray(p) for p in pv]).shape; P = int(np.prod(shp, dtype=int)); flat = lambda v: np.broadcast_to(np.asarray(v, dtype=complex), shp).reshape(-1)
    Z = [flat(v) for v in z]; X, Y = np.array([v.real for v in Z]), np.array([v.imag for v in Z]); pv = [flat(v) for v in pv]; pv = [(v.real.copy(), v.imag.copy()) for v in pv]
    with np.errstate(all='ignore'):
        for _ in range(iters):
            V = {}
            for v, o, *t in prog:
                if o == 'fv': V[v] = X[t[0]], Y[t[0]]
                elif o == 'pv': V[v] = pv[t[0]]
                elif o == 'cst': V[v] = np.full(P, t[0] / ONE), np.full(P, t[1] / ONE)
                elif o == 'add': (a, b), (c, d) = V[t[0]], V[t[1]]; V[v] = a + c, b + d
                elif o == 'sub': (a, b), (c, d) = V[t[0]], V[t[1]]; V[v] = a - c, b - d
                elif o == 'neg': a, b = V[t[0]]; V[v] = -a, -b
                elif o == 'mul': (a, b), (c, d) = V[t[0]], V[t[1]]; V[v] = a * c - b * d, a * d + b * c
                elif o == 'smul': k, (a, b) = float(t[0]), V[t[1]]; V[v] = k * a, k * b
                else: a, b = V[t[0]]; V[v] = div(1.0, 0.0, a, b)
            x, y = solve(*[np.array([[V[o][i] for o in row] for row in sysm.J]) for i in (0, 1)], *[np.array([V[o][i] for o in sysm.F]) for i in (0, 1)]); X -= x; Y -= y
        err = np.max(np.hypot(x, y))
    out = np.empty((n, P), complex); out.real = X; out.imag = Y
    return [out[k].reshape(shp) for k in range(n)], np.float64(err)


def even(N):
    """the points of the torus whose three indices are even"""
    if N not in EVEN: i, j, k = np.meshgrid(*[np.arange(N)] * 3, indexing='ij'); m = (i % 2 == 0) & (j % 2 == 0) & (k % 2 == 0); EVEN[N] = ((i * N + j) * N + k)[m]
    return EVEN[N]


def to_all(z, N):
    M = N // 2; out = []
    for v in z: F = np.zeros((N, N, N), dtype=complex); F[:M, :M, :M] = np.fft.fftn(np.asarray(v).reshape(M, M, M)) / M ** 3; out.append((np.fft.ifftn(F) * N ** 3).ravel())
    return out


def tracker(P, newton, old):
    good = lambda e, bound: bool(np.all(np.isfinite(e))) and e <= bound; near = lambda s, f: abs(s - f) < 1e-12

    def masses(sysm, z0, T, step, msteps, iters, stop):
        """the first part of the way (the masses, on the points whose third index is 0)"""
        z = [np.full(T[0].shape[0] // step, v, dtype=complex) for v in z0]; bad = False
        for sv in np.linspace(0, 1, msteps):
            z, err = newton(sysm, z, [np.ascontiguousarray(p[::step]) for p in P.base(sv, 0.0, T=T)], iters=iters)
            if not good(err, 1e-7):
                bad = True
                if stop: break
        return [np.repeat(v, step) for v in z], bad

    def on_all(c, radii, msteps, asteps, iters, sysm):
        z, bad = masses(sysm, c['z0'], P.G['T'], int(P.G['N']), msteps, iters, False); grid = np.linspace(0, 1, asteps + 1); out = {}
        for s0, sa in zip(grid[:-1], grid[1:]):
            z, ok = P._astep(sysm, z, s0, sa, P.G.get('adapt', 0), iters); bad = bad or not ok
            for f in sorted(radii):
                if near(sa, f): z2, e = newton(sysm, z, P.base(1.0, sa), iters=2); out[f] = [v.copy() for v in z2], bad or not (np.all(np.isfinite(e)) and e < 1e-9)
        return out

    def step(sysm, z, s0, s1, depth, iters, T):
        z1, err = newton(sysm, z, P.base(1.0, s1, T=T), iters=iters); move = max(float(np.max(np.abs(u - v))) for u, v in zip(z1, z))
        if good(err, 1e-7) and move < P.G.get('maxmove', 0.2): return z1, True
        if depth <= 0: return z1, False
        sm = 0.5 * (s0 + s1); zm, ok = step(sysm, z, s0, sm, depth - 1, iters, T)
        return step(sysm, zm, sm, s1, depth - 1, iters, T) if ok else (zm, False)

    def track(c, radii, msteps=21, asteps=40, iters=3, sysm=None):
        N = int(P.G['N']); sysm = sysm or P.system_for(c['chart']); whole = lambda: on_all(c, radii, msteps, asteps, iters, sysm)
        if N % 2 or N < 4: return whole()
        T = tuple(t[even(N)] for t in P.G['T']); fr = sorted(radii); grid = np.linspace(0, 1, asteps + 1); hit = [i for i, sa in enumerate(grid[1:]) if any(near(sa, f) for f in fr)]; last = hit[-1] if hit else -1; out = {}

        def lost(z, after):
            """the class was lost on the way: a last attempt (five steps of Newton and more) of one in twenty, chosen by its content, was made on all points; else the radii that are left are marked as bad"""
            if iters >= 5 and int(hashlib.sha256(repr((list(c['z0']), list(c.get('chart', ())), N, msteps, iters)).encode()).hexdigest()[:12], 16) % 20 == 0: return whole()
            zi = to_all(z, N)
            for i, sa in enumerate(grid[1:]):
                for f in fr:
                    if i > after and near(sa, f): out[f] = [v.copy() for v in zi], True
            return out
        z, bad = masses(sysm, c['z0'], T, N // 2, msteps, iters, True)
        if bad: return lost(z, -1) if last >= 0 else out
        for i, (s0, sa) in enumerate(zip(grid[:-1], grid[1:])):
            if i > last: break
            z, ok = step(sysm, z, s0, sa, P.G.get('adapt', 0), iters, T)
            if not ok: return lost(z, i - 1)
            for f in fr:
                if not near(sa, f): continue
                zi, bv = to_all(z, N), P.base(1.0, sa); zp, e = newton(sysm, zi, bv, iters=3); n = 3
                while n < 14 and not good(e, 1e-13):
                    if not np.all(np.isfinite(e)) or e > 1.0: break
                    zp, e = newton(sysm, zp, bv, iters=1); n += 1
                z2, e = newton(sysm, zp, bv, iters=2)
                if not (np.all(np.isfinite(e)) and e < 1e-9): return whole()
                far = lambda U, V: max(float(np.max(np.abs(a - b) / np.maximum(np.abs(b), 1.0))) for a, b in zip(U, V))
                if not (far(z2, zi) <= 5e-2 and far([a[even(N)] for a in z2], z) <= 1e-6): return whole()
                out[f] = [v.copy() for v in z2], False
        return out
    return track


def install(folders):
    """before the planner is read: its modules take newton by name"""
    sys.path[:0] = folders
    try:
        import ptm_pp_gen_v1 as G
        KEPT['newton'] = G.newton; G.newton = newton
        import ptm_adisc_v1 as P
        KEPT['track'] = P.track; P.track = tracker(P, newton, P.track)
    finally: del sys.path[:len(folders)]
