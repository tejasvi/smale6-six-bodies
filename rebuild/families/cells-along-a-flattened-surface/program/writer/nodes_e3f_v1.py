import os, sys, numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); RS = None
for f in (HERE + '/rows_e3fs_v1.py', HERE + '/../../work34/T123E/rows/rows_e3fs_v1.py'):
    if os.path.exists(f): RS = os.path.abspath(f); break
KS = {}; ETA = [False]; NMAX = 400
def ks(FK):
    if FK.__name__ not in KS: KS[FK.__name__] = FK.Kernel(RS)
    return KS[FK.__name__]
def pq(P):
    P = np.atleast_2d(P); return np.stack([P[:, 0], 1 - P[:, 1] if ETA[0] else P[:, 1], np.sqrt(P[:, 2])], 1)
DG = None; SIGNS = ['']      # SIGNS[0]: the signs of the third powers of the cell in hand (data/cubes.tsv.xz): of sk and e at its centre, then of the values of sk at the nodes in rising order
def to_s(X, P):      # one point
    X = np.atleast_2d(X); q = pq(P); mu, t, sk = q.T; e = t - mu; assert len(sk) == 1; s3 = np.array([DG.cube(sk[0], SIGNS[0][0])]); ka = sk * sk; al, be, S, z, R03, G, R23, w, k, U, V = X.T
    return np.stack([al, be, S, (1 + z) / s3, R03, ka * G, ka * R23, w, k, U, V, (np.array([DG.cube(e[0], SIGNS[0][1])]) - (mu * (1 + be)) ** 3) / s3], 1)
def to_o(Y, P):
    q = pq(P); mu, t, sk = q.T; v, place = np.unique(sk, return_inverse=True); s3 = np.array([DG.cube(a, b) for a, b in zip(v, SIGNS[0][2:], strict=True)])[place.reshape(-1)]; ka = sk * sk; al, be, S, z1, R03, G1, R1, w, k, U, V, D = Y.T; return np.stack([al, be, S, s3 * z1 - 1, R03, G1 / ka, R1 / ka, w, k, U, V], 1)
def inside(K, g, Z1, P, tol=.15):
    f, J = K.FJ(g, P)
    if not np.all(np.isfinite(J)) or not np.all(np.isfinite(Z1)): return False
    st = DG.solves(J, f); return not np.any(np.max(np.abs(Z1 - g + st), axis=1) > tol * np.max(np.abs(Z1 - g), axis=1) + 1e-10 * np.maximum(1., np.max(np.abs(Z1), axis=1)))
def way(K, p0, V, y0, first=4):
    0
    n = len(V); T, Y, t, h, cnt = [0.], [np.tile(y0, (n, 1))], 0., 1. / first, 0
    while t < 1 - 1e-12:
        cnt += 1
        if cnt > NMAX: return None
        s = min(h, 1 - t); tn = t + s; m = min(len(T), 4); g = np.zeros_like(Y[0]); P = pq(p0 + tn * V)
        for i in range(m):
            w = 1.
            for j in range(m):
                if j != i: w *= (tn - T[-1 - j]) / (T[-1 - i] - T[-1 - j])
            g = g + w * Y[-1 - i]
        try: Z1, r, _ = K.newton(g, P, 8, 1e-13); ok = np.all(np.isfinite(Z1)) and np.max(r) < 1e-7 and inside(K, g, Z1, P)
        except np.linalg.LinAlgError: ok = False
        if not ok:
            h = s / 2
            if h < 1e-4: return None
            continue
        t = tn; T.append(t); Y.append(Z1); h = min(.5, 1.6 * s)
    return Y[-1]
def mk(FK):
    def nodes(s, p0, H, x0):
        KK = ks(FK); p0, H = np.array(p0, float)[None], np.array(H, float)[None]; y0, r, _ = KK.newton(to_s(x0, p0), pq(p0), 12, 1e-14)
        if not r[0] < 1e-9: return None
        Z = way(KK, p0, H * s.U27, y0[0])
        if Z is None: return None
        P = p0 + H * s.U; g = DG.product(s.Q, DG.product(s.P27, Z)); ok = False
        try: Z1, r, _ = KK.newton(g, pq(P), 8, 1e-14); ok = np.max(r) < 1e-7 and inside(KK, g, Z1, pq(P))
        except np.linalg.LinAlgError: pass
        if not ok:
            Z1 = way(KK, p0, H * s.U, y0[0])
            if Z1 is None: return None
        return s.newton(to_o(Z1, P), P, 5, 1e-15)
    return nodes
def put(FK, eta=False):
    global DG
    ETA[0] = eta; DG = FK.DG; FK.Kernel.nodes = mk(FK); return FK
