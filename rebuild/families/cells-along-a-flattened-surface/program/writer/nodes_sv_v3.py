import numpy as np
C1, C2, C3 = 1572857 / 262144, 11253 / 512, 11139 / 128
def qv(v): V = v * v; return V * (C1 - V * (C2 - V * C3))
def conv(p): v, ta, ka = p; v2 = v * v; eta = v2 * (C1 - v2 * (C2 - v2 * C3)) - ta; mu = (0.5 - v) * (1 - eta); return [mu, eta, ka]
def old(P): m, e, k = conv(np.atleast_2d(P).T); return np.stack([m, 1 - e, k], 1)
def nat(p): mu, t, k = p; v = .5 - mu / t; return [v, t - 1 + qv(v), k]
def inside(K, g, Z1, P, tol=.15):
    f, J = K.FJ(g, P)
    if not np.all(np.isfinite(J)) or not np.all(np.isfinite(Z1)): return False
    st = DG.solves(J, f); return not np.any(np.max(np.abs(Z1 - g + st), axis=1) > tol * np.max(np.abs(Z1 - g), axis=1) + 1e-7 * np.maximum(1., np.max(np.abs(Z1), axis=1)))
def polish(s, X, p0, H, beval, its=3):
    cl = np.clongdouble; PL = np.array(p0, np.longdouble)[None] + np.array(H, np.longdouble)[None] * s.U.astype(np.longdouble); f, J = s.FJ(X, PL.astype(float)); XL = X.astype(cl)
    for _ in range(its):
        v, _g = beval(s.cprog, [XL[:, j] for j in range(s.N)] + [PL[:, b].astype(cl) for b in range(3)], -100, 0); fL = np.stack([np.broadcast_to(v[o], (len(X),)) for o in s.outB], 1); XL = XL - DG.solves(J, fL.astype(complex))
    return XL.astype(complex)
def put(FK, NE):
    global DG
    DG = FK.DG
    NE.inside = inside
    def nodes(s, p0, H, x0):
        KK = NE.ks(FK); p0, H = np.array(p0, float), np.array(H, float); q0 = old(p0[None]); y0, r, _ = KK.newton(NE.to_s(x0, q0), NE.pq(q0), 12, 1e-14)
        if not r[0] < 1e-9: return None
        P27, PU = old(p0 + H * s.U27), old(p0 + H * s.U); Z = NE.way(KK, q0, P27 - q0, y0[0])
        if Z is None: return None
        g = DG.product(s.Q, DG.product(s.P27, Z)); ok = False
        try: Z1, r, _ = KK.newton(g, NE.pq(PU), 8, 1e-14); ok = np.max(r) < 1e-7 and inside(KK, g, Z1, NE.pq(PU))
        except np.linalg.LinAlgError: pass
        if not ok:
            Z1 = NE.way(KK, q0, PU - q0, y0[0])
            if Z1 is None: return None
        Z1, r, _ = KK.newton(Z1, NE.pq(PU), 6, 1e-15); X = polish(s, NE.to_o(Z1, PU), p0, H, FK.beval); f, J = s.FJ(X, p0 + H * s.U); return X, np.max(np.abs(f), 1), J
    FK.Kernel.nodes = nodes
