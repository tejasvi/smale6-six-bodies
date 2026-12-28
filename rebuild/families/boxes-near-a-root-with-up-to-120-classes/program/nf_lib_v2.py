"""curves on which two solutions meet, and the two solutions beside such a curve"""
import json
import os
import sys
import numpy as np
DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data')

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import linear as LA
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ptm_gen_mm_v2 as G
import same_digits as SD
RB, B = G.RB, G.B
ly = B.Lay(3, 8, 60, 184)
PJ = json.load(open(os.path.join(DATA, 'kind_pair.json')))
K2 = RB.make_kind(ly, PJ["m"], [tuple(x) for x in PJ["FP"]], list(PJ["FO"]), [], [], [], [], [])
fs2 = G.FSys(K2, 60)
CX = os.path.join(DATA, 'curves.json')


def load(path=CX):
    d = json.load(open(path))
    for c in d.values():
        c["xs"] = [np.array([complex(a, b) for a, b in x]) for x in c["xs"]]
    return d


def newton(x, p, iters=5):
    with np.errstate(all="ignore"):
        z, err = G.newton(fs2, [np.asarray(v, dtype=complex) for v in x], [np.asarray(v, dtype=complex) for v in p], iters=iters)
    return np.array(z), err


def Dof(x):
    return x[1] * x[1] / 4 + x[0]


def at(c, p, steps=None):
    k = min(range(len(c["rows"])), key=lambda i: abs(c["rows"][i][0] - p[0]))
    r = c["rows"][k]
    x, q0 = c["xs"][k], np.array(r[:3])
    q1 = np.array([float(v) for v in p])
    n = steps or max(2, int(np.ceil(max(abs(q1[0] - q0[0]) / 0.004, abs(q1[1] - q0[1]) / 0.002, abs(q1[2] - q0[2]) / 0.01))))
    for s in range(1, n + 1):
        x, e = newton(x, q0 + (q1 - q0) * s / n, 4 if s < n else 10)
        if not np.isfinite(e) or e > 1e-5:
            return None
    return x if e < 1e-9 else None


def members(x, dmin=1e-8):
    D = Dof(x)
    if abs(D) < dmin:
        D = complex(dmin)
    w = SD.root(D)
    out = []
    for sg in (1, -1):
        xi = x[1] / 2 + sg * w
        out.append(np.array([x[2], x[3], xi, x[4] + x[5] * xi, x[6] + x[7] * xi, x[8] + x[9] * xi, x[10] + x[11] * xi]))
    return out


def newton_many(X, P, iters):
    z = [X[k] for k in range(12)]
    p = [P[k].astype(complex) for k in range(3)]
    err = np.full(P.shape[1], np.inf)
    with np.errstate(all="ignore"):
        for _ in range(iters):
            J = fs2.Jm(z, p)
            F = fs2.Fm(z, p)
            bad = ~np.isfinite(J).all(axis=(1, 2)) | ~np.isfinite(F).all(axis=1)
            if bad.any():
                J = np.where(bad[:, None, None], np.eye(12), J)
                F = np.where(bad[:, None], np.nan, F)
            try:
                dz = LA.solve(J, F[..., None])[..., 0]
            except np.linalg.LinAlgError:
                dz = LA.solve(J + 1e-14 * np.eye(12), F[..., None])[..., 0]
            z = [z[k] - dz[:, k] for k in range(12)]
            err = np.max(np.abs(dz), axis=1)
    return np.array(z), err


def curve_at(c, tau):
    T = np.array([r[0] for r in c["rows"]])
    M = np.array([r[1] for r in c["rows"]])
    K = np.array([r[2] for r in c["rows"]])
    u, U = np.asarray(tau, dtype=float) ** 3, T ** 3
    i = np.clip(np.searchsorted(T, tau) - 1, 0, len(T) - 2)
    w = (u - U[i]) / (U[i + 1] - U[i])
    return M[i] + w * (M[i + 1] - M[i]), K[i] + w * (K[i + 1] - K[i])


def D_many(c, P, nstep=10, chunk=4000):
    P = np.asarray(P, dtype=float)
    n = P.shape[1]
    T = np.array([r[0] for r in c["rows"]])
    Dv, XX = np.full(n, np.nan, dtype=complex), np.full((12, n), np.nan, dtype=complex)
    for a in range(0, n, chunk):
        Q = P[:, a:a + chunk]
        k = np.argmin(np.abs(T[:, None] - Q[0][None, :]), axis=0)
        Q0 = np.array([[c["rows"][i][j] for i in k] for j in range(3)])
        X = np.array([c["xs"][i] for i in k]).T
        for s in range(1, nstep + 1):
            X, e = newton_many(X, Q0 + (Q - Q0) * s / nstep, 3 if s < nstep else 7)
        ok = np.isfinite(e) & (e < 1e-8)
        d = X[1] * X[1] / 4 + X[0]
        d[~ok] = np.nan
        Dv[a:a + chunk] = d
        XX[:, a:a + chunk] = X
    return Dv, XX
