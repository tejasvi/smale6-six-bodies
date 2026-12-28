"""a path from a simple system to the limit equations, second form"""
import os
os.environ.setdefault("OMP_NUM_THREADS", "1"); os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import math, cmath
import os
import sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import linear as LA

DEG = (4, 4, 4, 3, 7)

def lp1_monomials(P):
    u2, u3, eps, mu, m2, m3 = P["u2"], P["u3"], P["eps"], P["mu"], P["m2"], P["m3"]
    k1 = eps ** 2 * u2 ** 2 - 1; k2 = eps ** 2 * u3 ** 2 - 1
    A = u3 ** 2 - u2 ** 2
    P1 = u3 ** 2 * (mu * eps ** 3 * u2 ** 2 + m2)
    E = [
        [(k1, (2, 0, 2, 0, 0)), (-k1 * u2 ** 2, (0, 0, 2, 0, 0)), (-u2 ** 2, (2, 0, 0, 0, 0))],
        [(k2, (0, 2, 0, 2, 0)), (-k2 * u3 ** 2, (0, 0, 0, 2, 0)), (-u3 ** 2, (0, 2, 0, 0, 0))],
        [(A * u2 ** 2, (0, 2, 0, 0, 2)), (-A * u3 ** 2, (2, 0, 0, 0, 2)), (-u2 ** 2 * u3 ** 2, (2, 2, 0, 0, 0))],
        [(mu * u2 ** 2 * u3 ** 2, (0, 0, 0, 0, 0)), (m2 * u3 ** 2, (3, 0, 0, 0, 0)), (m3 * u2 ** 2, (0, 3, 0, 0, 0))],
        [(P1 * eps ** 2 * u2 ** 4, (0, 2, 3, 0, 0)), (-P1, (2, 2, 3, 0, 0)),
         (m3 * u2 ** 2 * eps ** 2 * u3 ** 4, (2, 0, 0, 3, 0)), (-m3 * u2 ** 2, (2, 2, 0, 3, 0)),
         (eps ** 2 * m3 * u2 ** 6, (0, 2, 0, 0, 3)), (-eps ** 2 * m3 * u2 ** 2 * u3 ** 4, (2, 0, 0, 0, 3))],
    ]
    return E

def homog(E):
    H = []
    for i, eq in enumerate(E):
        Hi = []
        for (c, e) in eq:
            d0 = DEG[i] - sum(e)
            assert d0 >= 0
            Hi.append((c, (d0,) + e))
        H.append(Hi)
    return H

def eval_sys(H, Z):
    N = Z.shape[0]
    maxd = 7
    pw = np.ones((maxd + 1, N, 6), dtype=complex)
    for k in range(1, maxd + 1):
        pw[k] = pw[k - 1] * Z
    F = np.zeros((N, len(H)), dtype=complex)
    J = np.zeros((N, len(H), 6), dtype=complex)
    for i, eq in enumerate(H):
        for (c, e) in eq:
            terms = [pw[e[j], :, j] for j in range(6)]
            prod = c * np.ones(N, dtype=complex)
            for j in range(6):
                prod = prod * terms[j]
            F[:, i] += prod
            for j in range(6):
                if e[j] > 0:
                    g = c * e[j] * pw[e[j] - 1, :, j]
                    for l in range(6):
                        if l != j:
                            g = g * terms[l]
                    J[:, i, j] += g
    return F, J

def start_eval(Z):
    N = Z.shape[0]
    G = np.zeros((N, 5), dtype=complex)
    JG = np.zeros((N, 5, 6), dtype=complex)
    for i in range(5):
        d = DEG[i]
        G[:, i] = Z[:, i + 1] ** d - Z[:, 0] ** d
        JG[:, i, i + 1] = d * Z[:, i + 1] ** (d - 1)
        JG[:, i, 0] = -d * Z[:, 0] ** (d - 1)
    return G, JG

def start_points():
    import itertools
    roots = [np.exp(2j * math.pi * np.arange(d) / d) for d in DEG]
    pts = []
    for combo in itertools.product(*roots):
        pts.append((1.0,) + tuple(combo))
    return np.array(pts, dtype=complex)

def track(H, rng, gamma=None, tol=1e-10, max_steps=int(os.environ.get('MAXSTEPS', '3000'))):
    if gamma is None:
        gamma = cmath.exp(2j * math.pi * rng.uniform())
    Z = start_points()
    N = Z.shape[0]
    lvec = rng.normal(size=6) + 1j * rng.normal(size=6)
    Z = Z / (Z @ lvec)[:, None]
    s = np.zeros(N); ds = np.full(N, 0.01)
    active = np.ones(N, dtype=bool)
    failed = np.zeros(N, dtype=bool)

    def Hfun(Zc, sc):
        F, JF = eval_sys(H, Zc)
        G, JG = start_eval(Zc)
        a = (1 - sc)[:, None]; b = sc[:, None]
        Hv = np.empty((Zc.shape[0], 6), dtype=complex)
        Hv[:, :5] = a * gamma * G + b * F
        Hv[:, 5] = Zc @ lvec - 1
        Jv = np.empty((Zc.shape[0], 6, 6), dtype=complex)
        Jv[:, :5, :] = a[..., None] * gamma * JG + b[..., None] * JF
        Jv[:, 5, :] = lvec
        Hs = np.zeros((Zc.shape[0], 6), dtype=complex)
        Hs[:, :5] = F - gamma * G
        return Hv, Jv, Hs

    steps = 0
    while active.any() and steps < max_steps:
        steps += 1
        idx = np.where(active)[0]
        Zc = Z[idx]; sc = s[idx]; dc = np.minimum(ds[idx], 1 - sc)
        Hv, Jv, Hs = Hfun(Zc, sc)
        try:
            k1 = -LA.solve(Jv, Hs[..., None])[..., 0]
        except np.linalg.LinAlgError:
            k1 = np.zeros_like(Zc)
            for q in range(len(idx)):
                try:
                    k1[q] = -LA.solve(Jv[q], Hs[q])
                except np.linalg.LinAlgError:
                    pass
        Zm = Zc + 0.5 * dc[:, None] * k1
        Hv2, Jv2, Hs2 = Hfun(Zm, sc + 0.5 * dc)
        try:
            k2 = -LA.solve(Jv2, Hs2[..., None])[..., 0]
        except np.linalg.LinAlgError:
            k2 = k1
        Zp = Zc + dc[:, None] * k2
        snew = sc + dc
        ok = np.ones(len(idx), dtype=bool)
        prev = None
        for it in range(3):
            Hv3, Jv3, _ = Hfun(Zp, snew)
            try:
                dz = LA.solve(Jv3, -Hv3[..., None])[..., 0]
            except np.linalg.LinAlgError:
                dz = np.zeros_like(Zp)
                for q in range(len(idx)):
                    try:
                        dz[q] = LA.solve(Jv3[q], -Hv3[q])
                    except np.linalg.LinAlgError:
                        ok[q] = False
            nd = np.linalg.norm(dz, axis=1)
            nz = np.maximum(np.linalg.norm(Zp, axis=1), 1e-300)
            if prev is not None:
                ok &= (nd < float(os.environ.get('CONTR', '0.25')) * prev + 1e-14 * nz)
            prev = nd
            Zp = Zp + dz
        conv = ok & (prev < float(os.environ.get('CTOL', '1e-10')) * np.maximum(np.linalg.norm(Zp, axis=1), 1.0)) & np.all(np.isfinite(Zp), axis=1)
        jump = np.linalg.norm(Zp - Zc, axis=1) / np.maximum(np.linalg.norm(Zc, axis=1), 1e-300)
        conv &= jump < float(os.environ.get('JUMP', '0.05'))
        acc = idx[conv]; rej = idx[~conv]
        Z[acc] = Zp[conv]; s[acc] = snew[conv]
        ds[acc] = np.minimum(ds[acc] * 1.4, float(os.environ.get('DSMAX', '0.02')))
        ds[rej] = ds[rej] * 0.5
        done = s >= 1 - 1e-15
        active &= ~done
        tiny = ds < 1e-12
        failed |= (tiny & active)
        active &= ~tiny
        endcut = (s > float(os.environ.get('SEND', '0.995'))) & (ds < 1e-6)
        active &= ~endcut
        z0r = np.abs(Z[:, 0]) / np.maximum(np.linalg.norm(Z, axis=1), 1e-300)
        toinf = (s > 0.9) & (z0r < 1e-10)
        active &= ~toinf
    for it in range(8):
        F, JF = eval_sys(H, Z)
        Hv = np.empty((N, 6), dtype=complex); Hv[:, :5] = F; Hv[:, 5] = Z @ lvec - 1
        Jv = np.empty((N, 6, 6), dtype=complex); Jv[:, :5, :] = JF; Jv[:, 5, :] = lvec
        dz = np.zeros_like(Z)
        for q in range(N):
            if np.all(np.isfinite(Jv[q])) and np.all(np.isfinite(Hv[q])):
                try:
                    dz[q] = LA.solve(Jv[q], -Hv[q])
                except np.linalg.LinAlgError:
                    pass
        Z = Z + dz
    F, JF = eval_sys(H, Z)
    return Z, F, JF, failed, (s > 0.99), steps

def affine_solutions(Z, F, JF, reached, zmin=1e-7):
    sols = []
    for q in range(Z.shape[0]):
        if not reached[q] or not np.all(np.isfinite(Z[q])):
            continue
        z0 = Z[q, 0]
        nz = np.linalg.norm(Z[q])
        if abs(z0) < zmin * nz:
            continue
        z = Z[q, 1:] / z0
        sols.append((q, z))
    return sols
