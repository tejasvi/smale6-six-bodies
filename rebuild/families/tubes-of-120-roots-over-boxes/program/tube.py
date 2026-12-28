"""One tube record: around a root of the seven equations of a kind, over a box of the three parameters, the slopes V of the root path, the inverse Y of the
matrix of derivatives, its slopes Y1 (central difference of two inverses) and radii that pass the Krawczyk test; then the tests posT (a real part stays
positive) and nzE (a value stays away from 0)."""
import numpy as np
from fractions import Fraction
import affine as GA
import taylor2 as TM
import terms as C
import fixed_linear as FL
from length import size
SC = GA.SC

def realify(Mc):
    n = Mc.shape[0]
    R = np.zeros((2 * n, 2 * n))
    R[:n, :n] = Mc.real
    R[:n, n:] = -Mc.imag
    R[n:, :n] = Mc.imag
    R[n:, n:] = Mc.real
    return R

class Kind:

    def __init__(self, spec, k, n, H):
        self.k, self.n = (k, n)
        self.F = [C.load(t, H) for t in spec['rows']]
        assert len(self.F) == n
        self.kills = {kid: C.load(t, H) for kid, t in spec['kills'].items()}
        self.ex = C.load(spec['ex'], H)
        self.ey = C.load(spec['ey'], H)
        self.sg = spec.get('sg', [])
        N = k + n
        self.S = [[GA.slope3(self.F[i], k + j, N) for j in range(n)] for i in range(n)]

    def jac(self, p, z):
        k, n = (self.k, self.n)
        N = k + n
        env = C.ad_env(list(p) + list(z), N)
        memo = {}
        Fv = np.zeros(n, dtype=complex)
        J = np.zeros((n, N), dtype=complex)
        for i, f in enumerate(self.F):
            v, g = C.adeval(f, env, N, memo)
            Fv[i] = v
            if g is not None:
                J[i, :] = g
        return (Fv, J[:, k:], J[:, :k])

    def newton(self, p, z, it=40):
        z = np.array(z, dtype=complex)
        last = None
        for _ in range(it):
            Fv, Jz, _ = self.jac(p, z)
            dz = FL.solve(Jz, -Fv)
            z = z + dz
            if not np.all(np.isfinite(z)):
                return (z, False)
            sz = float(np.max(np.abs(dz)))
            if sz <= 1e-16 * max(1.0, float(np.max(np.abs(z)))):
                return (z, True)
            if last is not None and sz > 0.5 * last and (sz < 1e-11 * max(1.0, float(np.max(np.abs(z))))):
                return (z, True)
            last = sz
        return (z, bool(last is not None and last < 1e-09))

def make_record(K, pc, h, z0, fd):
    k, n = (K.k, K.n)
    _, Jz, Jp = K.jac(pc, z0)
    Yc = FL.inv(Jz)
    V = FL.at(-Yc, Jp)
    Y1 = []
    for t in range(k):
        d = fd * h[t] if h[t] > 0 else fd
        dp = np.zeros(k)
        dp[t] = d
        zp, okp = K.newton(pc + dp, z0 + FL.at(V, dp))
        zm, okm = K.newton(pc - dp, z0 - FL.at(V, dp))
        _, Jpp, _ = K.jac(pc + dp, zp)
        _, Jmm, _ = K.jac(pc - dp, zm)
        Y1.append((FL.inv(Jpp) - FL.inv(Jmm)) / (2 * d))
    D = dict(k=k, n=n, F=K.F)
    D['pc'] = [int(round(pc[t] * SC)) for t in range(k)]
    D['h'] = [int(round(h[t] * SC)) for t in range(k)]
    D['cR'] = [int(round(z0[j].real * SC)) for j in range(n)]
    D['cI'] = [int(round(z0[j].imag * SC)) for j in range(n)]
    Vr = [[0] * k for _ in range(2 * n)]
    for j in range(n):
        for t in range(k):
            Vr[j][t] = int(round(V[j, t].real * SC))
            Vr[n + j][t] = int(round(V[j, t].imag * SC))
    D['V'] = Vr
    Yr = realify(Yc)
    D['Y'] = [[int(round(Yr[a, b] * SC)) for b in range(2 * n)] for a in range(2 * n)]
    D['Y1'] = []
    for t in range(k):
        Y1r = realify(Y1[t])
        D['Y1'].append([[int(round(Y1r[a, b] * SC)) for b in range(2 * n)] for a in range(2 * n)])
    return (D, float(np.linalg.cond(Jz)))

def tune_perron(D, S, iters=12, margin=1.3):
    n = D['n']
    m2 = 2 * n
    D['rR'], D['rI'] = ([1] * n, [1] * n)
    YFm, Mm = TM.parts(D, S)
    r = [2 * YFm[a] + 1 for a in range(m2)]
    rho = None
    for it in range(iters):
        D['rR'], D['rI'] = (r[:n], r[n:])
        YFm, Mm = TM.parts(D, S)
        T = [YFm[a] * SC + sum((Mm[a][b] * r[b] for b in range(m2))) for a in range(m2)]
        if all((T[a] < r[a] * SC for a in range(m2))):
            ok, worst = TM.kcheck(D, S)
            return (ok, worst, it + 1, rho)
        Mf = np.array([[Mm[a][b] / SC for b in range(m2)] for a in range(m2)])
        ev = np.linalg.eigvals(Mf)
        rho = float(np.max(np.abs(ev)))
        if not np.isfinite(rho) or rho >= 0.999:
            return (False, rho, it + 1, rho)
        yf = np.array([YFm[a] / SC for a in range(m2)])
        try:
            rn = FL.solve(np.eye(m2) - Mf, margin * yf + 1e-30)
        except np.linalg.LinAlgError:
            return (False, rho, it + 1, rho)
        if not np.all(np.isfinite(rn)) or np.any(rn <= 0):
            return (False, rho, it + 1, rho)
        r = [max(int(rn[a] * SC) + 1, 1) for a in range(m2)]
    return (False, None, iters, rho)

def posT(D, e):
    k, n = (D['k'], D['n'])
    N = k + n
    X = TM.Ctx(k, D['h'])
    P = X.P

    def par(t):
        lin = [SC if s == t else 0 for s in range(k)]
        return ((D['pc'][t], lin, {p: 0 for p in P}, 0), TM.tconst(0, k))

    def unk(j):
        return ((D['cR'][j], list(D['V'][j][:k]), {p: 0 for p in P}, D['rR'][j]), (D['cI'][j], list(D['V'][n + j][:k]), {p: 0 for p in P}, D['rI'][j]))

    def envX(t):
        if t < k:
            return par(t)
        if t < N:
            return unk(t - k)
        return (TM.tconst(0, k), TM.tconst(0, k))
    Tm = TM.ceval(e, envX, X, {})[0]
    dev = TM.linmag(Tm, X.h) + TM.quadmag(Tm, X.h) + Tm[3]
    return (dev < Tm[0], (Tm[0] - dev) / max(abs(Tm[0]), 1))

def nzE(D, e):
    if not all((ht >= 0 for ht in D['h'])):
        return False
    z = GA.aeval_box(D, e)
    h = D['h']
    re_ok = GA.arad(z[0], h) < abs(z[0][0])
    im_ok = GA.arad(z[1], h) < abs(z[1][0])
    return bool(re_ok or im_ok)

def kill_order(K, pc, z0):
    env = list(pc) + list(z0)
    sc = []
    for kid, e in K.kills.items():
        v = C.feval(e, env)
        sc.append((-(v.real / max(size(v), 1e-300)), kid))
    sc.sort()
    return [kid for _, kid in sc]
