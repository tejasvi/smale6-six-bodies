import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gk_aa_v1 as GA
import gk_tm2_v1 as TM
import npa_ce_v1 as C
import fixed as X
SC = GA.SC

class Kind:

    def __init__(self, spec, k, n, H):
        self.k, self.n = (k, n)
        self.F = [C.load(t, H) for t in spec['rows']]
        assert len(self.F) == n and k == 3
        self.kills = {kid: C.load(t, H) for kid, t in spec['kills'].items()}
        self.ex = C.load(spec['ex'], H)
        self.ey = C.load(spec['ey'], H)
        self.sg = spec.get('sg', [])
        N = k + n
        self.S = [[GA.slope3(self.F[i], k + j, N) for j in range(n)] for i in range(n)]
        self.X = X.System(self.F)

    def newton(self, p, z, it=40):
        return self.X.newton(p, z, it)

def realify(M):
    return [[int(round(v.real * SC)) for v in r] + [int(round(-v.imag * SC)) for v in r] for r in M] + [[int(round(v.imag * SC)) for v in r] + [int(round(v.real * SC)) for v in r] for r in M]

def make_record(K, pc, h, z0, third=False):
    """the numbers of the tube round the solution z0 over the box pc +- h, in units of 1/SC; third: with the coefficients of the branch to order three"""
    k, n = (K.k, K.n)
    V, Y, Y1, T = K.X.record(pc, h, z0, third)
    D = dict(k=k, n=n, F=K.F)
    D['pc'] = [int(round(pc[t] * SC)) for t in range(k)]
    D['h'] = [int(round(h[t] * SC)) for t in range(k)]
    D['cR'] = [int(round(z0[j].real * SC)) for j in range(n)]
    D['cI'] = [int(round(z0[j].imag * SC)) for j in range(n)]
    D['V'] = [[int(round(V[j][t].real * SC)) for t in range(k)] for j in range(n)] + [[int(round(V[j][t].imag * SC)) for t in range(k)] for j in range(n)]
    D['Y'] = realify(Y)
    D['Y1'] = [realify(y) for y in Y1]
    return (D, T)

def radii(M, y, margin):
    """the radii r with r = M r + margin * y, or nothing if the largest eigenvalue of M is .999 or more, or a radius is not positive; M, y: whole numbers in units of 1/SC"""
    m = len(y)
    A = [[v / SC for v in r] for r in M]
    if not X.below(A, 0.999):
        return None
    r = X.solve([[(1.0 if a == b else 0.0) - A[a][b] for b in range(m)] for a in range(m)], [margin * (v / SC) + 1e-30 for v in y])
    if not all(X.math.isfinite(v) for v in r) or any(v <= 0 for v in r):
        return None
    return [max(int(v * SC) + 1, 1) for v in r]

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
