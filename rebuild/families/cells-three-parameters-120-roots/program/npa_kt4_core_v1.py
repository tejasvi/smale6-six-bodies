#!/usr/bin/env python3
"""npa_kt4_core_v1.py: build(spec, key, zeta, box3, H, want_kills): one record of order 4 around a root: centre, cubic shift of the unknowns along
the parameters, approximate inverse, radii, the bound in exact integers."""
import os
import sys
import time
import itertools
from fractions import Fraction
sys.dont_write_bytecode = True
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import kt4_twin_v1 as KT4  # noqa: E402
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
os.environ.setdefault("OMP_NUM_THREADS", "1")
import numpy as np  # noqa: E402
import npa_tm2_gen_v1 as G  # noqa: E402
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import npa_tp_taylor_v1 as TT  # noqa: E402

GA = G.GA
T2 = G.TM
SC = 2 ** 80
K3, K4, N = 3, 4, 7
_K = 3
MON = sorted(set(m for d in range(4) for m in itertools.product(range(4), repeat=_K) if sum(m) == d),
             key=lambda m: (sum(m), [-x for x in m]))
DEG = {d: [i for i, m in enumerate(MON) if sum(m) == d] for d in range(4)}


def q_poly3(zj, pcI, maxdeg=3):
    terms = []
    for d in range(2, maxdeg + 1):
        for ix in DEG[d]:
            w = zj.c[ix]; wr, wi = int(round(w.real * SC)), int(round(w.imag * SC))
            if wr == 0 and wi == 0: continue
            t = ('cst', wr, wi)
            for s, e in enumerate(MON[ix]):
                for _ in range(e): t = ('mul', t, ('sub', ('var', s), ('cst', pcI[s], 0)))
            terms.append(t)
    if not terms: return ('cst', 0, 0)
    r = terms[0]
    for x in terms[1:]: r = ('add', r, x)
    return r


class _KT3:
    MON = MON
    q_poly3 = staticmethod(q_poly3)


KT3 = _KT3


def to_tuple(e):
    if e[0] in ('cst', 'var'):
        return tuple(e)
    return (e[0],) + tuple(to_tuple(x) for x in e[1:])


def to_list(e):
    if e[0] in ('cst', 'var'):
        return list(e)
    return [e[0]] + [to_list(x) for x in e[1:]]


def subst(e, sig, memo):
    k = id(e)
    if k in memo:
        return memo[k]
    t = e[0]
    if t == 'var':
        r = sig(e[1])
    elif t == 'cst':
        r = e
    else:
        r = (t,) + tuple(subst(x, sig, memo) for x in e[1:])
    memo[k] = r
    return r


class TPc:
    def __init__(self, c):
        self.c = c


def build(spec, key, zeta, box3, H, want_kills=True):
    lo, hi = [], []
    for part in box3.split(','):
        a, b = part.split(':')
        lo.append(Fraction(a))
        hi.append(Fraction(b))
    pcF = [(a + b) / 2 for a, b in zip(lo, hi)]
    hF = [(b - a) / 2 for a, b in zip(lo, hi)]
    pc = np.array([float(x) for x in pcF])
    h = np.array([float(x) for x in hF])
    t0 = time.time()
    rows3 = [to_tuple(r) for r in spec['rows']]
    Kd = G.Kind({'rows': spec['rows'], 'kills': {}, 'ex': ['var', 3], 'ey': ['var', 4]}, K3, N, H)
    z = np.array([complex(float(a), float(b)) for a, b in zeta])
    z0, conv = Kd.newton(pc, z, 40)
    D3, cond = G.make_record(Kd, pc, h, z0, 1e-6)
    _, Jz0, _ = Kd.jac(pc, z0)
    zt, tmonos, tres = TT.taylor(rows3, K3, N, pc, z0, 3, Jz0)
    coef = zt.T
    pcI3 = [int(round(float(x) * SC)) for x in pcF]
    Q = [KT3.q_poly3(TPc([coef[i][j] for i in range(len(KT3.MON))]), pcI3, 3) for j in range(N)]

    def sig(v):
        if v < K3:
            return ('var', v)
        if v < K3 + N:
            return ('add', ('var', v + 1), Q[v - K3])
        raise ValueError('row reads var %d' % v)
    memo = {}
    F4 = [subst(f, sig, memo) for f in rows3]
    D = {'k': K4, 'n': N, 'F': F4, 'pc': list(D3['pc']) + [0], 'h': list(D3['h']) + [0],
         'cR': [int(round(v.real * SC)) for v in z0], 'cI': [int(round(v.imag * SC)) for v in z0],
         'V': [list(row) + [0] for row in D3['V']], 'Y': D3['Y'],
         'Y1': list(D3['Y1']) + [[[0] * (2 * N) for _ in range(2 * N)]], 'rR': [1] * N, 'rI': [1] * N}
    slopes = [[GA.slope3(F4[i], K4 + j, K4 + N) for j in range(N)] for i in range(N)]
    hI = list(D['h'])
    yfm = [KT4.P.t4mag(y, hI) for y in KT4.yf4(D)]
    m2 = 2 * N

    def rowq_at(r):
        D['rR'], D['rI'] = r[:N], r[N:]
        _, Mm = T2.parts(D, slopes)
        return [yfm[a] * SC + sum(Mm[a][b] * r[b] for b in range(m2)) for a in range(m2)], Mm

    def ratio(rq, r):
        return max(min(rq[a] * 10 ** 6 // max(r[a] * SC, 1), 10 ** 30) / 10 ** 6 for a in range(m2))
    ok, best, rq, r = False, None, None, None
    for mg in (1.3, 1.05, 2.0):
        r = [max(2 * yfm[a], 1) for a in range(m2)]
        for it in range(12):
            rq, Mm = rowq_at(r)
            w = ratio(rq, r)
            if best is None or w < best[0]:
                best = (w, list(r), rq)
            if all(rq[a] < r[a] * SC for a in range(m2)):
                ok = True
                break
            Mf = np.array([[Mm[a][b] / SC for b in range(m2)] for a in range(m2)])
            rho = float(np.max(np.abs(np.linalg.eigvals(Mf))))
            if not np.isfinite(rho) or rho >= 0.999:
                break
            try:
                rn = np.linalg.solve(np.eye(m2) - Mf, mg * np.array([yfm[a] / SC for a in range(m2)]) + 1e-30)
            except np.linalg.LinAlgError:
                break
            if not np.all(np.isfinite(rn)) or np.any(rn <= 0):
                break
            r = [max(int(rn[a] * SC) + 1, 1) for a in range(m2)]
        if ok:
            break
    if not ok:
        r = [max(yfm[a], 1) for a in range(m2)]
        r0 = max(r)
        for it in range(80):
            rq, Mm = rowq_at(r)
            w = ratio(rq, r)
            if best is None or w < best[0]:
                best = (w, list(r), rq)
            if all(rq[a] < r[a] * SC for a in range(m2)):
                ok = True
                break
            rn = [max(r[a], (105 * rq[a]) // (100 * SC) + 1) for a in range(m2)]
            if max(rn) > 10 ** 8 * r0 or rn == r:
                break
            r = rn
    if ok:
        worst = ratio(rq, r)
        rowq = rq
    else:
        worst, r, rowq = best
    D['rR'], D['rI'] = r[:N], r[N:]
    ell = KT4.ell4(rowq)
    okE = bool(ok and KT4.ellok4(D, slopes, ell))
    kills, nz = {}, {}
    if okE and want_kills:
        memok = {}
        for kid, e in spec.get('kills', {}).items():
            try:
                pk, mgn = G.posT(D, subst(to_tuple(e), sig, memok))
            except Exception as ex:
                pk, mgn = False, repr(ex)[:80]
            kills[kid] = [bool(pk), mgn if isinstance(mgn, (int, float, str)) else str(mgn)]
        for nm in ('ex', 'ey'):
            if nm in spec:
                try:
                    nz[nm] = bool(G.nzE(D, subst(to_tuple(spec[nm]), sig, memok)))
                except Exception as ex:
                    nz[nm] = repr(ex)[:80]
    return {'meta': {'tool': 'npa_kt4_record_v2', 'key': key, 'box3': box3, 'cond': cond, 'taylor_resid': tres,
                     'newton_conv': bool(conv), 'secs': round(time.time() - t0, 1),
                     'layout': 'k = 4: var 0 s, 1 p, 2 P, 3 dummy (h 0); unknowns var 4 + j; F = csubst sh rowF3 (sh: var 3 + j -> var 4 + j + Q_j)'},
            'ok_ellOK4': okE, 'ell_worst': worst,
            'D': {f: D[f] for f in ('k', 'n', 'pc', 'h', 'cR', 'cI', 'V', 'rR', 'rI', 'Y', 'Y1')},
            'F': [to_list(f) for f in F4], 'Q': [to_list(q) for q in Q], 'ell': ell, 'kills_order2': kills, 'nz_order2': nz}

