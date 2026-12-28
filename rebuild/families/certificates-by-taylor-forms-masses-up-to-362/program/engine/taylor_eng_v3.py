#!/usr/bin/env python3

import sys, math, itertools, importlib.util, time
import numpy as np

KIT = __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), 'kit')

def _load(name, f):
    spec = importlib.util.spec_from_file_location(name, KIT + '/' + f)
    m = importlib.util.module_from_spec(spec)
    saved = sys.argv
    sys.argv = ['x']
    spec.loader.exec_module(m)
    sys.argv = saved
    return m

cl = _load('b4cl', 'b4_cl_v2.py')
c1 = cl.c1
gk = c1.gk
mp = cl.mp
SC = c1.SC

def l1(z):
    return np.abs(z.real) + np.abs(z.imag)

class Ring:
    def __init__(self, D):
        self.D = D
        mon = [m for m in itertools.product(range(D + 1), repeat=3) if sum(m) <= D]
        mon.sort(key=lambda m: (sum(m), m))
        self.mon = mon
        self.n = len(mon)
        idx = {m: i for i, m in enumerate(mon)}
        self.var = [idx[tuple(1 if s == t else 0 for s in range(3))] if D >= 1 else None for t in range(3)]
        self.deg = np.array([sum(m) for m in mon])
        I, J, K, TI, TJ = [], [], [], [], []
        for i, a in enumerate(mon):
            for j, b in enumerate(mon):
                s = (a[0] + b[0], a[1] + b[1], a[2] + b[2])
                if sum(s) <= D:
                    I.append(i); J.append(j); K.append(idx[s])
                else:
                    TI.append(i); TJ.append(j)
        self.I, self.J = np.array(I), np.array(J)
        self.S = np.zeros((len(I), self.n))
        self.S[np.arange(len(I)), K] = 1.0
        self.T = np.zeros((self.n, self.n))
        if TI:
            self.T[TI, TJ] = 1.0
        self.trunc = {}
        for Dt in range(D + 1):
            I2, J2, K2, T2 = [], [], [], np.zeros((self.n, self.n))
            for i, a in enumerate(mon):
                for j, b in enumerate(mon):
                    s_ = (a[0] + b[0], a[1] + b[1], a[2] + b[2])
                    if sum(s_) <= Dt:
                        I2.append(i); J2.append(j); K2.append(idx[s_])
                    else:
                        T2[i, j] = 1.0
            S2 = np.zeros((len(I2), self.n))
            S2[np.arange(len(I2)), K2] = 1.0
            self.trunc[Dt] = (np.array(I2), np.array(J2), S2, T2)

    def const(self, c, shape=()):
        P = np.zeros(shape + (self.n,), dtype=complex)
        P[..., 0] = c
        return P, np.zeros(shape)

    def mul(self, A, B, Dt=None):
        PA, EA = A
        PB, EB = B
        I, J, S, T = (self.I, self.J, self.S, self.T) if Dt is None else self.trunc[Dt]
        P = (PA[..., I] * PB[..., J]) @ S
        aA, aB = l1(PA), l1(PB)
        tail = np.einsum('...p,pq,...q->...', aA, T, aB)
        E = tail + EA * (aB.sum(-1) + EB) + EB * aA.sum(-1)
        return P, E

    def matmul(self, A, B, Dt=None):
        PA, EA = A
        PB, EB = B
        I, J, S, T = (self.I, self.J, self.S, self.T) if Dt is None else self.trunc[Dt]
        P = np.einsum('ilP,ljP->ijP', PA[..., I], PB[..., J]) @ S
        aA, aB = l1(PA), l1(PB)
        tail = np.einsum('ilp,pq,ljq->ij', aA, T, aB)
        E = tail + EA @ (aB.sum(-1) + EB) + aA.sum(-1) @ EB
        return P, E

    def matvec(self, A, v, Dt=None):
        P, E = self.matmul(A, (v[0][:, None, :], v[1][:, None]), Dt)
        return P[:, 0, :], E[:, 0]

def tadd(A, B):
    return A[0] + B[0], A[1] + B[1]

def tsub(A, B):
    return A[0] - B[0], A[1] + B[1]

def tmag(A):
    return l1(A[0]).sum(-1) + A[1]

def tnc(A):

    return l1(A[0][..., 1:]).sum(-1) + A[1]

def strip(A):
    return A[0], np.zeros_like(A[1])

def zmat(a, b):
    z = {(0, 1): 1, (0, 2): 1, (0, 3): 1, (1, 2): 1, (1, 3): a, (2, 3): b}
    return [[0 if i == j else complex(z[(min(i, j), max(i, j))]) for j in range(4)] for i in range(4)]

def amat_tm(R, rc, h, a, b):
    Z = zmat(a, b)
    P = np.zeros((4, 4, R.n), dtype=complex)
    for i in range(4):
        for j in range(4):
            if i == j:
                continue
            if j == 0:
                P[i, j, 0] = Z[i][j]
            else:
                P[i, j, 0] = Z[i][j] * rc[j - 1]
                if R.D >= 1:
                    P[i, j, R.var[j - 1]] = Z[i][j] * h[j - 1]
    return P, np.zeros((4, 4))

def F_tm(R, y, A):
    return tsub(R.mul(y, y), R.matvec(A, y))

def J_tm(R, y, A):
    P = -A[0].copy()
    E = A[1].copy()
    for i in range(4):
        P[i, i] = P[i, i] + 2 * y[0][i]
        E[i, i] = E[i, i] + 2 * y[1][i]
    return P, E

def expand_solution(R, y0, rc, h, a, b):
    A = amat_tm(R, rc, h, a, b)
    y = R.const(np.array([complex(v) for v in y0]), (4,))
    J0 = np.array([[(2 * complex(y0[i]) if i == j else 0) - A[0][i, j, 0] for j in range(4)] for i in range(4)])
    J0i = np.linalg.inv(J0)
    for it in range(2 * (R.D + 2)):
        F = F_tm(R, y, A)[0]
        y = (y[0] - J0i @ F, np.zeros(4))
    return y, A, J0i

def precond(R, y, A, J0i, DY=None):
    J = strip(J_tm(R, y, A))
    X = (np.zeros((4, 4, R.n), dtype=complex), np.zeros((4, 4)))
    X[0][..., 0] = J0i
    I2 = R.const(2 * np.eye(4), (4, 4))
    for it in range(R.D + 2):
        JX = R.matmul(J, X)
        X = strip(R.matmul(X, tsub(I2, JX)))
    if DY is not None and DY < R.D:
        P = X[0].copy()
        P[..., R.deg > DY] = 0
        X = (P, X[1])
    return X

TRUNC = {'DF': 0, 'DM': None, 'DK': 1, 'Z': 1}

def record_check(R, y, A, Y, DY=None, Z=None):

    DYt = R.D if DY is None else DY
    if TRUNC['DM'] is not None:
        DYt = min(R.D, TRUNC['DM'])
    F = F_tm(R, y, A)
    YF = R.matvec(Y, F, min(R.D, TRUNC['DF']))
    delta = float(np.max(tmag(YF)))
    J = J_tm(R, y, A)
    YJ = R.matmul(Y, J, DYt)
    M = tsub(R.const(np.eye(4), (4, 4)), YJ)
    kap0 = float(np.max(tmag(M).sum(-1)))
    ynorm = float(np.max(tmag(Y).sum(-1)))
    kapZ = 0.0
    if Z is not None:
        ZY = R.matmul((Z[..., None] * (np.arange(R.n) == 0), np.zeros((4, 4))), Y, DYt)
        N = tsub(R.const(np.eye(4), (4, 4)), ZY)
        kapZ = float(np.max(tmag(N).sum(-1)))
    disc = (1 - kap0) ** 2 - 8 * ynorm * delta
    if kap0 >= 1 or disc <= 0 or kapZ >= 1:
        return dict(ok=False, delta=delta, kap0=kap0, ynorm=ynorm, kapZ=kapZ)
    rlo = ((1 - kap0) - math.sqrt(disc)) / (4 * ynorm)
    rhi = ((1 - kap0) + math.sqrt(disc)) / (4 * ynorm)
    return dict(ok=True, delta=delta, kap0=kap0, ynorm=ynorm, kapZ=kapZ, rlo=rlo, rhi=rhi)

def real_parts(y, r):

    re = (y[0].real.astype(complex), y[1] + r)
    im = (y[0].imag.astype(complex), y[1] + r)
    return re, im

def kills(R, y, rc, h, r):
    rho = [None] * 3
    for t in range(3):
        P = np.zeros(R.n, dtype=complex)
        P[0] = rc[t]
        P[R.var[t]] = h[t]
        rho[t] = (P, 0.0)
    yr = (y[0], y[1] + r)
    DK = min(R.D, TRUNC['DK'])
    cube = lambda v: R.mul(v, R.mul(v, v, DK), DK)
    yj = [(yr[0][j], yr[1][j]) for j in range(4)]
    g = cube(yj[0])
    for t in range(3):
        g = tadd(g, R.mul(rho[t], cube(yj[t + 1]), DK))
    g0 = g[0][0]
    gmargin = float(abs(g0) - tnc(g))

    lo = np.zeros(4)
    hi = np.zeros(4)
    for j in range(4):
        xj = (y[0][j], y[1][j] + r)
        xc = (np.conj(y[0][j]), y[1][j] + r)
        sj = R.mul(xj, xc, DK)
        lo[j] = sj[0][0].real - tnc(sj)
        hi[j] = l1(sj[0][0]) + tnc(sj)
    rk = None
    for i in range(4):
        for j in range(4):
            if i != j and lo[j] > 0 and lo[j] ** 3 > 256 * hi[i] ** 3:
                rk = (i, j)
    nzj = np.abs(y[0][:, 0]) - tnc(y) - r
    return dict(gkill=gmargin > 0, gmargin=gmargin, rkill=rk, nz=bool(np.any(nzj > 0)))

def tm_disjoint(R, ya, ra, yb, rb):
    d = tsub(ya, yb)
    lo = np.abs(d[0][:, 0]) - tnc(d)
    return bool(np.any(lo > ra + rb))

def int_box(lb):

    pc, h = [], []
    with mp.workdps(60):
        for t in range(3):
            lo = int(mp.floor(mp.power(2, mp.mpf(lb[2 * t])) * SC))
            hi = int(mp.ceil(mp.power(2, mp.mpf(lb[2 * t + 1])) * SC))
            c = (lo + hi) // 2
            pc.append(c)
            h.append(hi - c)
    return pc + [c1.S3C], h + [c1.S3H]

def solve(cname, pc):
    A_ce, B_ce, lA, lB, la, lb_, singular = c1.CLASSES[cname]
    m = [mp.mpf(pc[t]) / SC for t in range(3)]
    s = mp.mpf(pc[3]) / SC
    a, b = c1.coef_values(cname, s)
    want = 14 if singular else 15
    Am, sols = c1.solve_all(m, a, b, want)
    return dict(A_ce=A_ce, B_ce=B_ce, m=m, a=a, b=b, want=want, Am=Am, sols=sols)

def csep(u, v):
    return max(abs(u[t] - v[t]) for t in range(4))

def find_pairs(cent, bad):

    n = len(cent)
    nn = [min((j for j in range(n) if j != i), key=lambda j: csep(cent[i], cent[j])) for i in range(n)]
    pairs = []
    used = set()
    for i in sorted(bad):
        if i in used:
            continue
        j = nn[i]
        if nn[j] != i:
            return None
        pairs.append((min(i, j), max(i, j)))
        used.add(i); used.add(j)
    return pairs

def cluster_tm(R, Dc, h_int):

    P = np.zeros((4, R.n), dtype=complex)
    E = np.zeros(4)
    for j in range(4):
        P[j, 0] = complex(Dc['cR'][j], Dc['cI'][j]) / SC
        for t in range(3):
            P[j, R.var[t]] = complex(Dc['V'][j][t], Dc['V'][4 + j][t]) * h_int[t] / SC / SC
        E[j] = (Dc['rR'][j] + Dc['rI'][j]) / SC + (abs(Dc['V'][j][3]) + abs(Dc['V'][4 + j][3])) * h_int[3] / SC / SC
    return P, E

def try_clusters(S, pc, h, pairs):

    out = []
    infos = []
    for (i, j) in pairs:
        try:
            okc, Dcl, Dc, cinfo = cl.cluster_record(S['A_ce'], S['B_ce'], S['sols'][i], S['sols'][j], S['Am'], S['m'], pc, h)
        except Exception as ex:
            return False, out, [dict(err=repr(ex)[:100])]
        infos.append({k: cinfo[k] for k in ('kcheckA', 'zinvOK', 'bound', 'nzA', 'kill', 'E_float')})
        if not okc:
            return False, out, infos
        out.append(Dc)
    for a in range(len(out)):
        for b in range(a + 1, len(out)):
            if not c1.disjA(out[a], out[b]):
                return False, out, infos + ['cl-cl overlap']
    return True, out, infos

def affine_class(cname, lb, pair=False):
    t0 = time.time()
    pc, h = int_box(lb)
    try:
        info, Ds = c1.build_class(cname, pc, h, verbose=False)
    except Exception as ex:
        return dict(ok=False, okpair=False, err=repr(ex)[:120], secs=round(time.time() - t0, 2))
    res = dict(ok=bool(info['ok']), okpair=False, ncl=0, nsol=info['nsol'])
    recs = info['recs']
    bad = set(k for k, r in enumerate(recs) if not (r['kcheckA'] and r['zinvOK'] and r['nzA'] and r['kill'] is not None))
    for i1 in range(len(Ds)):
        for i2 in range(i1 + 1, len(Ds)):
            if (i1 not in bad and i2 not in bad) and not c1.disjA(Ds[i1], Ds[i2]):
                bad.add(i1); bad.add(i2)
    res['nfail'] = len(bad)
    if pair and not res['ok'] and info['nsol'] == info['want'] and 0 < len(bad) <= 4:
        cent = [[complex(Ds[k]['cR'][j], Ds[k]['cI'][j]) / SC for j in range(4)] for k in range(len(Ds))]
        pairs = find_pairs(cent, bad)
        if pairs is not None and len(pairs) <= 2:
            S = solve(cname, pc)
            okc, Dcs, cinf = try_clusters(S, pc, h, pairs)
            res['clinfo'] = cinf
            if okc:
                inpair = set(i for p in pairs for i in p)
                rest = [k for k in range(len(Ds)) if k not in inpair]
                good = all(k not in bad for k in rest)
                good = good and all(c1.disjA(Ds[k], Dc) for k in rest for Dc in Dcs)
                res['okpair'] = bool(good)
                res['ncl'] = len(pairs) if good else 0
    res['secs'] = round(time.time() - t0, 2)
    return res

_RINGS = {}

def ring(D):
    if D not in _RINGS:
        _RINGS[D] = Ring(D)
    return _RINGS[D]

def taylor_class(cname, lb, D, DY=None, pair=False, detail=False, box=None):

    t0 = time.time()
    R = ring(D)
    pc, h_int = int_box(lb) if box is None else box
    rc = [pc[t] / SC for t in range(3)]
    h = [h_int[t] / SC for t in range(3)]
    try:
        S = solve(cname, pc)
    except Exception as ex:
        return dict(ok=False, okpair=False, err=repr(ex)[:120], secs=round(time.time() - t0, 2))
    a, b = complex(S['a']), complex(S['b'])
    sols = S['sols']
    if len(sols) != S['want']:
        return dict(ok=False, okpair=False, nfail=-1, err='nsol %d' % len(sols), secs=round(time.time() - t0, 2))
    recs = []
    for y0 in sols:
        y, A, J0i = expand_solution(R, y0, rc, h, a, b)
        Y = precond(R, y, A, J0i, DY)
        c0 = y[0][:, 0]
        Zm = np.array([[(2 * c0[i] if i == j else 0) - A[0][i, j, 0] for j in range(4)] for i in range(4)])
        kc = record_check(R, y, A, Y, DY, Zm if TRUNC['Z'] else None)
        rec = dict(y=y, kc=kc, r=None, good=False, why='kraw')
        if kc['ok']:
            r = min(4 * kc['rlo'], math.sqrt(kc['rlo'] * kc['rhi']))
            kk = kills(R, y, rc, h, r)
            rec['r'] = r
            rec['kk'] = kk
            if not kk['nz']:
                rec['why'] = 'nz'
            elif not (kk['gkill'] or kk['rkill'] is not None):
                rec['why'] = 'kill'
            else:
                rec['good'] = True
                rec['why'] = ''
        recs.append(rec)
    bad = set(k for k, r in enumerate(recs) if not r['good'])
    n = len(recs)
    for i1 in range(n):
        for i2 in range(i1 + 1, n):
            if i1 in bad or i2 in bad:
                continue
            if not tm_disjoint(R, recs[i1]['y'], recs[i1]['r'], recs[i2]['y'], recs[i2]['r']):
                bad.add(i1); bad.add(i2)
    res = dict(ok=not bad, okpair=False, ncl=0, nfail=len(bad),
               why=sorted(set(recs[k]['why'] or 'disj' for k in bad)),
               allg=bool(recs) and all(r.get('kk', {}).get('gkill', False) for r in recs))
    if pair and bad and len(bad) <= 4:
        cent = [[complex(v) for v in y0] for y0 in sols]
        pairs = find_pairs(cent, bad)
        if pairs is not None and len(pairs) <= 2:
            okc, Dcs, cinf = try_clusters(S, pc, h_int, pairs)
            res['clinfo'] = cinf
            if okc:
                inpair = set(i for p in pairs for i in p)
                rest = [k for k in range(n) if k not in inpair]
                good = all(k not in bad for k in rest)
                if good:
                    Ts = [cluster_tm(R, Dc, h_int) for Dc in Dcs]
                    good = all(tm_disjoint(R, recs[k]['y'], recs[k]['r'], Tc, 0.0) for k in rest for Tc in Ts)
                res['okpair'] = bool(good)
                res['ncl'] = len(pairs) if good else 0
    if detail:
        res['recs'] = [dict(why=r['why'], kap0=round(r['kc']['kap0'], 4), delta=r['kc']['delta'], ynorm=round(r['kc']['ynorm'], 3),
                            r=r['r']) for r in recs]
    res['secs'] = round(time.time() - t0, 2)
    return res

if __name__ == '__main__':
    args = sys.argv[1:]
    cname = args[0]
    lb = [float(x) for x in args[1:7]]
    eng = args[7] if len(args) > 7 else 'T3'
    if eng.startswith('A'):
        print(cname, lb, eng, affine_class(cname, lb, pair=eng.endswith('p')))
    else:
        D = int(eng[1])
        DY = int(eng[eng.index('y') + 1]) if 'y' in eng else None
        print(cname, lb, eng, taylor_class(cname, lb, D, DY, pair=eng.endswith('p'), detail=True))
