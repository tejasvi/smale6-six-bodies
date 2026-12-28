import math
import os
import time

import numpy as np

import cell_v1 as C1
import fast_lib_v1 as F
import fmir_v1 as M
import killtree_v1 as KT
import treep_v1 as TP

Q, ONE = 1 << 30, 1 << 60
SG = np.array([1, 1, -1, -1, -1])
LADDER = ((32, 2, 11), (32, 4, 11), (28, 6, 12), (22, 6, 18), (14, 6, 28))
G16 = np.arange(16)
AM = (G16[:, None, None] + G16[None, :, None] + 0 * G16[None, None, :]).astype(float)
AT = (0 * G16[:, None, None] + 0 * G16[None, :, None] + G16[None, None, :]).astype(float)
HI = (F.masks(16) > 6) & (F.masks(16) < 900)
G14 = np.arange(14)
AM1 = (G14[:, None, None] + G14[None, :, None] + 0 * G14[None, None, :]).astype(float)
AT1 = (0 * G14[:, None, None] + 0 * G14[None, :, None] + G14[None, None, :]).astype(float)
HI1 = (F.masks(14) > 6) & (F.masks(14) <= 11)
MT = [(m, t) for m in range(6) for t in range(8)]
DEG7 = M.degs(7)
TAILUP = 2.0
NOPAIR = {}
banned = lambda L, cell: L in NOPAIR and cell['hq'] ** 2 * (cell['T1q'] - cell['T0q']) > NOPAIR[L]

def too_wide(L, cell, vals, tube=None):

    for lim, s0, ch0 in (cell.get('ban') or {}).get(tuple(L), ()):
        zs = [[v[0], v[1]] + [1 / v[2 + i] if k in ch0 else v[2 + i] for i, k in enumerate(('12', '13', '23'))] for v in vals]
        d = max(abs(zs[u][s0] - zs[v][s0]) for u in range(len(zs)) for v in range(u))
        if tube is not None and tube[0] == s0 and tuple(tube[1]) == tuple(ch0):
            d = max(d, tube[2])
        if d > lim:
            return True
    return False
BIG = 150.0
FACW = (1.02, 1.04, 1.06, 1.09, 1.13, 1.18, 1.25, 1.35, 1.5)
PMIN, PRATE, PEACH = int(os.environ.get('PAIRMIN', '60')), 0.05, 6
GMOST = 24

def tails(C, sz, tracked):
    hi, am, at = (HI, AM, AT) if tracked else (HI1, AM1, AT1)
    A = np.abs(C)[:, hi] / sz[:, None]
    e1, e2 = am[hi], at[hi]
    return np.array([float(np.max((A * 2.0 ** (-m * e1 - t * e2)).sum(axis=1))) for m, t in MT])

def rd(A, B):
    return float(np.minimum(np.abs(A - B) / (0.5 * (np.abs(A) + np.abs(B)) + 0.02), np.abs(1 / A - 1 / B) / (0.5 * (np.abs(1 / A) + np.abs(1 / B)) + 0.02)).max())

def rnd_abs(K, cE):
    u = 2.0 ** (cE - 60)
    return np.floor(K.real / u + 0.5) * u + 1j * (np.floor(K.imag / u + 0.5) * u)

def rnd_rel(KY, yT, yK):

    A = np.where(DEG7 <= yT, KY, 0)
    out = []
    for p in (A.real, A.imag):
        m = np.max(np.abs(p), axis=(-3, -2, -1), keepdims=True)
        e = np.maximum(0, np.floor(np.log2(np.maximum(m, 2.0 ** -60) * 2.0 ** 60)) + 1 - yK)
        u = 2.0 ** (e - 60)
        out.append(np.floor(p / u + 0.5) * u)
    return out[0] + 1j * out[1]

IX7 = [a for a in np.ndindex(7, 7, 7) if sum(a) <= 6]

def to_int(ly, A):

    re, im = {}, {}
    for a in IX7:
        z = A[a]
        if z.real:
            re[a] = int(z.real * 2.0 ** 60)
        if z.imag:
            im[a] = int(z.imag * 2.0 ** 60)
    return ly.pack(re), ly.pack(im)

def icbrt_up(n):
    x = int(round(n ** (1.0 / 3)))
    while x ** 3 >= n:
        x -= 1
    while x ** 3 < n:
        x += 1
    return x

def icbrt_dn(n):
    x = int(round(n ** (1.0 / 3)))
    while x ** 3 > n:
        x -= 1
    while (x + 1) ** 3 <= n:
        x += 1
    return x

TOP = ((0, 0, 0), (1, 1, 1), 0)

def half(P, i, sg):

    cn, hn, k = P
    c, h = [2 * v for v in cn], [2 * v for v in hn]
    c[i], h[i] = 2 * cn[i] + sg * hn[i], hn[i]
    return tuple(c), tuple(h), k + 1

def leaf_data(kd, P, Tc, dT):

    cn, hn, k = P
    if kd == 2:
        T1 = Tc - ((-dT * (cn[2] + hn[2])) >> k)
        th = icbrt_up(T1 << 60)
        kl = ((1 << 10) * ((th << 30) ** 3 + (th ** 2 + (1 << 60)) ** 3)) // (th << 30) ** 3
        return (kd, T1, th, kl, 0, 0, 0)
    if kd == 3:
        T0 = Tc + ((dT * (cn[2] - hn[2])) >> k)
        tl = icbrt_dn(T0 << 60)
        kh = -((-(1 << 10) * ((tl << 30) ** 3 + (tl ** 2 + (1 << 60)) ** 3)) // (tl << 30) ** 3)
        return (kd, 0, 0, 0, T0, tl, kh)
    return (kd, 0, 0, 0, 0, 0, 0)

N8 = 8
G8 = np.arange(N8)
QLIM = 0.44

_ST1 = F.series_track

def series_track2(P, chart, Z0, N, rho=0.25, N1=14, d1=11, batch=24, sysm=None, its=6, jmax=0.35):

    out = _ST1(P, chart, Z0, N, rho=rho, N1=N1, d1=d1, batch=batch, sysm=sysm, its=its, jmax=jmax)
    for r2 in (rho, 0.4 * rho):
        bad = np.where(~out['ok'] & ~(out['first'] < 1e-12))[0]
        if not len(bad):
            break
        o2 = _ST1(P, chart, Z0[bad], N, rho=r2, N1=N1, d1=d1, batch=batch, sysm=sysm, its=14, jmax=jmax)
        for q, i in enumerate(bad):
            if o2['ok'][q] or (o2['first'][q] < out['first'][i] and r2 == rho):
                STAT_['more'] += 1
                for nm in ('ok', 'jump', 'last', 'first', 'C1'):
                    out[nm][i] = o2[nm][q]
                for k in range(len(out['z'])):
                    out['z'][k][i] = o2['z'][k][q]
    return out

STAT_ = dict(more=0)
DBG_ = bool(os.environ.get('MMDBG'))
F.series_track = series_track2

def small_taylor(P, sysm, Z0, rho=0.04):

    n, nc = sysm.n, Z0.shape[0]
    T1 = F.torus(N8, 1.0)
    pv1 = [np.asarray(v, dtype=complex) if np.ndim(v) else v for v in P.base(rho, rho, T=T1)]
    with np.errstate(all='ignore'):
        z = [np.repeat(Z0[:, k][:, None], N8 ** 3, axis=1).astype(complex) for k in range(n)]
        z, e1 = F.newton_b(sysm, z, pv1, 7)
        if np.any(~(e1 < 1e-9)):
            z, e1 = F.newton_b(sysm, z, pv1, 7)
        Cs = [F.fft3(v, N8) for v in z]
    out = []
    for i in range(nc):
        if not e1[i] < 1e-9:
            out.append(None)
            continue
        sz = np.array([abs(Cs[k][i][0, 0, 0]) + 0.05 for k in range(n)])
        A = np.zeros((3, 5))
        for ax in range(3):
            for d in range(1, 5):
                ix = [0, 0, 0]
                ix[ax] = d
                A[ax, d] = float(np.max(np.array([abs(Cs[k][i][tuple(ix)]) for k in range(n)]) / sz)) * rho ** (-d)
        out.append(A)
    return out

def pair_shape(A):

    r = []
    for ax in range(3):
        a = A[ax]
        r.append(max((a[4] / a[2]) ** 0.5, a[3] / a[2]) if a[2] > 1e-10 else 0.0)
    return r[0] + r[1], r[2]

QTRY, QPAIR, WPAIR = 0.55, 0.42, 3.0

def pair_cost(A, B, dm, dt):
    return WPAIR * min([2.0 ** (t + 2 * m) for m in range(dm, 8) for t in range(dt, 12) if 2.0 ** -m * A + 2.0 ** -t * B <= QPAIR] or [2.0 ** 14])

def sing_shape(A):

    r = []
    for ax in range(3):
        a = A[ax]
        q = [2.0 * a[3] / a[2] if a[2] > 1e-9 else 0.0, 1.6 * a[4] / a[3] if a[3] > 1e-9 else 0.0]
        r.append(max(q) if min(q) < 0.3 * max(q) else 0.5 * (q[0] + q[1]))
    return r[0] + r[1], r[2]

def shape_cost(A, B):

    f = lambda dm, dt: min([t + 2 * m for m in range(dm, 13) for t in range(dt, 18) if 2.0 ** -m * A + 2.0 ** -t * B <= QLIM] or [44])
    bT, bM = f(0, 1), f(1, 0)
    if bT == bM:
        bT, bM = (bT, bM + 1.0) if B >= 0.5 * A else (bT + 1.0, bM)
    b0 = min(bT, bM)
    c = min(b0, 9)
    return 2.0 ** (c + bT - b0), 2.0 ** (c + bM - b0)

def pair27(self, fi, fk, dr, tries=2, qmax=0.3):

    X, P = self.X, self.X.P
    PT, kit = X.PT, X.KITP
    chart, zi, zj = PT.common_chart(fi, fk)
    dif = [abs(a - b) for a, b in zip(zi, zj)]
    zt = None
    for sep in sorted(range(5), key=lambda k: -dif[k])[:2]:
        if dif[sep] < 1e-7:
            return dict(ok=False, why='equal')
        sysm = kit.system(chart, sep)
        st = F.series_track(P, chart, np.array([PT.sym(zi, zj, sep)], dtype=complex), self.N, sysm=sysm, jmax=0.6)
        if st['ok'][0]:
            zt = [st['z'][q][0] for q in range(10)]
            break
    if zt is None:
        return dict(ok=False, why='pair track', jump=float(st['jump'][0]))
    rk = PT.rank_charts(P, zt, chart, sep)
    b0 = [complex(np.ravel(v)[0]) for v in P.base(0.0, 0.0)]
    KEYS = ('12', '13', '23')
    cv = lambda f, ch: [f[0], f[1]] + [(1 / v if k in ch else v) for k, v in zip(KEYS, f[2:])]
    sc = []
    for tail, ch, s, w in [r for r in rk if r[0] < 30 * rk[0][0] + 1e-9][:6]:
        sc.append((PT.nonlin(kit, ch, s, PT.sym(cv(fi, ch), cv(fk, ch), s), b0[0], b0[1], b0[3], b0[4]) * (tail + 1e-13), tail, ch, s, w))
    sc.sort(key=lambda t: t[0])
    if not sc or sc[0][0] > qmax:
        return dict(ok=False, why='nonlinear', q=sc[0][0] if sc else None, tail=rk[0][0] if rk else None)
    ans = None
    for q, tail, ch, s, w in sc[:tries]:
        sysm = kit.system(ch, s)
        w2, _ = F.newton_b(sysm, [np.asarray(v)[None, :].copy() for v in w], P.base(1.0, 1.0), 2)
        U = self.tubes(ch, [0], np.stack([v[0] for v in w2])[None], (dr,), sysm=sysm)[0]
        r = U['r'][dr]
        if not r['ok']:
            ans = ans or dict(ok=False, why='tube', q=q, tail=U['tail'], lam=U['lam'], rho=r['rel'])
            continue
        ly = P.G['ly']
        rn = lambda A: {a: (int(round(A[a].real * C1.ONE)), int(round(A[a].imag * C1.ONE))) for a in np.ndindex(7, 7, 7) if sum(a) <= 6}
        cen = [(ly.pack({a: v[0] for a, v in c.items()}), ly.pack({a: v[1] for a, v in c.items()})) for c in (rn(U['K'][z]) for z in range(10))]
        kd, why = X.PDB.kill(ch, s, cen, [int(v * C1.ONE) + 1 for v in r['rad']], self.pins6x(dr), self.kl, self.kh)
        if kd is None:
            if not (ans and ans.get('zt') is not None):
                ans = dict(ok=False, why='kill', q=q, tail=U['tail'], kw=str(why)[:80], chart=ch, sep=s, zt=[v[0] for v in w2])
            continue
        return dict(ok=True, chart=ch, sep=s, kd=kd['kd'], q=q, tail=U['tail'], rel=float(np.max(r['rad'] / U['sz'])), U=U, zt=[v[0] for v in w2])
    return ans

class Fast:
    def __init__(self, X, dh, chk=25, pcost=8.0, npairs=8, log=print, leaf=1, skip=0.0):
        self.X, self.dh, self.chk, self.pcost, self.npairs, self.log, self.leaf, self.skip = X, dh, chk, pcost, npairs, log, leaf, skip
        self.cal, self.pf, self.shape, self.nzs, self.pinfo, self.pcal = [], [], {}, {}, {}, []
        C1.install(X)
        self.KI = KT.Killer(X)
        self.st = dict(tests=0, closed=0, checked=0, bad=0, t_follow=0.0, t_tube=0.0, t_kill=0.0, t_pair=0.0, t_exact=0.0, plain=0, t_tree=0.0, trees=0, leaves=0, skipped=0, pair_wait=0, probed=0, double=0)
        self.n = 0

    # ------------------------------------------------------------ cell
    def cell(self, c, cell):
        X = self.X
        ck = [cell['m1q'], cell['m2q'], cell['hq'], cell['T0q'], cell['T1q']]
        cc = C1.Cell(X, ck, cell['uc'])
        self.dh = c['dh']
        h, dh = c['H'], self.dh
        cc.pinx[dh] = h
        cc.pin[dh] = [C1.fl(h['ly'], p) for p in h['PINSH']]
        cc.pin[(6, dh)] = [C1.fl(c['ly'], p) for p in c['PINS']]
        cc.pinx[(6, 'x', dh)] = [tuple(p) for p in c['PINS']]
        cc.kl, cc.kh = c['kl'], c['kh']
        cc.grid(16)
        X.P.G['pins_r'] = {1.0: c['PINS']}
        return cc

    def mirror(self, cc, sysm, K, KY, dr):
        cen = [M.poly(K[:, q]) for q in range(sysm.n)]
        Y = [[M.poly(KY[:, i, j]) for j in range(sysm.n)] for i in range(sysm.n)]
        rho = M.residual(sysm, cen, Y, cc.pin[(6, self.dh)] if dr == 6 else cc.pin[dr], dr)
        ct = M.Contr(sysm, cen, Y, cc.pin[(6, self.dh)], 6)
        ok, rad, B, lam = M.radii(ct, rho, slack=0.015)
        return ok, rad, lam, ct, cen, Y

    def kind(self, ch, K, rad, cc, D, keep=False):

        dat = self.KI.data(ch, K, rad, cc.pin[(6, self.dh)] if D == 6 else cc.pin[D], D)
        kl, kh = cc.kl / 1024.0, cc.kh / 1024.0
        out = []
        for C, e in dat:
            got = None
            P = [(2, kl * kl * C[2] - C[3], kl * kl * e[2] + e[3], 1)]
            if kh:
                P.append((3, C[3] - kh * kh * C[2], kh * kh * e[2] + e[3], 1))
            P += [(0, C[0], e[0], 0), (1, C[1], e[1], 0), (4, C[4], e[4], 1)]
            for kd, p, er, sided in P:
                c0 = p[0, 0, 0]
                rest = float(np.abs(p).sum()) - abs(c0)
                if (c0 if sided else abs(c0)) > 1.02 * (rest + er) + 1e-14:
                    got = kd
                    break
            out.append(got)
        return (out, dat) if keep else out

    def kill_axes(self, dat, cc):

        C, e = dat
        kl, kh = cc.kl / 1024.0, cc.kh / 1024.0
        P = [(kl * kl * C[2] - C[3], kl * kl * e[2] + e[3], 1)] + ([(C[3] - kh * kh * C[2], kh * kh * e[2] + e[3], 1)] if kh else []) + [(C[0], e[0], 0), (C[1], e[1], 0), (C[4], e[4], 1)]
        best = None
        for p, er, sided in P:
            c0 = float(p[0, 0, 0]) if sided else abs(float(p[0, 0, 0]))
            q = np.abs(p)
            vM, vT = float(q[:, :, 0].sum() - q[0, 0, 0]), float(q[:, :, 1:].sum())
            if c0 <= 0:
                continue
            m = (vM + vT + float(er)) / c0
            if best is None or m < best[0]:
                best = (m, vM * (1.0 + float(er) / max(vM + vT, 1e-300)) / c0, vT * (1.0 + float(er) / max(vM + vT, 1e-300)) / c0)
        return None if best is None else (max(QLIM * 1.02 * best[1], 1e-9), max(QLIM * 1.02 * best[2], 1e-9))

    # ------------------------------------------------------------ exclusion trees
    def trees(self, ch, K, rad, cc, D, c, maxleaf):

        pins = cc.pin[(6, self.dh)] if D == 6 else cc.pin[D]
        Tc, dT = c['Tcq'], c['dTq']
        cnt = [0] * len(K)
        dead = [False] * len(K)

        def rec(ix, P, dep):

            cn, hn, k = P
            box = [(cn[i] / 2.0 ** k, hn[i] / 2.0 ** k) for i in range(3)]
            sh = lambda a: KT.shift(a.real, box) + 1j * KT.shift(a.imag, box)
            Ks = np.stack([sh(a) for a in K[ix]])
            ps = [M.Mod(sh(q.c), None, q.e, q.deg) for q in pins]
            for q in ps:
                q.L = M.l1(q.c)
            dat = self.KI.data(ch, Ks, rad[ix], ps, D)
            Tm, Th = (Tc + dT * box[2][0]) / 2.0 ** 30, dT * box[2][1] / 2.0 ** 30
            kl, kh = KT.kapT(Tm + Th) * (1 - 2e-3), KT.kapT(Tm - Th)
            out, more = {}, {0: [], 1: [], 2: []}
            for z, i in enumerate(ix):
                C, e = dat[z]
                Q_ = [(2, kl * kl * C[2] - C[3], kl * kl * e[2] + e[3], 1)]
                if math.isfinite(kh) and kh < 1e6 and Tm - Th > 0:
                    kq = kh * (1 + 2e-3)
                    Q_.append((3, C[3] - kq * kq * C[2], kq * kq * e[2] + e[3], 1))
                Q_ += [(0, C[0], e[0], 0), (1, C[1], e[1], 0), (4, C[4], e[4], 1)]
                got, best = None, None
                for kd, p, er, sided in Q_:
                    c0 = p[0, 0, 0]
                    rest = float(np.abs(p).sum()) - abs(c0)
                    a0 = c0 if sided else abs(c0)
                    if a0 > 1.02 * (rest + er) + 1e-14:
                        got = kd
                        break
                    mg = (a0 - rest - er) / (abs(c0) + rest + er + 1e-300)
                    if best is None or mg > best[0]:
                        best = (mg, p)
                if got is not None:
                    cnt[i] += 1
                    out[i] = ('leaf', leaf_data(got, P, Tc, dT))
                elif dep >= 8 or cnt[i] + 2 > maxleaf:
                    dead[i] = True
                    out[i] = None
                else:
                    p = np.abs(best[1])
                    v = [float(p.sum() - p[0].sum()), float(p.sum() - p[:, 0].sum()), float(p.sum() - p[:, :, 0].sum())]
                    more[int(np.argmax(v))].append(i)
            for ax, L in more.items():
                if not L:
                    continue
                lo = rec(L, half(P, ax, -1), dep + 1)
                L2 = [i for i in L if lo[i] is not None and cnt[i] < maxleaf and not dead[i]]
                up = rec(L2, half(P, ax, 1), dep + 1) if L2 else {}
                for i in L:
                    a_, b_ = lo[i], up.get(i)
                    out[i] = (ax, a_, b_) if a_ is not None and b_ is not None else None
            return out
        r = rec(list(range(len(K))), TOP, 0)
        return [r[i] for i in range(len(K))], cnt

    # ------------------------------------------------------------ what the parent predicts for its children
    def child_pairs(self, opl, splitT):
        fa, fb = (1.0, 0.5) if splitT else (0.5, 1.0)
        return {k: (v[0], v[1] * fa, v[2] * fb) for k, v in self.pinfo.items() if k in opl and v[0] in opl}

    def child_need(self, opl, splitT):
        dm, dt = (0, 1) if splitT else (1, 0)
        out = {}
        for k in opl:
            if k in self.need and k not in self.shape and k not in self.nzs:
                tl, th = self.need[k]
                D_ = dict(zip(MT, tl))
                out[k] = (np.array([D_.get((m + dm, t + dt), np.nan) for m, t in MT]), th)
        return out

    def predicted_fail(self, pre, labs):

        out = {}
        if self.skip > 0:
            for k in labs:
                if k in pre:
                    v, th = pre[k]
                    if np.isfinite(v[0]) and v[0] > self.skip * th and np.any(v[np.isfinite(v)] <= th):
                        out[k] = pre[k]
        return out

    # ------------------------------------------------------------ classes
    def try_batch(self, nid, c, cell, labs, batch=12):
        self.shape, self.pinfo, self.nzs = {}, {}, {}
        if len(labs) < 24:
            return self.batch_(nid, c, cell, labs, batch)
        P_ = labs[::max(1, len(labs) // 8)][:9]
        X1 = self.batch_(nid, c, cell, P_, batch)
        n1, rest = dict(self.need), [k for k in labs if k not in X1]
        if not any(v['t'] is not None for v in X1.values()):
            self.st['probed'] += len(rest)
            X1.update({k: dict(t=None, why='probe') for k in rest})
            return X1
        X2 = self.batch_(nid, c, cell, rest, batch)
        X1.update(X2)
        self.need = dict(n1, **{}) if False else {**n1, **self.need}
        return X1

    def batch_(self, nid, c, cell, labs, batch=12):
        X_, P, st = self.X, self.X.P, self.st
        ly, out, need = c['ly'], {}, {}
        t0 = time.process_time()
        pre = cell.get('pre') or {}
        sk = self.predicted_fail(pre, labs)
        labs0, labs = labs, [k for k in labs if k not in sk]
        for k in sk:
            out[k] = dict(t=None, why='skip')
            need[k] = pre[k]
        st['skipped'] += len(sk)
        if getattr(self, 'cc_nid', None) != nid:
            self.cc_, self.cc_nid = self.cell(c, cell), nid
        cc = self.cc_
        tr = cc.follow({k: cell['full'][k] for k in labs}, labs)
        P.G['pins_r'] = {1.0: c['PINS']}
        st['t_follow'] += time.process_time() - t0
        st['tests'] += len(labs)
        grp, dbl = {}, []
        for k in labs:
            v = tr[k]
            chart, z0 = X_.CX.to_chart(cell['full'][k])
            out[k] = dict(t=None, zz=(''.join(chart), [[complex(z).real, complex(z).imag] for z in z0]))
            if v['ok']:
                grp.setdefault(v['chart'], []).append(k)
            else:
                C = v['C1']
                if DBG_:
                    print('DBG track node %d class %d chart %s jump %.2g good1 %s z0 %s' % (nid, k, v['chart'], v['jump'], v['good1'], ' '.join('%.4f%+.4fi' % (complex(q).real, complex(q).imag) for q in cell['full'][k])), flush=True)
                if v['good1']:
                    need[k] = (tails(C, np.abs(C[:, 0, 0, 0]) + 0.05, False) * TAILUP, 1.0e-3)
                else:
                    need[k] = (np.array([1.0 for m, t in MT]), 0.5)
                    dbl.append(k)
                out[k]['why'] = 'track'
        if dbl:
            g2 = {}
            for k in dbl:
                chart, z0 = X_.CX.to_chart(cell['full'][k])
                g2.setdefault(chart, []).append((k, z0))
            for chart2, L2 in g2.items():
                for (k, _), A_ in zip(L2, small_taylor(P, P.system_for(chart2), np.array([z for _, z in L2], dtype=complex))):
                    if A_ is not None:
                        self.shape[k] = sing_shape(A_)
                        st['double'] += 1
        for ch, LL in grp.items():
            sysm = P.system_for(ch)
            key = X_.G.key_of(ch)
            nzi = X_.G.nz_idx(key)
            for a in range(0, len(LL), batch):
                L = LL[a:a + batch]
                t0 = time.process_time()
                Z = np.stack([tr[k]['z'] for k in L])
                K, KY, sz, tail, C = cc.fit(sysm, Z)
                ok, rad, lam, _, _, _ = self.mirror(cc, sysm, K, KY, self.dh)
                tl = [tails(C[i], sz[i], True) for i in range(len(L))]
                best = [None] * len(L)
                todo = [i for i in range(len(L)) if ok[i]]
                for lev, (cE, yT, yK) in enumerate(LADDER):
                    if not todo:
                        break
                    Kr, Yr = rnd_abs(K[todo], cE), rnd_rel(KY[todo], yT, yK)
                    o2, r2, l2, ct, cen, Y = self.mirror(cc, sysm, Kr, Yr, self.dh)

                    rho6 = M.residual(sysm, cen, Y, cc.pin[(6, self.dh)], 6)
                    o6, r6, _, _ = M.radii(ct, rho6, slack=0.015)
                    rest = []
                    for z, i in enumerate(todo):
                        wide = np.max(r2[z] / np.maximum(rad[i], 1e-18)) > 6.0 and lev + 1 < len(LADDER)
                        if o2[z] and not wide:
                            best[i] = (lev, Kr[z], Yr[z], r2[z], r6[z] if o6[z] and np.max(r6[z] / r2[z]) < 40 else None)
                        else:
                            rest.append(i)
                    todo = rest
                st['t_tube'] += time.process_time() - t0
                t0 = time.process_time()
                got = [i for i in range(len(L)) if best[i] is not None]
                for i, k in enumerate(L):
                    if best[i] is None:
                        out[k]['why'] = 'tube' if lam[i] < 0.97 else 'contraction'
                        need[k] = (tl[i], min(1.5e-3, 0.6 * tl[i][0]))
                if got:
                    KK, RR = np.stack([best[i][1] for i in got]), np.stack([best[i][3] for i in got])
                    k6, d6 = self.kind(ch, KK, RR, cc, 6, True)
                    miss = [z for z in range(len(got)) if k6[z] is None]
                    kp = [None] * len(got)
                    if self.leaf > 1:
                        t1 = time.process_time()
                        for z in miss:
                            r_ = TP.propose(d6[z][0], d6[z][1], c['Tcq'], c['dTq'], self.leaf)
                            if r_ is not None:
                                kp[z] = (r_[1], 6, TP.nleaf(r_[1]), r_[0])
                        st['t_tree'] += time.process_time() - t1
                    miss = [z for z in miss if kp[z] is None or kp[z][3] > TP.OLD7]
                    k7 = [None] * len(got)
                    if miss:
                        v7, d7 = self.kind(ch, KK[miss], RR[miss], cc, self.dh, True)
                        for y_, z in enumerate(miss):
                            k7[z] = v7[y_]
                            if v7[y_] is None and kp[z] is None and self.leaf > 1:
                                r_ = TP.propose(d7[y_][0], d7[y_][1], c['Tcq'], c['dTq'], max(2, self.leaf // 2))
                                if r_ is not None:
                                    kp[z] = (r_[1], self.dh, TP.nleaf(r_[1]), r_[0])
                    ktree = [None] * len(got)
                    if self.leaf > 1:
                        t1 = time.process_time()
                        for D in (6,):
                            q_ = [z for z in range(len(got)) if k6[z] is None and k7[z] is None and ktree[z] is None and kp[z] is None]
                            if q_:
                                tr_, cn_ = self.trees(ch, KK[q_], RR[q_], cc, D, c, min(4, self.leaf))
                                for z, t_, n_ in zip(q_, tr_, cn_):
                                    if t_ is not None:
                                        ktree[z] = (t_, D, n_)
                        st['t_tree'] += time.process_time() - t1
                    for z, i in enumerate(got):
                        k = L[i]
                        lev, Kr, Yr, rr, rp = best[i]
                        cen = [to_int(ly, Kr[q]) for q in range(5)]
                        nz = True
                        for q in nzi:
                            c0 = Kr[q][0, 0, 0]
                            r_ = float(np.abs(Kr[q].real).sum() + np.abs(Kr[q].imag).sum()) - abs(c0.real) - abs(c0.imag) + rr[q]
                            nz = nz and abs(c0) > r_ * 1.0001 + 1e-15
                        if not nz:
                            out[k]['why'] = 'nz'
                            need[k] = (tl[i], tl[i][0] * 0.5)

                            A_ = B_ = 0.0
                            for q in nzi:
                                p_ = np.abs(Kr[q].real) + np.abs(Kr[q].imag)
                                c0, vM = abs(Kr[q][0, 0, 0]), float(p_[:, :, 0].sum() - p_[0, 0, 0])
                                vT = float(p_[:, :, 1:].sum())
                                if c0 <= (vM + vT + rr[q]) * 1.0001 + 1e-15:
                                    A_, B_ = max(A_, vM / max(c0, 1e-30)), max(B_, vT / max(c0, 1e-30))
                            self.nzs[k] = (max(QLIM * 1.02 * A_, 1e-9), max(QLIM * 1.02 * B_, 1e-9))
                            continue
                        ri = [int(v * ONE) + 2 for v in rr]
                        sing, sharp = None, True
                        if rp is not None and not all(abs(Kr[q][0, 0, 0]) > (float(np.abs(Kr[q].real).sum() + np.abs(Kr[q].imag).sum()) - abs(Kr[q][0, 0, 0].real) - abs(Kr[q][0, 0, 0].imag) + rp[q]) * 1.0001 + 1e-15 for q in nzi):
                            rp = None
                        if rp is not None:
                            rpi = [int(v * ONE) + 2 for v in rp]
                            q = X_.PDA.qkill(ch, cen, rpi, c['PINS'], c['kl'], c['kh'])
                            if q is not None:
                                sing, sharp, ri = q, False, rpi
                        if sing is None:
                            if k6[z] is not None:
                                sing = dict(kd=6, l=k6[z], lm=0)
                            elif k7[z] is not None:
                                sing = dict(kd=7, l=k7[z], lm=0)
                            elif kp[z] is not None:
                                sing = dict(kd=9, l=0, lm=0, tree=kp[z][0], lay=kp[z][1], leaves=kp[z][2], cost=kp[z][3])
                                st['trees'] += 1
                                st['leaves'] += kp[z][2]
                            elif ktree[z] is None or ktree[z][2] > 3:
                                q = X_.PDA.qkill(ch, cen, ri, c['PINS'], c['kl'], c['kh']) if rp is None else None
                                if q is None:
                                    R, KL = X_.R, X_.KL
                                    hk, _ = X_.KH.hkill(P, R, KL, ch, [R.cm_adde(R.cm_mk(ly, *p)[0], r) for p, r in zip(cen, ri)], c['PINS'], c['kl'])
                                    if hk is not None:
                                        la, ld, ln, ls, sn = hk
                                        q = dict(kd=3, l=la + (ld << 100) + (ln << 200), lm=ls + (sn << 100))
                                    else:
                                        import mmd_kh2_v1 as KH2
                                        h2, _ = KH2.hkill2(P, R, KL, ch, [R.cm_adde(R.cm_mk(ly, *p)[0], r) for p, r in zip(cen, ri)], c['PINS'], c['kl'])
                                        if h2 is not None:
                                            q = dict(kd=10, l=0, lm=0, lay=6, h=h2)
                                sing = q
                        if sing is None and self.leaf > 1 and ktree[z] is not None:
                            sing = dict(kd=8, l=0, lm=0, tree=ktree[z][0], lay=ktree[z][1], leaves=ktree[z][2])
                            st['trees'] += 1
                            st['leaves'] += ktree[z][2]
                        if sing is None:
                            out[k]['why'] = 'kill'
                            need[k] = (tl[i], tl[i][0] * 0.75)
                            ab_ = self.kill_axes(d6[z], cc)
                            if ab_ is not None:
                                self.nzs[k] = ab_
                            continue
                        Ym = [[to_int(ly, Yr[u, v]) for v in range(5)] for u in range(5)]
                        t = dict(label=k, key=key, sing=sing, cenD=cen, rad=ri, level=lev, Ym=Ym)
                        if sharp:
                            t['sharp'] = True
                        else:
                            st['plain'] += 1
                        self.n += 1
                        big = max(abs(complex(*v)) for v in out[k]['zz'][1][:2]) > BIG
                        if big or self.chk and self.n % self.chk == 1 % self.chk:
                            t1 = time.process_time()
                            st['checked'] += 1
                            st['big'] = st.get('big', 0) + big
                            t2 = t if self.exact(c, sysm, ch, t) else self.widen(c, sysm, ch, t)
                            if t2 is None and hasattr(X_, 'one_sharp'):
                                try:
                                    t2, _ = X_.one_sharp(nid, c, k, out[k]['zz'])
                                except Exception:
                                    t2 = None
                                cc.grid(16)
                                P.G['pins_r'] = {1.0: c['PINS']}
                                if t2 is not None and not self.exact(c, sysm, ch, t2):
                                    t2 = None
                                st['anew'] = st.get('anew', 0) + (t2 is not None)
                            if t2 is not None and t2 is not t:
                                st['widened'] = st.get('widened', 0) + 1
                                t, ri = t2, t2['rad']
                                cc.grid(16)
                                P.G['pins_r'] = {1.0: c['PINS']}
                            if t2 is None:
                                st['bad'] += 1
                                self.log('MIRROR_BAD class %d node %d' % (k, nid))
                                out[k]['why'] = 'exact check'
                                need[k] = (tl[i], tl[i][0] * 0.5)
                                st['t_exact'] += time.process_time() - t1
                                continue
                            st['t_exact'] += time.process_time() - t1
                        st['closed'] += 1
                        hi2 = lambda A: float((np.abs(A) * (DEG7 >= 2)).sum())
                        out[k].update(t=t, why=None, fit_ok=True, r2=[hi2(Kr[q]) + ri[q] / ONE for q in (0, 1)])
                st['t_kill'] += time.process_time() - t0
        for k in labs:
            if k in pre and np.isfinite(pre[k][0][0]):
                self.cal.append((round(float(np.log2(max(1e-30, pre[k][0][0]) / pre[k][1])), 2), 1 if out[k]['t'] is not None else 0, out[k].get('why') or ''))
        st['more'] = STAT_['more']
        self.cc, self.need = cc, need
        return out

    def excl(self, c, ch, t, rad):

        X = self.X
        ly, cen, q = c['ly'], t['cenD'], t['sing']
        f = lambda: [X.R.cm_adde(X.R.cm_mk(ly, *p)[0], r) for p, r in zip(cen, rad)]

        def k67(hi):
            l = X.killc(c, ch, cen, rad, hi)
            return None if l is None else dict(kd=7 if hi else 6, l=l, lm=0)

        def k3():
            h, _ = X.KH.hkill(X.P, X.R, X.KL, ch, f(), c['PINS'], c['kl'])
            return None if h is None else dict(kd=3, l=h[0] + (h[1] << 100) + (h[2] << 200), lm=h[3] + (h[4] << 100))

        def k10():
            import mmd_kh2_v1 as KH2
            h, _ = KH2.hkill2(X.P, X.R, X.KL, ch, f(), c['PINS'], c['kl'])
            return None if h is None else dict(kd=10, l=0, lm=0, lay=6, h=h)
        k012 = lambda: X.PDA.qkill(ch, cen, rad, c['PINS'], c['kl'], c['kh'])
        k9 = lambda: q if TP.Exact(X, c, ch, cen, rad, q['lay'] != 6).tree(q['tree']) else None
        own = {6: lambda: k67(False), 7: lambda: k67(True), 9: k9, 3: k3, 10: k10, 0: k012, 1: k012, 2: k012}.get(q['kd'])
        for g in ([own] if own else []) + [k012, lambda: k67(False), k3, lambda: k67(True), k10]:
            s = g()
            if s is not None:
                return s
        return None

    def widen(self, c, sysm, ch, t):

        X = self.X
        R, KL, ly = X.R, X.KL, c['ly']
        Ym = [[R.cm_mk(ly, *m)[0] for m in row] for row in t['Ym']]
        rho = X.SDA.resid(ly, sysm, t['cenD'], t['Ym'], c['H'])
        if rho is None:
            return None
        for f in ((1.0,) if not t.get('sharp') else ()) + FACW:
            r2 = list(t['rad']) if f == 1.0 else [int(r * f) + 1 for r in t['rad']]
            if not all(KL.lo_ok(ly, R.cm_mk(ly, *t['cenD'][k])[0], r2[k] + 2) for k in X.G.nz_idx(t['key'])):
                return None
            B = X.PG.tube_check_models(ly, sysm, t['cenD'], Ym, c['PINS'], r2)[2]
            if all(rho[i] * ONE + sum(B[i][k] * r2[k] for k in range(5)) < r2[i] * ONE for i in range(5)):
                s = self.excl(c, ch, t, r2)
                if s is not None:
                    return dict(t, rad=r2, sing=s, sharp=True)
        return None

    def exact(self, c, sysm, ch, t):

        X = self.X
        R, SDA, ly = X.R, X.SDA, c['ly']
        Ym = [[R.cm_mk(ly, *m)[0] for m in row] for row in t['Ym']]
        if t.get('sharp'):
            rho = SDA.resid(ly, sysm, t['cenD'], t['Ym'], c['H'])
            if rho is None:
                return False
            _, _, B = X.PG.tube_check_models(ly, sysm, t['cenD'], Ym, c['PINS'], t['rad'])
            ok = all(rho[i] * ONE + sum(B[i][k] * t['rad'][k] for k in range(5)) < t['rad'][i] * ONE for i in range(5))
        else:
            ok = X.PG.tube_check_models(ly, sysm, t['cenD'], Ym, c['PINS'], t['rad'])[0]
        if ok and t['sing']['kd'] in (6, 7):
            ok = X.killc(c, ch, t['cenD'], t['rad'], t['sing']['kd'] == 7) is not None
        if ok and t['sing']['kd'] == 9:
            ok = TP.Exact(X, c, ch, t['cenD'], t['rad'], t['sing']['lay'] != 6).tree(t['sing']['tree'])
        return bool(ok)

    # ------------------------------------------------------------ pairs
    def direct_rel(self, P_, labels):

        import mvpath_v4 as MV
        cx = self.X.cx
        i0 = int(np.argmin(np.abs(cx.S['t'] ** 3 - P_[2])))
        p0 = (cx.m1c, cx.m2c, float(cx.S['t'][i0]) ** 3)
        us0 = complex(cx.root_at(*p0))
        out = {}
        for k in labels:
            f0 = [complex(cx.S['x'][i0, k]), complex(cx.S['y'][i0, k])] + [complex(cx.S['g'][i0, q, k]) for q in range(3)]
            f, _, ok = MV.leg(cx, self.X.E1, (self.X.CX.to_chart, self.X.CX.to_full), f0, p0, us0, tuple(P_), 16, 10)
            if ok:
                out[k] = f
        return out

    def others(self, cell):

        if getattr(self, 'oth_id', None) is not cell:
            cx = self.X.cx
            miss = list(range(120))
            v = None
            try:
                u0_ = cx.root_at(*cell['pc'])
                if abs(u0_ - cell['uc']) < 1e-6 * abs(u0_):
                    v = self.direct_rel(cell['pc'], miss)
            except (RuntimeError, np.linalg.LinAlgError):
                v = None
            if v is None:
                import mvpath_v4 as MV
                v = MV.values(self.X.cx, self.X.E1, self.TC_, getattr(self, 'ARCS', None) or [], cell, miss)
            if v is None:
                return None
            self.oth, self.oth_id = {k: np.array(q) for k, q in cell['full'].items()}, cell
            A_ = np.array([self.oth[k] for k in sorted(cell['full'])]).reshape(-1, 5)
            for k, q in v.items():
                q = np.array(q)
                if len(A_):
                    w_ = 1 + .5 * (np.abs(A_) + np.abs(q)[None, :])
                    if min((np.abs(A_ - q[None, :]) / w_).max(axis=1).min(), (np.abs(A_ - (q * SG)[None, :]) / w_).max(axis=1).min()) < 1e-6:
                        continue
                self.oth[k if k not in cell['full'] else 1000 + k] = q
        return self.oth

    def inside_g(self, cell, L, Fs):

        oth = self.others(cell)
        if oth is None:
            return []
        E_, TE_ = getattr(self, 'END', (set(), 0.0))
        low = cell['T1q'] / Q <= TE_ + 1e-8
        ch, cen, rad = self.grp.hull0(Fs)
        inv = [q >= 2 and ('12', '13', '23')[q - 2] in ch for q in range(5)]
        o = []
        for k, q in oth.items():
            if k in L or (low and k % 1000 in E_):
                continue
            for s in (np.ones(5), SG):
                z = [1 / v if i else v for v, i in zip(q * s, inv)]
                if all(abs(v - m) < 1.08 * r + 0.01 * (abs(m) + 0.05) for v, m, r in zip(z, cen, rad)):
                    o.append(k)
                    break
        return o

    def apart(self, cell, a, b, ij):

        if self.others(cell) is None:
            return False
        E_, TE_ = getattr(self, 'END', (set(), 0.0))
        low = cell['T1q'] / Q <= TE_ + 1e-8
        m, h = 0.5 * (a + b), 0.5 * np.abs(a - b)
        mi, hi = 0.5 * (1 / a + 1 / b), 0.5 * np.abs(1 / a - 1 / b)
        for k, q in self.oth.items():
            if k in ij or (low and k % 1000 in E_):
                continue
            for s in (np.ones(5), SG):
                z = q * s
                if not (np.any(np.abs(z - m) > 1.25 * h + 0.01 * (np.abs(m) + 0.05)) or np.any(np.abs(1 / z - mi) > 1.25 * hi + 0.01 * (np.abs(mi) + 0.05))):
                    return False
        return True

    def pairs(self, nid, c, cell, labs, opl, pst):

        X, need, cc = self.X, self.need, self.cc
        t0 = time.process_time()
        if pst.get('tried', 0) >= PMIN and pst.get('closed', 0) < PRATE * pst['tried']:
            self.pcell = getattr(self, 'pcell', 0) + 1
            if self.pcell % PEACH:
                self.pinfo, self.pf = {}, []
                pst['cells without tries'] = pst.get('cells without tries', 0) + 1
                return []
        fc = {k: min([2.0 ** (t + 2 * m) for (m, t), v in zip(MT, need[k][0]) if v <= need[k][1]] or [4096.0]) for k in opl if k in need}
        A = {k: np.array(cell['full'][k]) for k in labs}
        cand, X_ = [], self.X
        pin = cell.get('pinfo') or {}
        self.pinfo = {}
        cc.grid(16)
        for i in opl:
            if fc.get(i, 1.0) < 0.5 * self.pcost and i not in self.shape:
                continue
            o = sorted((min(rd(A[i], A[k]), rd(A[i], A[k] * SG)), k) for k in labs if k != i)[:4]
            if i in pin and pin[i][0] in A:
                k0, a0, b0 = pin[i]
                if a0 + b0 > 1.6 * QTRY:
                    self.pinfo[i] = pin[i]
                    continue
                o = [v for v in o if v[1] == k0] or [(min(rd(A[i], A[k0]), rd(A[i], A[k0] * SG)), k0)]
            best = None
            for d, k in o:
                if d > 3.0:
                    break
                fk = A[k] if rd(A[i], A[k]) <= rd(A[i], A[k] * SG) else A[k] * SG
                ch, zi, zk = X_.PT.common_chart(list(A[i]), list(fk))
                dif = [abs(u - v) for u, v in zip(zi, zk)]
                sp = int(np.argmax(dif))
                if dif[sp] < 1e-7:
                    continue
                T_ = small_taylor(X_.P, X_.KITP.system(ch, sp), np.array([X_.PT.sym(zi, zk, sp)], dtype=complex))[0]
                if T_ is None:
                    continue
                q = pair_shape(T_)
                if best is None or sum(q) < best[0]:
                    best = (sum(q), k, q, d)
            if best is None:
                continue
            q, k, ab, d = best
            self.pinfo[i] = (k, ab[0], ab[1])
            self.pinfo.setdefault(k, (i, ab[0], ab[1]))
            if q <= QTRY:
                cand.append((q, min(i, k), max(i, k), d))
        out, used, seen = [], set(), set()
        self.pf = []
        for q_, i, k, d in sorted(cand):
            third = 9.0
            if i in used or k in used or (i, k) in seen or banned((i, k), cell) or too_wide((i, k), cell, [A[i], A[k] if rd(A[i], A[k]) <= rd(A[i], A[k] * SG) else A[k] * SG]) or len(seen) >= self.npairs or (fc.get(i, 1.0) + fc.get(k, 1.0) < self.pcost and i not in self.shape and k not in self.shape):
                continue
            seen.add((i, k))
            fi = list(cell['full'][i])
            fk = A[k] if rd(A[i], A[k]) <= rd(A[i], A[k] * SG) else A[k] * SG
            if d > 0.2 and not self.apart(cell, A[i], fk, (i, k)):
                pst['not apart'] = pst.get('not apart', 0) + 1
                for u_ in (i, k):
                    self.pinfo.pop(u_, None)
                continue
            pst['tried'] = pst.get('tried', 0) + 1
            try:
                cc.grid(16)
                X.P.G['pins_r'] = {1.0: c['PINS']}
                r = self.pair_(cc, fi, list(fk))
            except Exception as ex:
                r = dict(ok=False, why='exc ' + type(ex).__name__)
            by_split = not r['ok'] and r.get('why') == 'kill' and r.get('zt') is not None and getattr(X, 'pair_split', None) is not None
            if by_split:
                sv_ = r
                t2_, w_, y_ = time.process_time(), {}, None

                def after2(cen, rad, ch=tuple(r['chart']), s=r['sep'], zt=r['zt']):
                    kd, w = X.PDB.kill(ch, s, cen, rad, c['PINS'], c['kl'], c['kh'])
                    if kd is None:
                        kd, w = X.pair_split(c, ch, s, cen, rad, zt)
                    w_['w'] = w
                    return kd
                try:
                    y_, _ = X.SDA.tube(c['ly'], X.KITP.system(tuple(r['chart']), r['sep']), r['zt'], c['PINS'], c['H'], after2)
                except Exception as ex:
                    w_['w'] = 'exc ' + type(ex).__name__
                self.st['t_split'] = self.st.get('t_split', 0.0) + time.process_time() - t2_
                pst['split tried'] = pst.get('split tried', 0) + 1
                self.log('SPLIT node %d classes %d+%d: %s' % (nid, i, k, 'OK kd %d level %d' % (y_['kill']['kd'], y_['level']) if y_ is not None else str(w_.get('w'))[:150]))
                if y_ is not None:
                    r = dict(sv_, ok=True, done=y_)
                else:
                    ws_ = 'split: ' + str(w_.get('w'))[:16]
                    pst[ws_] = pst.get(ws_, 0) + 1
            if not r['ok']:
                w = str(r.get('why'))[:12]
                self.pcal.append((round(q_, 3), w))
                v_ = r.get('var') if w == 'kill' and r.get('var') else self.pinfo[i][1:] if i in self.pinfo else (0.5, 0.5)
                f_ = 0.62 / max(1e-9, v_[0] + v_[1])
                for u_, z_ in ((i, k), (k, i)):
                    self.pinfo[u_] = (z_, v_[0] * f_, v_[1] * f_)
                pst[w] = pst.get(w, 0) + 1
                self.pf.append((i, k))
                continue
            ch, s = tuple(r['chart']), r['sep']
            KEYS = ('12', '13', '23')
            cv = lambda f: [f[0], f[1]] + [(1 / v if q in ch else v) for q, v in zip(KEYS, f[2:])]
            w0 = X.PT.sym(cv(fi), cv(list(fk)), s)
            pr = dict(i=i, k=k, chart=''.join(ch), sep=s, w0=[[complex(v).real, complex(v).imag] for v in w0])
            t1 = time.process_time()
            why = {}

            def after(cen, rad, ch=ch, s=s):
                kd, w = X.PDB.kill(ch, s, cen, rad, c['PINS'], c['kl'], c['kh'])
                why['w'] = w
                return kd
            try:
                t, w = (r['done'], None) if r.get('done') is not None else X.SDA.tube(c['ly'], X.KITP.system(ch, s), r['zt'], c['PINS'], c['H'], after)
            except Exception as ex:
                t, w = None, 'exc ' + type(ex).__name__
            self.st['t_exact'] += time.process_time() - t1
            if t is None:
                pst['exact ' + str(w)[:10]] = pst.get('exact ' + str(w)[:10], 0) + 1
                self.pf.append((i, k))
                continue
            pst['closed'] = pst.get('closed', 0) + 1
            if t['kill'].get('kd') in (5, 6):
                pst['split' if t['kill']['kd'] == 5 else 'imag'] = pst.get('split' if t['kill']['kd'] == 5 else 'imag', 0) + 1
            self.pcal.append((round(q_, 3), 'ok'))
            q = dict(chart=ch, sep=s, cen=t['cen'], rad=t['rad'], Y=t['Y'], level=t['level'], maxB=t['maxB'], sharp=True, **t['kill'])
            q.update(i=i, k=k)
            if q.get('rho') is not None and too_wide((i, k), cell, [fi, fk], (s, ch, int(q['rho']) / 2.0 ** 60)):
                pst['too wide'] = pst.get('too wide', 0) + 1
                continue
            used |= {i, k}
            out.append((q, dict(pr, tests=[('K1', 'K2', 'K3', 'H', 'K3n', 'split', 'imag')[q['kd']]], d=round(d, 4), third=round(third, 3))))
        self.st['t_pair'] += time.process_time() - t0
        return out

    def groups(self, nid, c, cell, labs, opl, pst, dmax=0.6):

        import grp_v3 as GR
        t0 = time.process_time()
        if getattr(self, 'grp', None) is None:
            self.grp, self.gfail = GR.Grp3(self.X), {}
        if len(opl) > GMOST:
            return []
        vol = 4.0 ** -cell['lev'] * c['dTq']
        cc = self.cc
        A = {k: np.array(cell['full'][k]) for k in labs}
        near = lambda i: sorted((min(rd(A[i], A[k]), rd(A[i], A[k] * SG)), k) for k in labs if k != i)
        used, out = set(), []
        for i in opl:
            if i in used or i not in A:
                continue
            o = [(d, k) for d, k in near(i) if d < dmax and k not in used][:2]
            T, T3_ = [], set()
            if len(o) == 2 or (len(o) == 1 and [k for d, k in near(o[0][1]) if d < dmax and k not in used and k != i]):
                k2 = o[1][1] if len(o) == 2 else [k for d, k in near(o[0][1]) if d < dmax and k not in used and k != i][0]
                T.append((i, o[0][1], k2))
            if o:
                T.append((i, o[0][1]))
            for L in T:
                L = tuple(sorted(L))
                if vol > .26 * self.gfail.get(L, 1e99) or banned(L, cell):
                    continue
                Fs = [A[L[0]]] + [A[k] if rd(A[L[0]], A[k]) <= rd(A[L[0]], A[k] * SG) else A[k] * SG for k in L[1:]]
                if too_wide(L, cell, Fs):
                    continue
                try:
                    ins = self.inside_g(cell, L, Fs)
                except Exception:
                    ins = []
                if ins:
                    self.log('GROUP node %d classes %s: other classes inside: %s' % (nid, '+'.join(map(str, L)), ' '.join(map(str, ins[:6]))))
                    if len(L) == 2 and len(ins) == 1 and ins[0] in A and ins[0] not in used and tuple(sorted(L + (ins[0],))) not in T3_:
                        T3_.add(tuple(sorted(L + (ins[0],))))
                        T.append(L + (ins[0],))
                    continue
                pst['groups tried'] = pst.get('groups tried', 0) + 1
                cc.grid(16)
                self.X.P.G['pins_r'] = {1.0: c['PINS']}
                try:
                    q, w = self.grp.tube(c, Fs, cc.N, cc=cc)
                except Exception as ex:
                    q, w = None, 'exception %s %s' % (type(ex).__name__, str(ex)[:60])
                self.log('GROUP node %d classes %s: %s' % (nid, '+'.join(map(str, L)), w if q is None else 'OK s%d rho %.3f leaves %d level %d' % (q['sep'], q['rho'] / 2.0 ** 60, GR.nleaf(q['tree']), q['level'])))
                if q is not None and too_wide(L, cell, Fs, (q['sep'], q['chart'], 2 * int(q['rho']) / 2.0 ** 60)):
                    q, w = None, 'too wide'
                if q is None:
                    self.gfail[L] = vol
                if q is not None:
                    pst['groups closed'] = pst.get('groups closed', 0) + 1
                    q['labels'] = list(L)
                    used |= set(L)
                    out.append((q, dict(labels=list(L), chart=''.join(q['chart']), sep=q['sep'], k=len(L))))
                    break
        self.st['t_group'] = self.st.get('t_group', 0.0) + time.process_time() - t0
        return out

    def pair_(self, cc, fi, fk):

        rec, tr0 = {}, F.series_track

        def track(*a, **k):
            st_ = tr0(*a, **k)
            if k.get('sysm') is not None:
                rec['C1'], rec['first'] = st_['C1'][0], float(st_['first'][0])
            return st_
        F.series_track = track
        try:
            r = pair27(cc, fi, fk, self.dh)
        finally:
            F.series_track = tr0
        if not r['ok'] and rec.get('first', 1.0) < 1e-8:
            C = rec['C1']
            sz = np.abs(C[:, 0, 0, 0]) + 0.05
            tl = tails(C, sz, False) * TAILUP
            if r.get('why') == 'kill':
                v = [float(np.max(np.abs(C[:, 1, 0, 0]) / sz) + np.max(np.abs(C[:, 0, 1, 0]) / sz)), float(np.max(np.abs(C[:, 0, 0, 1]) / sz))]
                r['var'] = v
                r['need'] = (np.array([max(tl[j], 1e-3 * (2.0 ** -m * v[0] + 2.0 ** -t * v[1]) / (v[0] + v[1] + 1e-12)) for j, (m, t) in enumerate(MT)]), 0.55e-3)
            else:
                r['need'] = (tl, min(1.5e-3, 0.6 * tl[0]))
        return r

    # ------------------------------------------------------------ shape
    def split(self, opl, mlev, mmax):

        cT = cM = 0.0
        for k in opl:
            f = lambda nd, dm, dt: min([2.0 ** (t + 2 * m) for (m, t), v in zip(MT, nd[0]) if v <= nd[1] and m >= dm and t >= dt] or [2.0 ** 14])
            if k in self.nzs:
                a, b = shape_cost(*self.nzs[k])
            elif k in self.shape:
                a, b = shape_cost(*self.shape[k])
            elif k in self.need:
                a, b = f(self.need[k], 0, 1), f(self.need[k], 1, 0)
            else:
                continue
            if k in self.pinfo:
                _, pa, pb = self.pinfo[k]
                a, b = min(a, pair_cost(pa, pb, 0, 1)), min(b, pair_cost(pa, pb, 1, 0))
            if a == b:
                continue
            cT += a
            cM += b
        if cT == cM == 0.0:
            return None
        self.last = (cT, cM)
        return cT <= cM or mlev >= mmax
