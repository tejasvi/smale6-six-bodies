#!/usr/bin/env python3
""
import hashlib
import json
import math
import os
import sys
import time

import mpmath as mp
import numpy as np
import sympy as sp

FZ = '@KIT@/kb/src/s13/py/frozen'   # frozen copies of the inputs (see frozen/SHA16.txt)
sys.path.insert(0, FZ)


def sha16(p):
    return hashlib.sha256(open(p, 'rb').read()).hexdigest()[:16]


PIN = {'hotm_charts_v1.py': 'f882fe1905c03dc4', 'hotm_exact_v1.py': 'bd869e0ad7e55e0a', 'hotm_proto_v1.py': '70925a4107517d37',
       'mp_charts_v1.py': 'fd2d4b59c3ec9fae', 'mse_charts_v1.py': 'e6201bb0defd316d', 'bkroots_v6.py': '2552d1c7d294e29a'}
PROV = {}
for f_, want in PIN.items():
    got = sha16(f'{FZ}/{f_}')
    PROV[f_] = got

import hotm_charts_v1 as HC  # noqa: E402  (first: mp_charts_v1 imports it by name)
import hotm_exact_v1 as HX  # noqa: E402
import hotm_proto_v1 as HP  # noqa: E402
import mp_charts_v1 as MP  # noqa: E402
import mse_charts_v1 as MS  # noqa: E402
import bkroots_v6 as BK  # noqa: E402

CW = 0.04
SWD = 32  # s cell width 1/32
SH = 60
ONE60 = 1 << SH
SHIFT = HX.S - SH  # 4
JMIN, JMAX = -5, 3
JTILE = -2   # smallest level used for certs (<= 4^3 sub-boxes per root per cell); smaller -> root DEFERRED (near-collision)
U1TSV = '@KIT@/kb/src/s39/out/switch/switch_u03_v2.tsv'


# ------------------------------------------------------------------------------------------------ roots
def beta_of_s(s):
    t = s ** 3
    return (1 + 1j * t) / (1 - 1j * t)


def roots_at(cls, r2, r3, s, branches=None):
    """normalized genuine lifts (one per -d class) at (rho2, rho3, s): list of dicts with plain coords and mu."""
    beta = beta_of_s(s)
    cw = BK.class_weights(cls, beta)
    a2s = sorted(BK.quartic_roots(r2, r3, cw), key=lambda z: (round(z.real, 9), z.imag))
    out, fails = [], []
    for br, a2 in enumerate(a2s):
        if branches is not None and br not in branches:
            continue
        try:
            res = BK.block_k_roots(r2, r3, a2, cw, both=True)
        except Exception as ex:  # noqa: BLE001
            fails.append((br, str(ex)[:120]))
            continue
        a2p = complex(res['a2'])
        lifts = [L for L in res['lifts'] if 'mu' in L]
        used = [False] * len(lifts)
        for i, L in enumerate(lifts):
            if used[i]:
                continue
            used[i] = True
            e, d35 = complex(L['e']), complex(L['d35'])
            d = [complex(L[k]) for k in ('d12', 'd13', 'd23')]
            # partner: same e, d35 and d -> -d
            for j in range(i + 1, len(lifts)):
                if used[j]:
                    continue
                M = lifts[j]
                if abs(complex(M['e']) - e) <= 1e-8 * (1 + abs(e)) and abs(complex(M['d35']) - d35) <= 1e-8 * (1 + abs(d35)):
                    dm = [complex(M[k]) for k in ('d12', 'd13', 'd23')]
                    if all(abs(x + y) <= 1e-7 * (1 + abs(x)) for x, y in zip(d, dm)):
                        used[j] = True
                        break
            r12 = d[0] / e
            if r12.real < 0 or (r12.real == 0 and r12.imag < 0):
                d = [-x for x in d]
            mu = complex(L['mu'])
            if (d[0] / e) != (complex(L['d12']) / e):
                mu = -mu
            out.append(dict(br=br, a2=a2p, e=e, d35=d35, d12=d[0], d13=d[1], d23=d[2], mu=mu))
    return out, fails


def plain(rt):
    return [rt['a2'], rt['e'], rt['d35'], rt['d12'], rt['d13'], rt['d23']]


def neg_plain(x):
    return [x[0], x[1], x[2], -x[3], -x[4], -x[5]]


# ------------------------------------------------------------------------------------------------ charts
class ChartSet:
    def __init__(self, cls):
        self.cls = cls
        self.cache = {}

    def get(self, cid):
        if cid not in self.cache:
            if cid == 'factored':
                ch = MP.FChart(self.cls)
                kill = [ch.Nc, ch.Dc]
            elif cid == 'huge':

                # computed on the mix1 system; certs stayed valid since the twin programs huge_<cls>_rows are class-specific)
                import hcharts_cls_v1 as HCC
                ch = HCC.HChartC(self.cls)
                kill = None
            elif cid.startswith('pole'):
                _, te, sg = cid.split('_')
                te, sg = int(te), int(sg)
                ch = MS.Chart('pole', self.cls, te, sg)
                A2, EPS, PHI, LAM, R13, R23 = ch.unk
                r2s, r3s, ss = ch.pars
                P, c = MS.class_pc(self.cls, A2)
                Aq = A2 ** 2 - 1
                Cq = P ** 2 - r3s ** 2 * c ** 2
                Eq = P ** 2 - r3s ** 2 * A2 ** 2 * c ** 2
                NpS = r3s ** 2 * Aq * c ** 2 * R13 ** 3 * R23 ** 3 - Cq * R23 ** 3 + Eq * R13 ** 3
                DpS = te * A2 ** 3 * (1 + EPS) ** 3 * c ** 3 * r3s ** 3 + sg * P ** 3 * (1 + PHI) ** 3
                kill = [c ** 2 * r3s ** 2 * NpS ** 2, LAM ** 3 * R13 ** 6 * R23 ** 6 * DpS ** 2]
            else:
                raise ValueError(cid)
            eng = HP.Engine(ch.F, ch.pars, ch.unk)
            rows = HX.SLP(ch.F, ch.pars + ch.unk)
            kslp = HX.SLP(kill, ch.pars + ch.unk) if kill is not None else None
            syms = list(ch.pars) + list(ch.unk)
            ch.fFn = sp.lambdify(syms, ch.F, 'numpy')
            ch.fJn = sp.lambdify(syms, [[sp.diff(f, u) for u in ch.unk] for f in ch.F], 'numpy')
            ch.fPn = sp.lambdify(syms, [[sp.diff(f, q) for q in ch.pars] for f in ch.F], 'numpy')
            self.cache[cid] = (ch, eng, rows, kslp)
        return self.cache[cid]


def to_chart(cid, ch, x, par):
    if cid.startswith('pole'):
        return ch.from_plain(x, par)
    return ch.from_plain(x)


def refine(ch, X, par):
    return HC.Chart.refine(ch, X, par)


def track(ch, X, pfrom, pto, n=6):
    return HC.Chart.track(ch, X, pfrom, pto, n)


def _cmat(v, shape):
    return np.array(v, dtype=complex).reshape(shape)


def refine_np(ch, x, par, it=12):
    x = np.array(x, dtype=complex)
    for _ in range(it):
        F = _cmat(ch.fFn(*par, *x), (6,))
        J = _cmat(ch.fJn(*par, *x), (6, 6))
        d = np.linalg.solve(J, F)
        x = x - d
        if np.max(np.abs(d)) < 1e-15 * max(1.0, float(np.max(np.abs(x)))):
            break
    return x


def track_np(ch, x, pfrom, pto, nsteps=6):
    """float predictor-corrector continuation of a chart root from parameters pfrom to pto (complex128)."""
    x = np.array(x, dtype=complex)
    a = np.array(pfrom, dtype=float)
    b = np.array(pto, dtype=float)
    for st in range(1, nsteps + 1):
        pa = a + (b - a) * (st - 1) / nsteps
        qa = a + (b - a) * st / nsteps
        J = _cmat(ch.fJn(*pa, *x), (6, 6))
        Pm = _cmat(ch.fPn(*pa, *x), (6, 3))
        x = x + np.linalg.solve(J, -(Pm @ (qa - pa)))
        x = refine_np(ch, x, qa, 8)
    return x


def chart_candidates(rt, par, cls):
    e, a2 = rt['e'], rt['a2']
    base = 'factored' if abs(e) <= 2 else 'huge'
    cands = [base]
    q = e / a2
    if abs(q - 1) <= 0.02 or abs(q + 1) <= 0.02:
        te, sg = MS.Chart.signs_for([mp.mpc(z) for z in plain(rt)], par, cls)
        cands.append(f'pole_{te}_{sg}')
    return cands


# ------------------------------------------------------------------------------------------------ boxes
def axis_iv(kind, idx_lo, j, sub=None):
    """interval of level j containing base-cell index idx_lo (sub = sub-box index for j < 0)."""
    w = CW if kind == 'l' else 1.0 / SWD
    if j >= 0:
        b = idx_lo // (1 << j)
        return (b * (1 << j) * w, (b + 1) * (1 << j) * w), (b * (1 << j), (b + 1) * (1 << j))
    n = 1 << (-j)
    lo = idx_lo * w + sub * w / n
    return (lo, lo + w / n), (idx_lo, idx_lo + 1)


def int_box(iv2, iv3, ivs):
    """exact Int box at 2^60: rho intervals [exp(lo), exp(hi)] rounded outward (mp 60 digits), s exact dyadic."""
    with mp.workdps(60):
        E = [int(mp.floor(mp.exp(mp.mpf(iv2[0])) * ONE60)), int(mp.ceil(mp.exp(mp.mpf(iv2[1])) * ONE60)),
             int(mp.floor(mp.exp(mp.mpf(iv3[0])) * ONE60)), int(mp.ceil(mp.exp(mp.mpf(iv3[1])) * ONE60))]
        S_ = [int(mp.floor(mp.mpf(ivs[0]) * ONE60)), int(mp.ceil(mp.mpf(ivs[1]) * ONE60))]
    pc, h = [], []
    for lo, hi in ((E[0], E[1]), (E[2], E[3]), (S_[0], S_[1])):
        c = (lo + hi) // 2
        pc.append(c)
        h.append(max(hi - c, c - lo))
    return pc, h


def fbox(pc, h):
    return [v / ONE60 for v in pc], [v / ONE60 for v in h]


class Box:
    def __init__(self, cell, L, subs):
        i2, i3, js = cell
        self.L = tuple(L)
        self.subs = tuple(subs)
        (self.iv2, self.c2), (self.iv3, self.c3), (self.ivs, self.cs) = (axis_iv('l', i2, L[0], subs[0]), axis_iv('l', i3, L[1], subs[1]),
                                                                          axis_iv('s', js, L[2], subs[2]))
        self.pc, self.h = int_box(self.iv2, self.iv3, self.ivs)

    def contains_cell(self, cell):
        i2, i3, js = cell
        return all(j >= 0 for j in self.L) and self.c2[0] <= i2 < self.c2[1] and self.c3[0] <= i3 < self.c3[1] and self.cs[0] <= js < self.cs[1]

    def centre_par(self):
        return [mp.mpf(v) / ONE60 for v in self.pc]


# ------------------------------------------------------------------------------------------------ float check
FTHR = float(os.environ.get('HOTM_FTHR', '0.65'))   # float acceptance ratio (exact realified rectangles lose ~1.3-1.5x vs float discs)
FTHR_POLE = float(os.environ.get('HOTM_FTHR_POLE', '0.4'))   # pole charts lose far more in the twin (seen in the first certificates)


def fcheck(cs, cid, X0, par0, box, cfg):
    ch, eng, _, _ = cs.get(cid)
    cd, yd, gR, gM = cfg
    pcf, hf = fbox(box.pc, box.h)
    try:
        xb = track_np(ch, X0, [float(v) for v in par0], pcf, 6)
        _, X = eng.centre_series(list(xb), pcf, hf, cd)
        _, Y = eng.y_series(X, pcf, hf, yd)
        ok, ratio = eng.check(X, Y, pcf, hf, gR, gM)[:2]
        thr = FTHR_POLE if cid.startswith('pole') else FTHR
        return bool(ok) and float(ratio) < thr, float(ratio), xb
    except Exception:  # noqa: BLE001
        return False, float('inf'), None


def search(cs, cid, X0, par0, cell, cfg, start=1):
    """largest passing level vector for the box containing the cell centre (isotropic down from start, then per-direction growth).
    Returns (L, ratio) or (None, None)."""
    def chk(L):
        subs = tuple(0 for _ in L)
        if min(L) < 0:
            # probe the sub-box containing the cell centre: index n/2 (upper middle) in each split direction
            subs = tuple((1 << (-j)) // 2 if j < 0 else 0 for j in L)
        b = Box(cell, L, subs)
        return fcheck(cs, cid, X0, par0, b, cfg)
    best = None
    for j in range(start, JTILE - 1, -1):
        ok, ratio, _ = chk((j, j, j))
        if ok:
            best = ((j, j, j), ratio)
            break
    if best is None:
        return None, None
    L = list(best[0])
    for d in range(3):
        while L[d] < JMAX:
            L2 = list(L)
            L2[d] += 1
            ok, ratio, _ = chk(tuple(L2))
            if not ok:
                break
            L, best = L2, (tuple(L2), ratio)
    return tuple(L), best[1]


# ------------------------------------------------------------------------------------------------ exact mirror
def tm_bounds(T):
    """(lo, hi) of a real TM over q in [-1,1]^k, scale 2^64 Ints."""
    c, e = T
    rest = sum(abs(x) for x in c[1:]) + e
    return c[0] - rest, c[0] + rest


def pos(T):
    return tm_bounds(T)[0] > 0


def neg(T):
    return tm_bounds(T)[1] < 0


def safe_check(rows, cert):
    """HX.check, with arithmetic blow-ups (huge residuals overflowing float ratios, guard failures) mapped to failure."""
    try:
        return HX.check(rows, cert, 3, 6)
    except (OverflowError, ZeroDivisionError, HX.GuardFail):
        return False, float('inf'), None, None


def exact_cert(cs, cid, xb, box, cfg):
    """option-B seed at 2^60, mirror at 2^64, radius tuning, final check with 2^60 radii. Returns dict or None."""
    ch, eng, rows, kslp = cs.get(cid)
    cd, yd, gR, gM = cfg
    pcf = [v / ONE60 for v in box.pc]
    x0 = [(int(round(z.real * ONE60)), int(round(z.imag * ONE60))) for z in xb]
    J0 = _cmat(ch.fJn(*pcf, *[complex(xr, xi) / ONE60 for xr, xi in x0]), (6, 6))
    Yf = np.linalg.inv(J0)

    def rnd(v):
        if v == 0:
            return 0
        ex = math.frexp(abs(v))[1]
        qq = 2.0 ** (ex - 20)
        return int(round(round(v / qq) * qq * ONE60))
    Y0 = [[(rnd(Yf[i, j].real), rnd(Yf[i, j].imag)) for j in range(6)] for i in range(6)]
    up = lambda v: v << SHIFT  # noqa: E731
    seed = dict(pc=[up(v) for v in box.pc], h=[up(v) for v in box.h], x0=[(up(a), up(b)) for a, b in x0],
                Y0=[[(up(a), up(b)) for a, b in row] for row in Y0])
    try:
        Xc, Yc = HX.seed_newton_inc(rows, seed, 3, 6, cd, yd)
    except (HX.GuardFail, OverflowError, ZeroDivisionError):
        return None
    cert = dict(pc=seed['pc'], h=seed['h'], gR=gR, gM=gM, cdeg=cd, ydeg=yd, X=Xc, Y=Yc, rR=[1] * 6, rI=[1] * 6)
    ok, worst, A, Bm = safe_check(rows, cert)
    hist = []
    if A is None:
        return None
    rR = [max(1, 3 * A[i]) for i in range(6)]
    rI = [max(1, 3 * A[6 + i]) for i in range(6)]
    ok = False
    for _ in range(8):
        # round radii up to 2^60 representable values (what the record states)
        rR = [((v + (1 << SHIFT) - 1) >> SHIFT) << SHIFT for v in rR]
        rI = [((v + (1 << SHIFT) - 1) >> SHIFT) << SHIFT for v in rI]
        cert['rR'], cert['rI'] = rR, rI
        ok, worst, A, Bm = safe_check(rows, cert)
        hist.append(round(worst, 4))
        if ok or A is None:
            break
        if len(hist) >= 2 and worst > 4:
            break
        rad = rR + rI
        img = [A[i] + sum(Bm[i][j] * rad[j] for j in range(12)) // HX.ONE + 1 for i in range(12)]
        rR = [max(1, (5 * v) // 4) for v in img[:6]]
        rI = [max(1, (5 * v) // 4) for v in img[6:]]
    if not ok:
        return dict(ok=False, hist=hist)
    # root-box TMs at order gM (for hulls, kills, bridge tests)
    BM, BC = HX.Basis(3, gM), HX.Basis(3, cd)
    envM = HX.par_env(BM, cert['pc'], cert['h'])
    unkT = []
    for j, (xr, xi) in enumerate(Xc):
        tr = HX.poly_to_basis(BC, BM, xr)
        ti = HX.poly_to_basis(BC, BM, xi)
        unkT.append(((tr[0], tr[1] + rR[j]), (ti[0], ti[1] + rI[j])))
    envM = envM + unkT
    hulls = []
    for zr, zi in unkT:
        rl, rh = tm_bounds(zr)
        il, ih = tm_bounds(zi)
        hulls.append([rl >> SHIFT, -((-rh) >> SHIFT), il >> SHIFT, -((-ih) >> SHIFT)])
    kill = dict(kA='none', kB='none', how='none')
    if kslp is not None:
        try:
            V, _ = HX.slp_values(kslp, BM, envM)
            N, D = V[kslp.out[0]], V[kslp.out[1]]
            K = HX.c_mul(BM, N, HX.c_conj(D))
            if cid.startswith('pole'):
                if pos(K[1]) or neg(K[1]):
                    kill = dict(kA='t1', kB='t1', how='pole_im')
                elif neg(K[0]):
                    kill = dict(kA='mu', kB='mu', how='pole_re_neg')
            else:
                if pos(K[1]) or neg(K[1]):
                    kill = dict(kA='t1', kB='t1', how='im')
                elif neg(K[0]):
                    kill = dict(kA='mu', kB='none', how='re_neg')
                elif pos(K[0]):
                    kill = dict(kA='none', kB='mu', how='re_pos')
        except HX.GuardFail:
            kill = dict(kA='none', kB='none', how='guard')
    bridge = {}
    if cid == 'factored':
        bridge['e_ne0'] = any(f(t) for t in unkT[1] for f in (pos, neg))
        bridge['d35_ne0'] = any(f(t) for t in unkT[2] for f in (pos, neg))
    elif cid.startswith('pole'):
        one = HX.c_const(BM, HX.ONE, 0)
        for nm_, j in (('eps', 1), ('phi', 2)):
            w = HX.c_add(one, unkT[j])
            bridge[f'1p{nm_}_ne0'] = any(f(t) for t in w for f in (pos, neg))
        bridge['lam_ne0'] = any(f(t) for t in unkT[3] for f in (pos, neg))
    else:
        bridge['huge'] = 'pending (s24 bridge)'
    sh = lambda v: v >> SHIFT  # noqa: E731
    return dict(ok=True, hist=hist, ratio=hist[-1] if hist else None,
                x0=[[a, b] for a, b in x0], Y0=[[[a, b] for a, b in row] for row in Y0],
                X=[[[sh(v) for v in xr], [sh(v) for v in xi]] for xr, xi in Xc],
                rR=[v >> SHIFT for v in rR], rI=[v >> SHIFT for v in rI], hulls=hulls, kill=kill, bridge=bridge, Xc64=Xc, rR64=rR, rI64=rI)


def eval_centre(Xc64, B, q):
    """float value of the centre series at normalized q (list of 3)."""
    vals = []
    for xr, xi in Xc64:
        re_, im_ = 0.0, 0.0
        for i, m in enumerate(B.monos):
            mon = q[0] ** m[0] * q[1] ** m[1] * q[2] ** m[2]
            re_ += xr[i] * mon
            im_ += xi[i] * mon
        vals.append(complex(re_ / HX.ONE, im_ / HX.ONE))
    return vals


# ------------------------------------------------------------------------------------------------ u -> 1 switch boxes
def load_switch(cls):
    out = []
    if not os.path.exists(U1TSV):
        return out
    for ln in open(U1TSV):
        p = ln.rstrip('\n').split('\t')
        if p[0] in ('cls', '') or p[0] != cls:
            continue
        try:
            l2lo, l2hi, l3lo, l3hi, slo, shi = (float(v) for v in p[5:11])
        except ValueError:
            continue
        out.append((l2lo, l2hi, l3lo, l3hi, slo, shi))
    return out


def u1_flag(sw, box, e_hull):
    meets = any(not (box.iv2[1] < a or box.iv2[0] > b or box.iv3[1] < c or box.iv3[0] > d or box.ivs[1] < e_ or box.ivs[0] > f)
                for a, b, c, d, e_, f in sw)
    if not meets or e_hull is None:
        return False
    # |e^3 - 1| <= 0.3 possible somewhere: conservative test on the e rectangle (corners + centre sampling is not a proof; flag only)
    rl, rh, il, ih = (v / ONE60 for v in e_hull)
    for x in np.linspace(rl, rh, 5):
        for y in np.linspace(il, ih, 5):
            if abs(complex(x, y) ** 3 - 1) <= 0.35:
                return True
    return False


# ------------------------------------------------------------------------------------------------ main
NPB = 120   # roots per a2 branch off the special loci (MixCountCase generic)


def box_cells(box):
    """base cells inside a cell-covering box (all levels >= 0)."""
    return [(a, b, c) for a in range(box.c2[0], box.c2[1]) for b in range(box.c3[0], box.c3[1]) for c in range(box.cs[0], box.cs[1])]


def main():
    cls, domain, cellf, pre = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
    cfg = tuple(int(v) for v in (sys.argv[5] if len(sys.argv) > 5 else '8/4/12/7').split('/'))
    maxr = int(sys.argv[6]) if len(sys.argv) > 6 else 10 ** 9
    branches = [int(v) for v in sys.argv[7].split(',')] if len(sys.argv) > 7 and sys.argv[7] != 'all' else None
    tag = sys.argv[8] if len(sys.argv) > 8 else 'x'
    cells = [tuple(int(v) for v in ln.split()) for ln in open(cellf) if ln.strip()]
    cs = ChartSet(cls)
    sw = load_switch(cls)
    BC = HX.Basis(3, cfg[0])
    certs = []
    index = {}
    fo = open(pre + '.certs.jsonl', 'w')
    fc = open(pre + '.cells.jsonl', 'w')
    t0 = time.time()
    st = dict(cells=0, skipped=0, roots=0, covered=0, new=0, newfail=0, exactfail=0, bkfail=0, chart={}, kill={}, u1=0, resid_bad=0,
              t_roots=0.0, t_dedup=0.0, t_search=0.0, t_exact=0.0, levels={})
    for cell in cells:
        tc = time.time()
        i2, i3, js = cell
        l2c, l3c, sc = (i2 + 0.5) * CW, (i3 + 0.5) * CW, (js + 0.5) / SWD
        r2, r3 = math.exp(l2c), math.exp(l3c)
        par0 = [mp.exp(mp.mpf(l2c)), mp.exp(mp.mpf(l3c)), mp.mpf(sc)]
        st['cells'] += 1
        cand = index.get(cell, [])
        a2q = sorted(BK.quartic_roots(r2, r3, BK.class_weights(cls, beta_of_s(sc))), key=lambda z: (round(z.real, 9), z.imag))
        cinfo = []
        for ci in cand:
            C = certs[ci]
            q = [float((par0[t] * ONE60 - C['box'].pc[t]) / C['box'].h[t]) for t in range(3)]
            Xq = eval_centre(C['Xc64'], BC, q)
            br = min(range(len(a2q)), key=lambda b: abs(a2q[b] - Xq[0]))
            cinfo.append((ci, q, Xq, br))
        counts = [0] * len(a2q)
        for _, _, _, br in cinfo:
            counts[br] += 1
        need = [b for b in range(len(a2q)) if branches is None or b in branches]
        if cand and all(counts[b] >= NPB for b in need):
            st['skipped'] += 1
            fc.write(json.dumps(dict(cell=list(cell), how='count', counts=counts, certs=[certs[ci]['id'] for ci in cand],
                                     secs=round(time.time() - tc, 2))) + '\n')
            continue
        tr = time.time()
        roots, fails = roots_at(cls, r2, r3, sc, branches)
        st['t_roots'] += time.time() - tr
        st['bkfail'] += len(fails)
        cov = []
        for ri, rt in enumerate(roots[:maxr]):
            st['roots'] += 1
            xp = [mp.mpc(z) for z in plain(rt)]
            chF = cs.get('factored')[0]
            try:
                resid = max(abs(complex(v)) for v in chF.fF(*par0, *chF.from_plain(xp)))
            except Exception:  # noqa: BLE001
                resid = float('inf')
            if not resid < 1e-6:
                st['resid_bad'] += 1
            td = time.time()
            hit = None
            for ci, q, Xq, br in cinfo:
                if br != rt['br'] or max(abs(v) for v in q) > 1.0:
                    continue
                C = certs[ci]
                ch = cs.get(C['cid'])[0]
                for img in (xp, neg_plain(xp)):
                    try:
                        Xr = [complex(z) for z in to_chart(C['cid'], ch, img, par0)]
                    except Exception:  # noqa: BLE001
                        continue
                    if all(abs((Xr[j] - Xq[j]).real) <= 0.9 * C['rR64'][j] / HX.ONE and abs((Xr[j] - Xq[j]).imag) <= 0.9 * C['rI64'][j] / HX.ONE
                           for j in range(6)):
                        hit = ci
                        break
                if hit is not None:
                    break
            st['t_dedup'] += time.time() - td
            if hit is not None:
                st['covered'] += 1
                cov.append(dict(root=ri, br=rt['br'], certs=[certs[hit]['id']], how='dedup'))
                continue
            ts = time.time()
            best = None
            for cid in chart_candidates(rt, par0, cls):
                ch = cs.get(cid)[0]
                try:
                    X0 = np.array([complex(z) for z in refine(ch, to_chart(cid, ch, xp, par0), par0)], dtype=complex)
                except Exception:  # noqa: BLE001
                    continue
                L, ratio = search(cs, cid, X0, par0, cell, cfg)
                if L is None:
                    continue
                vol = sum(L)
                if best is None or vol > best[0] or (vol == best[0] and cid == 'factored'):
                    best = (vol, cid, L, X0)
            st['t_search'] += time.time() - ts
            if best is None:
                st['deferred'] = st.get('deferred', 0) + 1
                cov.append(dict(root=ri, br=rt['br'], certs=[], how='deferred', chart=None, levels=None, e=[rt['e'].real, rt['e'].imag],
                                a2=[rt['a2'].real, rt['a2'].imag], mu=[rt['mu'].real, rt['mu'].imag]))
                continue
            _, cid, L, X0 = best
            if min(L) < JTILE:
                st['deferred'] = st.get('deferred', 0) + 1
                cov.append(dict(root=ri, br=rt['br'], certs=[], how='deferred', chart=cid, levels=list(L), e=[rt['e'].real, rt['e'].imag],
                                a2=[rt['a2'].real, rt['a2'].imag]))
                continue
            te_ = time.time()
            subsets = [tuple(sub) for sub in np.ndindex(*[(1 << (-j)) if j < 0 else 1 for j in L])]
            ids = []
            todo = [(L, s_) for s_ in subsets]
            while todo:
                Lc, sub = todo.pop()
                box = Box(cell, Lc, sub)
                ok, ratio, xb = fcheck(cs, cid, X0, par0, box, cfg)
                res = exact_cert(cs, cid, xb, box, cfg) if ok else None
                if res is None or not res['ok']:
                    if min(Lc) <= JTILE:
                        st['exactfail'] += 1
                        ids.append(None)
                        continue
                    L2 = tuple(j - 1 for j in Lc)
                    base = [(s_ * 2 if j < 0 else 0) for s_, j in zip(sub, Lc)]
                    for extra in np.ndindex(*[2 if j - 1 < 0 else 1 for j in Lc]):
                        sub2 = []
                        for d in range(3):
                            if L2[d] >= 0:
                                sub2.append(0)
                            elif Lc[d] >= 0:
                                sub2.append(extra[d])
                            else:
                                sub2.append(base[d] + extra[d])
                        todo.append((L2, tuple(sub2)))
                    continue
                cert_id = f'{cls}_{domain}_{tag}_{len(certs):07d}'
                chart_id = 'factored_' + cls if cid == 'factored' else (cid if cid == 'huge' else f'pole_{cls}_' + cid[5:])
                cov_cells = box_cells(box) if min(Lc) >= 0 else [cell]
                rec = dict(id=cert_id, cls=cls, chart=chart_id, domain=domain, cell0=list(cell), levels=list(Lc), sub=list(sub),
                           box=dict(pc=box.pc, h=box.h, log2=list(box.iv2), log3=list(box.iv3), s=list(box.ivs), scale_bits=SH,
                                    params=['rho2', 'rho3', 's'], t='s^3 in rows', cells2=list(box.c2), cells3=list(box.c3), cellss=list(box.cs)),
                           seed=dict(x0=res['x0'], Y0=res['Y0']), orders=dict(cdeg=cfg[0], ydeg=cfg[1], gR=cfg[2], gM=cfg[3]),
                           radii=dict(rR=res['rR'], rI=res['rI']), centre=res['X'], hulls=res['hulls'], kA=res['kill']['kA'],
                           kB=res['kill']['kB'], kill_how=res['kill']['how'], bridge=res['bridge'], mirror_ratio=res['ratio'],
                           mirror_hist=res['hist'], root0=dict(br=rt['br'], e=[rt['e'].real, rt['e'].imag], mu=[rt['mu'].real, rt['mu'].imag]))
                e_h = res['hulls'][1] if cid == 'factored' else None
                rec['u1'] = bool(u1_flag(sw, box, e_h)) if e_h is not None else False
                if rec['u1']:
                    rec['kA'], rec['kB'], rec['kill_how'] = 'none', 'none', 'u1_switch'
                    st['u1'] += 1
                fo.write(json.dumps(rec) + '\n')
                fo.flush()
                certs.append(dict(id=cert_id, cid=cid, box=box, Xc64=res['Xc64'], rR64=res['rR64'], rI64=res['rI64']))
                if min(Lc) >= 0:
                    for cc in cov_cells:
                        if cc != cell:
                            index.setdefault(cc, []).append(len(certs) - 1)
                ids.append(cert_id)
                st['new'] += 1
                st['chart'][cid.split('_')[0]] = st['chart'].get(cid.split('_')[0], 0) + 1
                kk = f"{rec['kA']}/{rec['kB']}"
                st['kill'][kk] = st['kill'].get(kk, 0) + 1
                lk = ','.join(str(v) for v in Lc)
                st['levels'][lk] = st['levels'].get(lk, 0) + 1
            st['t_exact'] += time.time() - te_
            cov.append(dict(root=ri, br=rt['br'], certs=ids, how='new', chart=cid, levels=list(L)))
        fc.write(json.dumps(dict(cell=list(cell), how='roots', nroots=len(roots), bkfail=fails, cover=cov, secs=round(time.time() - tc, 1))) + '\n')
        fc.flush()
        short = {k: (round(v, 1) if isinstance(v, float) else v) for k, v in st.items() if k not in ('levels',)}
        print(f'CELL {cell} roots {len(roots)} {round(time.time() - tc, 1)}s {json.dumps(short)}', flush=True)
    fo.close()
    fc.close()
    json.dump(dict(prov=PROV, cfg=cfg, stats=st, secs=round(time.time() - t0, 1)), open(pre + '.summary.json', 'w'))
    print('DONE', json.dumps({k: (round(v, 1) if isinstance(v, float) else v) for k, v in st.items()}), round(time.time() - t0, 1), flush=True)


if __name__ == '__main__':
    main()
