#!/usr/bin/env python3
"""parts shared by the writers: reading the kill trees, tags of the records, tables of the piece"""
import os
import sys
import json
import math
import time
import re
from fractions import Fraction as Fr
import numpy as np
sys.dont_write_bytecode = True
sys.setrecursionlimit(1000000)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import npa_kt4_core_v1 as C4
import kt4_ct4p_v1 as CT  # noqa: E402
import npa_emit_piece_v3 as E3  # noqa: E402
import fixed_linear as FL

SC = 2 ** 80
TM = CT.T2
TMX = CT.T2
GA = E3.GA
UTB = E3.UTB
KEYS = ["PNa", "PNb", "PNeP", "PNeM", "PNf"]
MENU8 = ["T2p", "T2m", "T3rep", "T3rem", "T3ab", "S", "TKp", "TKm"]
KORDER = ["S", "T2p", "T2m", "T3rep", "T3rem", "T3ab", "TKp", "TKm"]
SG = [False, False, False, False, True, True, True]
ET3 = ('mul', ('var', 2), ('mul', ('var', 2), ('var', 2)))
ESIT = ('cst', 0, SC)
D2 = 2 ** 20


def to_tuple(e):
    if e[0] in ('cst', 'var'):
        return tuple(e)
    return (e[0],) + tuple(to_tuple(x) for x in e[1:])


KMARG = 0.02   # v2: relative kill margin wanted before taking the cheapest passing kill
CANON = False  # v3: modes recsC / emitC
RECT2 = False
FULLU = False  # v5: mode emitCRF (canonical + rectOK2 + FULL-AFFINE U, NPAL1.FUV.pieceNR5kT43T6CRF)
TW = None


def twin():
    """see the module text"""
    global TW
    if TW is None:
        sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
        import kt43c_twin_v2 as tw_  # noqa: E402
        TW = tw_
    return TW


def canon_radius(D4, Q, rows):
    """v3: the record radius for the CANONICAL merge-once check on the k = 3 record D3 (= D4 minus parameter 3, rows shifted by Q):
    npa_kt4_core_v1.build's fixed-point search with the canonical residual magnitudes yfm_c (TW: rows plain, YF4 sum merged once);
    returns (ok, r, ell_cend, worst ratio) with ell_cend = TW.rowq(D3, Mm, True, rows_canon=False) / SC rounded up."""
    T = twin()
    n = D4['n']
    m2 = 2 * n
    Qt = [T.tup(q) for q in Q]
    F_ = [T.sh3q(T.tup(row), Qt) for row in rows]
    D3 = {'k': 3, 'n': n, 'F': F_, 'pc': list(D4['pc'][:3]), 'h': list(D4['h'][:3]), 'cR': list(D4['cR']), 'cI': list(D4['cI']),
          'V': [list(row[:3]) for row in D4['V']], 'rR': [1] * n, 'rI': [1] * n, 'Y': D4['Y'], 'Y1': D4['Y1'][:3]}
    slopes = [[T.GA.slope3(F_[i], 3 + j, 3 + n) for j in range(n)] for i in range(n)]
    h = list(D3['h'])
    memo = {}
    Rw = [T.c4eval(f, lambda t: T.envC4(D3, t), h, memo, False) for f in D3['F']]
    frv = [Rw[a][0] if a < n else Rw[a - n][1] for a in range(m2)]
    yfm = []
    for a in range(m2):
        acc = T.t4const(0)
        for c in range(m2):
            y = T.t4ofTM2(D3['Y'][a][c], [D3['Y1'][t][a][c] for t in range(3)], T.zQ(), 0)
            acc = T.t4add(acc, T.t4mul(y, frv[c], h))
        yfm.append(T.t4mag(T.t4canon(acc), h))

    def rowq_at(r):
        D3['rR'], D3['rI'] = r[:n], r[n:]
        _, Mm = T.T2.parts(D3, slopes)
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
                rn = FL.solve(np.eye(m2) - Mf, mg * np.array([yfm[a] / SC for a in range(m2)]) + 1e-30)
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
    def exact(rr):
        """the twin's ell_cend at radius rr (what the Lean leaf checks) and whether every row is below its radius"""
        D3['rR'], D3['rI'] = rr[:n], rr[n:]
        _, Mm_ = T.T2.parts(D3, slopes)
        ell_ = [T.cdiv(x, SC) for x in T.rowq(D3, Mm_, True, rows_canon=False)]
        return ell_, all(ell_[a] < rr[a] for a in range(m2))
    # v3 (12-18): candidate radii = the fixed-point search result and the PLAIN core radius (canonical <= plain row by row, so a
    # plain pass is a canonical pass there); each is then shrunk (r <- ceil(1.25 ell)) while the canonical check still passes; the
    # candidate with the smallest largest radius wins (smaller record boxes: easier kills, rectangles and pairs)
    cands = []
    if ok:
        cands.append(list(r))
    rp = list(D4['rR']) + list(D4['rI'])
    if all(x > 1 for x in rp):
        cands.append(rp)
    bestc = None
    for r0_ in cands:
        rr = list(r0_)
        ell_, okr = exact(rr)
        if not okr:
            for _ in range(3):
                rr = [max(rr[a], ell_[a] + 1) for a in range(m2)]
                ell_, okr = exact(rr)
                if okr:
                    break
        if not okr:
            continue
        for _ in range(6):
            r2 = [max((5 * ell_[a]) // 4 + 1, 1) for a in range(m2)]
            if max(r2) >= max(rr):
                break
            e2_, ok2 = exact(r2)
            if not ok2:
                break
            rr, ell_ = r2, e2_
        w_ = max(ell_[a] / rr[a] for a in range(m2))
        if bestc is None or max(rr) < max(bestc[0]):
            bestc = (rr, ell_, w_)
    if bestc is None:
        return False, (best[1] if best else rp), None, (best[0] if best else 9.99)
    return True, bestc[0], bestc[1], bestc[2]


def tsize(t):
    """v2: node count of a CE tuple tree (the cost proxy of its Lean posT43 check)"""
    if t[0] in ('cst', 'var'):
        return 1
    return 1 + sum(tsize(x) for x in t[1:] if isinstance(x, tuple))


def sh3(t, Q):
    """csubst (NPTL1.PT2.shF 3 7 3 Qs) t: var v < 3 -> var v, var 3 + j -> add (var 3 + j) Q_j (Q_j read only vars < 3)"""
    op = t[0]
    if op == 'var':
        v = t[1]
        if v < 3:
            return ('var', v)
        if v < 10:
            return ('add', ('var', v), Q[v - 3])
        return ('cst', 0, 0)
    if op == 'cst':
        return t
    if op in ('add', 'sub', 'mul'):
        return (op, sh3(t[1], Q), sh3(t[2], Q))
    return (op, sh3(t[1], Q))


def sh4(t, Q):
    """see the module text"""
    op = t[0]
    if op == 'var':
        v = t[1]
        if v < 3:
            return ('var', v)
        if v < 10:
            return ('add', ('var', 4 + (v - 3)), Q[v - 3])
        return ('cst', 0, 0)
    if op == 'cst':
        return t
    if op in ('add', 'sub', 'mul'):
        return (op, sh4(t[1], Q), sh4(t[2], Q))
    return (op, sh4(t[1], Q))


def rect_of4(D, Q, pad=8):
    """see the module text"""
    h = list(D['h'])
    rr = []
    for c in range(7):
        e = ('add', ('var', 4 + c), Q[c])
        re_, im_ = val4(D, e)
        dr, di = dev(re_, h), dev(im_, h)
        mr, mi = max(pad, dr // 1000), max(pad, di // 1000)
        rr.append([re_[0] - dr - mr, re_[0] + dr + mr, im_[0] - di - mi, im_[0] + di + mi])
    return rr


def rect_ok4(D, Q, rr):
    for c in range(7):
        lo, hi, il, ih = rr[c]
        for e in (eRL(c, lo), eRH(c, hi), eIL(c, il), eIH(c, ih)):
            if not posT4(D, sh4(e, Q))[0]:
                return False
    return True


def d3_of(D4):
    """see the module text"""
    assert D4['k'] == 4 and D4['h'][3] == 0 and D4['pc'][3] == 0, 'not a padded k = 4 record'
    assert all(r[3] == 0 for r in D4['V']) and all(x == 0 for row in D4['Y1'][3] for x in row), 'dummy parameter is used'
    return {'k': 3, 'n': D4['n'], 'pc': list(D4['pc'][:3]), 'h': list(D4['h'][:3]), 'cR': list(D4['cR']), 'cI': list(D4['cI']),
            'V': [list(r[:3]) for r in D4['V']], 'rR': list(D4['rR']), 'rI': list(D4['rI']), 'Y': D4['Y'], 'Y1': D4['Y1'][:3]}


def envX(D):
    k, n = D['k'], D['n']

    def env(t):
        if t < k:
            return ((D['pc'][t], [SC if s == t else 0 for s in range(k)], {}, 0), (0, [0] * k, {}, 0))
        if t < k + n:
            j = t - k
            return ((D['cR'][j], list(D['V'][j][:k]), {}, D['rR'][j]), (D['cI'][j], list(D['V'][n + j][:k]), {}, D['rI'][j]))
        return ((0, [0] * k, {}, 0), (0, [0] * k, {}, 0))
    return env


def val4(D, e):
    return CT.cteval4p(D['k'], D['h'], envX(D), e)


def dev(Tm, h):
    return TM.linmag(Tm, h) + TM.quadmag(Tm, h) + Tm[3]


def posT4(D, e):
    h = list(D['h'])
    if not all(x >= 0 for x in h):
        return False, None
    re_, _ = val4(D, e)
    d = dev(re_, h)
    return d < re_[0], (re_[0] - d) / max(abs(re_[0]), 1)


def nzT4(D, e):
    h = list(D['h'])
    if not all(x >= 0 for x in h):
        return False
    re_, im_ = val4(D, e)
    return dev(re_, h) < abs(re_[0]) or dev(im_, h) < abs(im_[0])


def eSi(s):
    return ('cst', 0, SC) if s else ('cst', 0, -SC)


def eRL(c, lo):
    return ('sub', ('var', 3 + c), ('cst', lo, 0))


def eRH(c, hi):
    return ('sub', ('cst', hi, 0), ('var', 3 + c))


def eIL(c, lo):
    return ('mul', eSi(False), ('sub', ('var', 3 + c), ('mul', eSi(True), ('cst', lo, 0))))


def eIH(c, hi):
    return ('mul', eSi(False), ('sub', ('mul', eSi(True), ('cst', hi, 0)), ('var', 3 + c)))


def ePh3TN(cR, cI, vR, vI, pT, a):
    """mirror of NPAL1.FNR.ePh3T true cR cI vR vI pT a (T-affine centre c + v (T - pT / SC), T = t^3; my npa_emit_piece_v5)"""
    cen = ('add', ('cst', cR, cI), ('mul', ('cst', vR, vI), ('sub', ET3, ('cst', pT, 0))))
    d = ('sub', ('mul', ('var', 3), ('add', ET3, ESIT)), ('mul', cen, ('sub', ET3, ESIT)))
    return ('sub', ('mul', ('cst', a, 0), ('add', ('mul', ET3, ET3), ('cst', SC, 0))), ('mul', d, ('conj', d)))


def phT(T):
    """phv true T = (T + i) / (T - i)"""
    return complex(T, 1) / complex(T, -1)


# ---- v5: mirrors of the full-affine PM trees (NPAL1.PieceNR5K4FUV1, namespace NPAL1.FUV); fb = family B (PNf)
V0T, V1T = ('var', 0), ('var', 1)


def eKqN(fb):
    return ('mul', V1T, ('mul', V1T, V1T)) if fb else V1T


def eKSN(fb):
    if fb:
        return ('mul', ('mul', V0T, ('mul', V0T, V0T)), ('mul', ('mul', V1T, ('mul', V1T, V1T)), ('mul', V1T, ('mul', V1T, V1T))))
    return ('mul', V0T, ('mul', V1T, V1T))


def eWFN(fb):
    return ('mul', eKqN(fb), ('add', ('mul', ET3, ET3), ('cst', SC, 0)))


def eMFN(fb):
    return ('mul', eKqN(fb), ('mul', ('add', ET3, ('cst', 0, SC)), ('add', ET3, ('cst', 0, SC))))


def eBCN(U, fb):
    """U: dict with cR / cI (lists), V (2 rows of 3 slopes), pc (3)"""
    K, KS = eKqN(fb), eKSN(fb)
    V = U['V']
    return ('add', ('add', ('add', ('mul', ('cst', U['cR'][0], U['cI'][0]), K),
                            ('mul', ('cst', V[0][0], V[1][0]), ('sub', KS, ('mul', ('cst', U['pc'][0], 0), K)))),
                    ('mul', ('cst', V[0][1], V[1][1]), ('sub', ('cst', SC, 0), ('mul', ('cst', U['pc'][1], 0), K)))),
            ('mul', ('cst', V[0][2], V[1][2]), ('sub', ('mul', K, ET3), ('mul', ('cst', U['pc'][2], 0), K))))


def eCWFN(U, fb):
    return ('mul', ('add', ('mul', ET3, ET3), ('cst', SC, 0)), eBCN(U, fb))


def ePhGMN(eM, eW, eCW, a):
    d = ('sub', ('mul', eM, ('var', 3)), eCW)
    return ('sub', ('mul', ('cst', a, 0), ('mul', eW, eW)), ('mul', d, ('conj', d)))


def u_full(recs, w0, w1, q0, q1, t0, t1, rmin, rep):
    """v5: the FULL-AFFINE U (centre slopes in s = (q w)^6, r = q^-6 and T = t^3; npa_ufull_test_v1 construction) and its radius:
    disc tests = the per-family ePhGM trees (NPAL1.FUV) on every shifted record (order-4 twin), plus GA.kcheckA on the full V rows."""
    lo = [q0 ** 6 * w0 ** 6, 1 / q1 ** 6, t0 ** 3]
    hi = [q1 ** 6 * w1 ** 6, 1 / q0 ** 6, t1 ** 3]
    pc = [((x + y) * SC) // 2 for x, y in zip(lo, hi)]
    h = []
    for t in range(3):
        c = Fr(pc[t], SC)
        wdt = max(c - lo[t], hi[t] - c)
        h.append(-((-wdt.numerator * SC) // wdt.denominator))
    sm, rm, Tm = [pc[t] / SC for t in range(3)]

    def newton(s_, r_, T_, W_):
        for _ in range(100):
            f_, df_ = UTB.poly_val(True, s_, r_, T_, W_, 1, -1)
            dW_ = -f_ / df_
            W_ += dW_
            if abs(dW_) < 1e-20 * max(1, abs(W_)):
                break
        return W_
    r0 = next(r for r in recs if r['key'] == 'PNb')
    W = newton(sm, rm, Tm, complex(r0['D']['cR'][0], r0['D']['cI'][0]) / SC * phT((r0['D']['pc'][2] / SC) ** 3))
    f, df = UTB.poly_val(True, sm, rm, Tm, W, 1, -1)
    g = 1 / df
    sl = []
    for t in range(3):
        p1, p2 = [sm, rm, Tm], [sm, rm, Tm]
        p1[t] += 1e-7
        p2[t] -= 1e-7
        sl.append((newton(*p1, W) - newton(*p2, W)) / 2e-7)
    cRU, cIU = int(round(W.real * SC)), int(round(W.imag * SC))
    V = [[int(round(s.real * SC)) for s in sl], [int(round(s.imag * SC)) for s in sl]]
    spread = 0.0
    for r in recs:
        x = r['rect'][0]
        Dp = r['D']['pc']
        a_, b_, t_ = Dp[0] / SC, Dp[1] / SC, Dp[2] / SC
        if r['key'] == 'PNf':
            s_, rr_ = (a_ * b_) ** 3, 1 / b_ ** 3
        else:
            s_, rr_ = a_ * b_, 1 / b_
        T_ = t_ ** 3
        cen = W + sl[0] * (s_ - sm) + sl[1] * (rr_ - rm) + sl[2] * (T_ - Tm)
        ph = phT(T_)
        for zr in (x[0], x[1]):
            for zi in (x[2], x[3]):
                spread = max(spread, abs(complex(zr, zi) / SC * ph - cen))
    R = max(spread * 1.5, rmin, 1e-12)
    Y = [[int(round(g.real * SC)), int(round(-g.imag * SC))], [int(round(g.imag * SC)), int(round(g.real * SC))]]
    for it in range(40):
        Rr = int(R * SC)
        aU = (Rr * Rr) // SC
        Dd = dict(k=3, n=1, F=[UTB.rowN2(True, False)], pc=pc, h=h, cR=[cRU], cI=[cIU], V=V, rR=[Rr], rI=[Rr], Y=Y)
        okd = True
        for r in recs:
            fb = r['key'] == 'PNf'
            e = ePhGMN(eMFN(fb), eWFN(fb), eCWFN(Dd, fb), aU)
            if not posT4(r['D4'], sh4(e, [to_tuple(q) for q in r['Q']]))[0]:
                okd = False
                break
        if okd:
            okU, worstU, _ = GA.kcheckA(Dd)
            rep.setdefault('utry', []).append([R, bool(okU), worstU])
            if okU:
                rep['U'] = {'W': [W.real, W.imag], 'slopes': [[s.real, s.imag] for s in sl], 'R': R, 'aU': aU, 'pc': pc, 'h': h,
                            'spread': spread, 'full': True}
                return Dd, aU, R, pc, h, cRU, cIU, V
        R *= 1.25
    raise AssertionError(('no full-affine U radius passes the ePhGM disc tests + kcheckA', rep.get('utry')))


def boxes(w0, w1, q0, q1, t0, t1):
    def fl(x):
        return Fr(math.floor(x * D2), D2)

    def ce(x):
        return Fr(math.ceil(x * D2), D2)

    def iv(lo, hi):
        return '%s:%s' % (fl(lo), ce(hi))
    A = ','.join([iv(w0 ** 6, w1 ** 6), iv(q0 ** 6, q1 ** 6), iv(t0, t1)])
    B = ','.join([iv(w0 ** 2, w1 ** 2), iv(q0 ** 2, q1 ** 2), iv(t0, t1)])
    return A, B


def rect_of3(D, Q, pad=8):
    """slot rectangles of the shifted tube (scale SC): TM range of add (var (3 + c)) Q_c on the D3 record, widened"""
    h = list(D['h'])
    rr = []
    for c in range(7):
        e = ('add', ('var', 3 + c), Q[c])
        re_, im_ = val4(D, e)
        dr, di = dev(re_, h), dev(im_, h)
        mr, mi = max(pad, dr // 1000), max(pad, di // 1000)
        rr.append([re_[0] - dr - mr, re_[0] + dr + mr, im_[0] - di - mi, im_[0] + di + mi])
    return rr


def rect_ok3(D, Q, rr):
    for c in range(7):
        lo, hi, il, ih = rr[c]
        for e in (eRL(c, lo), eRH(c, hi), eIL(c, il), eIH(c, ih)):
            if not posT4(D, sh3(e, Q))[0]:
                return False
    return True


def mode_recs(a):
    gen, seeds = a[0], a[1]
    w0, w1, q0, q1, t0, t1 = [Fr(x) for x in a[2:8]]
    key, out = a[8], a[9]
    TR = json.load(open(gen))
    spec = TR['kinds'][key]
    BA, BB = boxes(w0, w1, q0, q1, t0, t1)
    box3 = BB if key == 'PNf' else BA
    S = json.load(open(seeds))
    kills = {kid: to_tuple(spec['kills'][kid]) for kid in MENU8 if kid in spec['kills']}
    ex, ey = to_tuple(spec['ex']), to_tuple(spec['ey'])
    H = {}
    n = ng = 0
    with open(out, 'w') as fo:
        for s in S['seeds']:
            if s.get('key') != key:
                continue
            n += 1
            t_0 = time.time()
            r = {'key': key, 'idx': s['idx'], 'seeds': os.path.basename(seeds), 'box3': box3,
                 'cell': [str(x) for x in (w0, w1, q0, q1, t0, t1)], 'tool': 'npa_kt4_emit_pm_v2'}
            try:
                rec = C4.build(spec, key, s['zeta'], box3, H, want_kills=False)
                r['ok'] = bool(rec['ok_ellOK4'])
                r['ell_worst'] = rec['ell_worst']
                if CANON:
                    # v3: canonical merge-once radius + ell_cend (the plain verdict is kept as ok_plain / ell_worst_plain)
                    r['ok_plain'], r['ell_worst_plain'] = r['ok'], r['ell_worst']
                    okc, rc_, ellc, wc = canon_radius(rec['D'], rec['Q'], spec['rows'])
                    r['ok'], r['ell_worst'] = bool(okc), wc
                    if okc:
                        n_ = rec['D']['n']
                        rec['D']['rR'], rec['D']['rI'] = rc_[:n_], rc_[n_:]
                        rec['ell'] = ellc
                        r['canon'] = 'kt43c_twin_v2 ell_cend'
                if r['ok']:
                    D4 = rec['D']
                    D = d3_of(D4)
                    Q = [to_tuple(q) for q in rec['Q']]
                    # v2: cheapest shifted kill tree first; first pass with margin >= KMARG, else the best-margin pass
                    cands = sorted(((tsize(sh3(kills[kid], Q)), MENU8.index(kid), kid) for kid in MENU8 if kid in kills))
                    kc, best, tried = None, None, 0
                    for sz, _, kid in cands:
                        pk, mg = posT4(D4, sh4(kills[kid], Q))
                        tried += 1
                        if pk:
                            if mg >= KMARG:
                                best = (kid, mg, sz)
                                break
                            if best is None or mg > best[1]:
                                best = (kid, mg, sz)
                    if best is not None:
                        kc = MENU8.index(best[0])
                        r['kill'], r['kill_margin'], r['kill_size'] = best
                    r['kills_tried'] = tried
                    r['kc'] = kc
                    r['nzx'] = nzT4(D4, sh4(ex, Q))
                    r['nzy'] = nzT4(D4, sh4(ey, Q))
                    rr = rect_of4(D4, Q)
                    r['rect_ok'] = rect_ok4(D4, Q, rr)
                    r['rect'] = rr
                    r['D'] = D
                    r['D4'] = D4
                    r['Q'] = rec['Q']
                    r['ell'] = rec['ell']
            except Exception as ex_:
                r['ok'] = False
                r['error'] = repr(ex_)[:300]
            r['good'] = bool(r.get('ok') and r.get('kc') is not None and r.get('nzx') and r.get('nzy') and r.get('rect_ok'))
            ng += r['good']
            r['secs'] = round(time.time() - t_0, 1)
            fo.write(json.dumps(r) + '\n')
            fo.flush()
            print('class %s ok %s kill %s nz %s/%s rect %s good %s secs %s' % (s['idx'], r.get('ok'), r.get('kill'), r.get('nzx'),
                  r.get('nzy'), r.get('rect_ok'), r['good'], r['secs']), flush=True)
    print('DONE %s good %d / %d' % (key, ng, n), flush=True)


# ---------------------------------------------------------------- pair checks (mirror of NPAMMW1.PR4.pairM; PM comm / ties = NPAL1.FNR)
def sepC(RA, RB, c, neg):
    a, b = RA[c], RB[c]
    if neg:
        return a[1] < -b[1] or -b[0] < a[0] or a[3] < -b[3] or -b[2] < a[2]
    return a[1] < b[0] or b[1] < a[0] or a[3] < b[2] or b[3] < a[2]


def maxabsR(R, c):
    x = R[c]
    return max(abs(x[0]), abs(x[1])) + max(abs(x[2]), abs(x[3]))


def minabsR(R, c):
    x = R[c]
    return max(max(max(x[0], -x[1]), 0), max(max(x[2], -x[3]), 0))


def commQ(a, b, c):
    return ((a == 2 and b == 3) or (a == 3 and b == 2)) and 3 <= c <= 6


ALL7 = frozenset(range(7))
# v2: NPAL1.TQ6.tieQ6 L D: (a, b) -> (slot, monomial index k, rev); constants (L k, D k) per monomial
TQ6 = {(0, 1): (6, 0, True), (1, 0): (6, 0, False), (0, 2): (6, 1, True), (2, 0): (6, 1, False), (0, 3): (6, 1, True),
       (3, 0): (6, 1, False), (0, 4): (6, 2, True), (4, 0): (6, 2, False), (2, 1): (4, 3, True), (1, 2): (4, 3, False),
       (3, 1): (4, 3, True), (1, 3): (4, 3, False), (4, 1): (6, 4, True), (1, 4): (6, 4, False), (4, 2): (6, 5, True),
       (2, 4): (6, 5, False), (4, 3): (6, 5, True), (3, 4): (6, 5, False)}
EXQ6 = [(48, 24), (42, 24), (28, 16), (6, 0), (20, 8), (14, 8)]
assert EXQ6 == list(E3.EXQ)


def magok(RA, RB, c, rev, ln, ld):
    """NPAMMW1.PR4.magR on slot c of both records"""
    if not (0 <= ln and 0 < ld):
        return False
    if rev:
        return ln * maxabsR(RB, c) < ld * minabsR(RA, c)
    return ln * maxabsR(RA, c) < ld * minabsR(RB, c)


def pairM(RA, RB, a, b, L6, D6, kap, SA=ALL7, SB=ALL7):
    """mirror of NPAMMW1.PR4.pairM with the v2 tie table tieQ6 L6 D6 and the on-sets SA / SB of the two records
    (sepC needs the slot on both, magR needs t.c on A and t.c' on B, the additive tie slot 2 on both)"""
    same = a == b
    p1 = any((same or commQ(a, b, c)) and c in SA and c in SB and sepC(RA, RB, c, False) for c in range(7))
    p2 = any((same or commQ(a, b, c)) and c in SA and c in SB and sepC(RA, RB, c, SG[c]) for c in range(7))
    if p1 and p2:
        return 'rect'
    t = TQ6.get((a, b))
    if t is not None:
        c, k, rev = t
        if c in SA and c in SB and magok(RA, RB, c, rev, L6[k], D6[k]):
            return 'mag'
    if (a, b) in ((2, 3), (3, 2)) and 2 in SA and 2 in SB and maxabsR(RA, 2) + maxabsR(RB, 2) < kap:
        return 'add'
    return None


def pair_alts(RA, RB, a, b, L6, D6, kap):
    """see the module text"""
    same = a == b
    alts = []
    C1 = [c for c in range(7) if (same or commQ(a, b, c)) and sepC(RA, RB, c, False)]
    C2 = [c for c in range(7) if (same or commQ(a, b, c)) and sepC(RA, RB, c, SG[c])]
    for c in C1:
        for c2 in C2:
            m = (1 << c) | (1 << c2)
            alts.append((m, m))
    t = TQ6.get((a, b))
    if t is not None:
        c, k, rev = t
        if magok(RA, RB, c, rev, L6[k], D6[k]):
            alts.append((1 << c, 1 << c))
    if (a, b) in ((2, 3), (3, 2)) and maxabsR(RA, 2) + maxabsR(RB, 2) < kap:
        alts.append((1 << 2, 1 << 2))
    return frozenset(alts)


def min_kmask(recs, tags, L6, D6, kap):
    """see the module text"""
    K = len(recs)
    keys = sorted(set(tags))
    cnt = {a: tags.count(a) for a in keys}
    cons = {}
    for i in range(K):
        for j in range(i + 1, K):
            a, b = tags[i], tags[j]
            al = pair_alts(recs[i]['rect'], recs[j]['rect'], a, b, L6, D6, kap)
            assert al, ('pair fails even with all slots', i, j)
            if a <= b:
                cons.setdefault((a, b), set()).add(al)
            else:
                cons.setdefault((b, a), set()).add(frozenset((mb, ma) for ma, mb in al))

    def ok(a, Sa, b, Sb):
        for al in cons.get((a, b), ()):
            if not any((Sa & ma) == ma and (Sb & mb) == mb for ma, mb in al):
                return False
        return True
    cands = sorted(range(1, 128), key=lambda s: bin(s).count('1'))
    own = {a: [s for s in cands if ok(a, s, a, s)] for a in keys}
    best = [sum(cnt[a] for a in keys) * 7 + 1, None]

    def dfs(k, asg, cost):
        if cost >= best[0]:
            return
        if k == len(keys):
            best[0], best[1] = cost, dict(asg)
            return
        a = keys[k]
        rest = sum(cnt[x] for x in keys[k + 1:])
        for s in own[a]:
            c2 = cost + cnt[a] * bin(s).count('1')
            if c2 + rest >= best[0]:
                break
            if all(ok(min(x, a), asg[x] if x < a else s, max(x, a), s if x < a else asg[x]) for x in keys[:k]):
                asg[a] = s
                dfs(k + 1, asg, c2)
                del asg[a]
    dfs(0, {}, 0)
    assert best[1] is not None
    return {a: frozenset(c for c in range(7) if (best[1][a] >> c) & 1) for a in keys}


# ---------------------------------------------------------------- Lean text
def ce_lean(t):
    op = t[0]
    if op == 'cst':
        return '(CE.cst (%d) (%d))' % (t[1], t[2])
    if op == 'var':
        return '(CE.var %d)' % t[1]
    if op in ('add', 'sub', 'mul'):
        return '(CE.%s %s %s)' % (op, ce_lean(t[1]), ce_lean(t[2]))
    return '(CE.%s %s)' % (op, ce_lean(t[1]))


def ce_lean_sh3(t):
    op = t[0]
    if op == 'var':
        v = t[1]
        if v < 3:
            return '(CE.var %d)' % v
        if v < 10:
            return '(CE.add (CE.var %d) Q%d)' % (v, v - 3)
        return '(CE.cst 0 0)'
    if op == 'cst':
        return '(CE.cst (%d) (%d))' % (t[1], t[2])
    if op in ('add', 'sub', 'mul'):
        return '(CE.%s %s %s)' % (op, ce_lean_sh3(t[1]), ce_lean_sh3(t[2]))
    return '(CE.%s %s)' % (op, ce_lean_sh3(t[1]))


def ilist(xs):
    return '[' + ', '.join('(%d)' % x for x in xs) + ']'


def ilist2(xss):
    return '[' + ', '.join(ilist(xs) for xs in xss) + ']'


def ilist3(xsss):
    return '[' + ', '.join(ilist2(xss) for xss in xsss) + ']'


def qlean(x):
    x = Fr(x)
    return '(%d / %d : ℚ)' % (x.numerator, x.denominator) if x.denominator != 1 else '(%d : ℚ)' % x.numerator


HDR = 'set_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'

# v3: the canonical rewrite of every emitted Lean text (order matters: the specific names before the bare certO43)
CANONREP = [('import NPAL1.PieceNR5K4T6V1\n', 'import NPAL1.PieceNR5K4T6CV1\nimport NPTL1.CertO43EV1\nimport HKD.P43C.KTE\n'),
            ('HKD.P43.ellOK4_of_ellOK4PP', 'HKD.P43C.ellOK4E_of_ellOK4PPE'),
            ('NPTL1.CO43.certO43_ok', 'NPTL1.CO43E.certO43E_ok'), ('NPTL1.CO43.certO43_pos', 'NPTL1.CO43E.certO43E_pos'),
            ('NPTL1.CO43.certO43_nz', 'NPTL1.CO43E.certO43E_nz'),
            ('NPAL1.FNR4.pieceNR5kT43T6 ', 'NPAL1.FNR4.pieceNR5kT43T6C NPTL1.CO43E.certO43E '),
            ('NPTL1.CO43.certO43', 'NPTL1.CO43E.certO43E'),
            ('(PM label, native k = 3, certO43)', '(PM label, native k = 3, canonical certO43E)')]
CANONBAD = re.compile(r"NPTL1\.CO43\.|certO43(?!E)|HKD\.P43\.ellOK4_of_ellOK4PP|pieceNR5kT43T6 ")


def canontext(text):
    for a_, b_ in CANONREP:
        text = text.replace(a_, b_)
    m_ = CANONBAD.search(text)
    assert m_ is None, 'canon rewrite left a plain form: %r' % text[max(0, m_.start() - 60): m_.end() + 60]
    return text


# v4: the rectOK2 rewrite (applied after the canonical one): record line, piece cRAll, piece function, import
RECT2REP = [('import NPAL1.PieceNR5K4T6CV1\n', 'import NPAL1.PieceNR5K4T6CRV1\n'),
            ('NPTL1.PT2.rectOK NPTL1.CO43E.certO43E D ', 'HKD.RectP2.rectOK2 D '),
            ('NPTL1.PT2.rectOK NPTL1.CO43E.certO43E (T i)', 'HKD.RectP2.rectOK2 (T i)'),
            ('NPAL1.FNR4.pieceNR5kT43T6C ', 'NPAL1.FNR4.pieceNR5kT43T6CR ')]
RECT2BAD = re.compile(r"NPTL1\.PT2\.rectOK |pieceNR5kT43T6C |PieceNR5K4T6CV1")


def rect2text(text):
    for a_, b_ in RECT2REP:
        text = text.replace(a_, b_)
    m_ = RECT2BAD.search(text)
    assert m_ is None, 'rect2 rewrite left an order-4 rectangle form: %r' % text[max(0, m_.start() - 60): m_.end() + 60]
    return text


FULLREP = [('import NPAL1.PieceNR5K4T6CRV1\n', 'import NPAL1.PieceNR5K4FUV1\n'),
           ('NPAL1.FNR4.pieceNR5kT43T6CR ', 'NPAL1.FUV.pieceNR5kT43T6CRF '),
           ('U (by decide +kernel) U_ok (by decide +kernel) rfl rfl aU (by decide) rfl (by decide +kernel)\n',
            'U (by decide +kernel) U_ok (by decide +kernel) rfl rfl aU (by decide) rfl\n'),
           ('(NPAL1.FNR.ePh3T true (U.cR 0) (U.cI 0) (U.V 0 2) (U.V U.n 2) (U.pc 2) aU)) = true := by',
            '(NPAL1.FUV.ePhGM (NPAL1.FUV.eMF (NPAL1.FUV.keyFam kfTag)) (NPAL1.FUV.eWF (NPAL1.FUV.keyFam kfTag))\n'
            '      (NPAL1.FUV.eCWF U (NPAL1.FUV.keyFam kfTag)) aU)) = true := by'),
           ('(ePh3T true (U.cR 0) (U.cI 0) (U.V 0 2) (U.V U.n 2) (U.pc 2) aU)) = true :=',
            '(NPAL1.FUV.ePhGM (NPAL1.FUV.eMF (NPAL1.FUV.keyFam (tag i))) (NPAL1.FUV.eWF (NPAL1.FUV.keyFam (tag i)))\n'
            '      (NPAL1.FUV.eCWF U (NPAL1.FUV.keyFam (tag i))) aU)) = true :=')]
FULLBAD = re.compile(r"ePh3T|pieceNR5kT43T6CR |PieceNR5K4T6CRV1")


def fulltext(text):
    for a_, b_ in FULLREP:
        text = text.replace(a_, b_)
    m_ = FULLBAD.search(text)
    assert m_ is None, 'full-affine rewrite left a T-affine form: %r' % text[max(0, m_.start() - 60): m_.end() + 60]
    return text


def wr(path, text):
    """v3: write an emitted Lean module (canonical rewrite in the C modes); v4: + the rectOK2 rewrite in mode emitCR"""
    if CANON:
        text = canontext(text)
    if RECT2:
        assert CANON, 'emitCR is canonical + rectOK2'
        text = rect2text(text)
    if FULLU:
        assert RECT2, 'emitCRF is canonical + rectOK2 + full-affine U'
        text = fulltext(text)
    with open(path, 'w') as f:
        f.write(text)


def rect2_fix(r, pad=8):
    """see the module text"""
    D = r['D']
    k, n = 3, D['n']
    h = list(D['h'])
    X = TMX.Ctx(k, h)
    P_ = X.P

    def par(t):
        return ((D['pc'][t], [SC if s == t else 0 for s in range(k)], {p: 0 for p in P_}, 0), TMX.tconst(0, k))

    def env(t):
        if t < k:
            return par(t)
        if t < k + n:
            j = t - k
            return ((D['cR'][j], list(D['V'][j][:k]), {p: 0 for p in P_}, D['rR'][j]),
                    (D['cI'][j], list(D['V'][n + j][:k]), {p: 0 for p in P_}, D['rI'][j]))
        return (TMX.tconst(0, k), TMX.tconst(0, k))
    Q = [to_tuple(q) for q in r['Q']]
    memo = {}
    nw = 0
    for c in range(n):
        e = sh3(('var', 3 + c), Q)
        tr, ti = TMX.ceval(e, env, X, memo)
        dr = TMX.linmag(tr, h) + TMX.quadmag(tr, h) + tr[3]
        di = TMX.linmag(ti, h) + TMX.quadmag(ti, h) + ti[3]
        rl, rh, il, ih = r['rect'][c]
        if not rl + dr < tr[0]:
            rl, nw = tr[0] - dr - pad, nw + 1
        if not tr[0] + dr < rh:
            rh, nw = tr[0] + dr + pad, nw + 1
        if not il + di < ti[0]:
            il, nw = ti[0] - di - pad, nw + 1
        if not ti[0] + di < ih:
            ih, nw = ti[0] + di + pad, nw + 1
        r['rect'][c] = [rl, rh, il, ih]
    return nw


def mode_emit(a):
    sys.set_int_max_str_digits(0)
    gen = a[0]
    w0, w1, q0, q1, t0, t1 = [Fr(x) for x in a[1:7]]
    outdir, mod, rmin, batch = a[7], a[8], float(a[9]), int(a[10])
    recfiles = a[11:]
    TR = json.load(open(gen))
    recs = []
    for f in recfiles:
        for l in open(f):
            if l.strip():
                recs.append(json.loads(l))
    bad = [(r['key'], r['idx']) for r in recs if not r['good']]
    if bad:
        raise SystemExit('NOT GOOD records: %s' % bad[:10])
    recs.sort(key=lambda r: (KEYS.index(r['key']), r['idx']))
    K = len(recs)
    tags = [KEYS.index(r['key']) for r in recs]
    rep = {'mod': mod, 'box': [str(x) for x in (w0, w1, q0, q1, t0, t1)], 'K': K,
           'counts': {k: sum(1 for r in recs if r['key'] == k) for k in KEYS}, 'version': 'kt4pm1'}
    assert K >= 120, rep
    if FULLU:
        # v5: full-affine U (NPAL1.FUV.pieceNR5kT43T6CRF)
        U, aU, R, pc, h, cRU, cIU, VU = u_full(recs, w0, w1, q0, q1, t0, t1, rmin, rep)
    else:
        # ---- T-affine U over the router box (my v5 PM construction: W from the PNb centre times the slot phase)
        lo = [q0 ** 6 * w0 ** 6, 1 / q1 ** 6, t0 ** 3]
        hi = [q1 ** 6 * w1 ** 6, 1 / q0 ** 6, t1 ** 3]
        pc = [((x + y) * SC) // 2 for x, y in zip(lo, hi)]
        h = []
        for t in range(3):
            c = Fr(pc[t], SC)
            wdt = max(c - lo[t], hi[t] - c)
            h.append(-((-wdt.numerator * SC) // wdt.denominator))
        sm, rm, Tm = [pc[t] / SC for t in range(3)]
        r0 = next(r for r in recs if r['key'] == 'PNb')
        W = complex(r0['D']['cR'][0], r0['D']['cI'][0]) / SC * phT((r0['D']['pc'][2] / SC) ** 3)
        for _ in range(80):
            f, df = UTB.poly_val(True, sm, rm, Tm, W, 1, -1)
            dW = -f / df
            W += dW
            if abs(dW) < 1e-18 * max(1, abs(W)):
                break
        f, df = UTB.poly_val(True, sm, rm, Tm, W, 1, -1)
        g = 1 / df
        cRU, cIU = int(round(W.real * SC)), int(round(W.imag * SC))
        dT = 1e-6
        fp, _ = UTB.poly_val(True, sm, rm, Tm + dT, W, 1, -1)
        fm, _ = UTB.poly_val(True, sm, rm, Tm - dT, W, 1, -1)
        vW = -((fp - fm) / (2 * dT)) / df
        vRU, vIU = int(round(vW.real * SC)), int(round(vW.imag * SC))
        spread = 0.0
        for r in recs:
            x = r['rect'][0]
            tcr = r['D']['pc'][2] / SC
            ph = phT(tcr ** 3)
            cen = W + vW * (tcr ** 3 - Tm)
            for zr in (x[0], x[1]):
                for zi in (x[2], x[3]):
                    spread = max(spread, abs(complex(zr, zi) / SC * ph - cen))
        R = max(spread * 1.5, rmin, 1e-12)
        U, aU = None, None
        for it in range(40):
            Rr = int(R * SC)
            aU = (Rr * Rr) // SC
            Dd = dict(k=3, n=1, F=[UTB.rowN2(True, False)], pc=pc, h=h, cR=[cRU], cI=[cIU], V=[[0, 0, vRU], [0, 0, vIU]], rR=[Rr],
                      rI=[Rr], Y=[[int(round(g.real * SC)), int(round(-g.imag * SC))], [int(round(g.imag * SC)), int(round(g.real * SC))]])
            e = ePh3TN(cRU, cIU, vRU, vIU, pc[2], aU)
            if all(posT4(r['D4'], sh4(e, [to_tuple(q) for q in r['Q']]))[0] for r in recs):
                okU, worstU, _ = GA.kcheckA(Dd)
                rep.setdefault('utry', []).append([R, bool(okU), worstU])
                if okU:
                    U = Dd
                    break
            R *= 1.25
        assert U is not None, ('no U radius passes the shifted phase disc tests + kcheckA', rep.get('utry'))
        rep['U'] = {'W': [W.real, W.imag], 'dWdT': [vW.real, vW.imag], 'R': R, 'aU': aU, 'pc': pc, 'h': h, 'spread': spread}
        VU = [[0, 0, vRU], [0, 0, vIU]]
    # ---- v4: rectOK2 rectangles (order-2 twin; widen a failing side) before the pair checks
    if RECT2:
        nwid = sum(rect2_fix(r) for r in recs)
        rep['rect2_widened_sides'] = nwid
    # ---- pairs (v2: one tie constant pair per monomial, NPAL1.TQ6.tieQ6 L6 D6; then the per-key slot mask)
    L6, D6 = [], []
    for e1, e2 in EXQ6:
        Mk = E3.zbound(Fr(0), w1, e1) * E3.zbound(q0, q1, e2) * E3.zbound(t0, t1, 0)
        Dk = int(Fr(2 ** 20) / Mk)
        assert Dk >= 1 and Mk * Dk <= 2 ** 20
        L6.append(2 ** 20)
        D6.append(Dk)
    rep['tie6'] = [[L6[k], D6[k]] for k in range(6)]
    KAP = (2 * SC * w1.denominator ** 12) // (w1.numerator ** 12)
    assert Fr(KAP) * w1 ** 12 <= 2 * SC
    badp, how = [], {}
    for i in range(K):
        for j in range(i + 1, K):
            m = pairM(recs[i]['rect'], recs[j]['rect'], tags[i], tags[j], L6, D6, KAP)
            if m is None:
                badp.append([i, j, recs[i]['key'], recs[j]['key']])
            else:
                how[m] = how.get(m, 0) + 1
    rep['pairs'] = how
    if badp:
        json.dump(rep, open(os.path.join(outdir, 'emit_%s.json' % mod), 'w'), indent=1)
        raise SystemExit('PAIRS FAIL %d (sample %s)' % (len(badp), badp[:5]))
    SK = min_kmask(recs, tags, L6, D6, KAP)
    how = {}
    for i in range(K):
        for j in range(i + 1, K):
            m = pairM(recs[i]['rect'], recs[j]['rect'], tags[i], tags[j], L6, D6, KAP, SK[tags[i]], SK[tags[j]])
            assert m is not None, ('kmask fails pair', i, j)
            how[m] = how.get(m, 0) + 1
    rep['pairs_mask'] = how
    rep['mask'] = {KEYS[a]: sorted(SK[a]) for a in sorted(SK)}
    rep['rect_trees_per_piece'] = 4 * sum(len(SK[a]) for a in tags)
    rep['version'] = 'kt4pm4' + ('C' if CANON else '') + ('R' if RECT2 else '')
    # ---- Lean: UD
    base = os.path.join(outdir, *mod.split('.'))
    os.makedirs(base, exist_ok=True)
    L = ['import NPAL1.PieceNR5K4T6V1', 'import NPTL1.CEEqV1', 'import HKD.P43.Row', '', HDR,
         '/-! # %s.UD (npa_kt4_emit_pm_v2): the T-affine U tube (slot phase) of the KT4 PM piece -/' % mod, '',
         'namespace %s' % mod, '', 'open HA1.GK L8B.F1.Iv', '',
         'noncomputable def U : HA1.GK.KDataA where', '  k := 3', '  n := 1', '  F := fun _ => NPAL1.FNR.FUQ',
         '  pc := fun t => (%s : List Int).getD t 0' % ilist(pc), '  h := fun t => (%s : List Int).getD t 0' % ilist(h),
         '  cR := fun j => (%s : List Int).getD j 0' % ilist([cRU]), '  cI := fun j => (%s : List Int).getD j 0' % ilist([cIU]),
         '  V := fun a t => ((%s : List (List Int)).getD a []).getD t 0' % ilist2(VU),
         '  rR := fun j => (%s : List Int).getD j 0' % ilist([U['rR'][0]]), '  rI := fun j => (%s : List Int).getD j 0' % ilist([U['rI'][0]]),
         '  Y := fun a c => ((%s : List (List Int)).getD a []).getD c 0' % ilist2(U['Y']), '',
         'theorem U_ok : U.kcheckA = true := by decide +kernel', '', 'noncomputable def aU : Int := %d' % aU, '',
         'end %s' % mod, '']
    wr(os.path.join(base, 'UD.lean'), '\n'.join(L))
    # ---- Lean: record batches (native k = 3 records)
    nb = (K + batch - 1) // batch
    for b in range(nb):
        L = ['import %s.UD' % mod, '', HDR,
             '/-! # %s.B%d (npa_kt4_emit_pm_v2): KT4 records %d .. %d (PM label, native k = 3, certO43) -/' % (
                 mod, b, b * batch, min(K, (b + 1) * batch) - 1), '']
        for i in range(b * batch, min(K, (b + 1) * batch)):
            r = recs[i]
            D = r['D']
            a_ = tags[i]
            kc = r['kc']
            rows = TR['kinds'][r['key']]['rows']
            kill = TR['kinds'][r['key']]['kills'][MENU8[kc]]
            rr = r['rect']
            L += ['namespace %s.R%03d' % (mod, i), '', 'open HA1.GK CHTail.GK %s' % mod, '', 'noncomputable section', '',
                  'abbrev kfR := NPAL1.FNR.kfQK2 ⟨%d, by decide⟩' % a_, ''] + (['def kfTag : Fin 5 := ⟨%d, by decide⟩' % a_, ''] if FULLU else [])
            for j, q in enumerate(r['Q']):
                L.append('def Q%d : CE := %s' % (j, ce_lean(to_tuple(q))))
            L += ['def QL : List CE := [Q0, Q1, Q2, Q3, Q4, Q5, Q6]', 'def Qs : Nat → CE := fun j => QL.getD j (CE.cst 0 0)', '',
                  'def pcL : List Int := %s' % ilist(D['pc']), 'def hL : List Int := %s' % ilist(D['h']),
                  'def cRL : List Int := %s' % ilist(D['cR']), 'def cIL : List Int := %s' % ilist(D['cI']),
                  'def VL : List (List Int) := %s' % ilist2(D['V']), 'def rRL : List Int := %s' % ilist(D['rR']),
                  'def rIL : List Int := %s' % ilist(D['rI']), 'def YL : List (List Int) := %s' % ilist2(D['Y']),
                  'def Y1L : List (List (List Int)) := %s' % ilist3(D['Y1']), '',
                  'def FL : List CE := [%s]' % ',\n  '.join(ce_lean_sh3(to_tuple(t)) for t in rows), '',
                  'def D : HA1.GK.TM2.KDataT :=', '  { k := 3, n := 7, F := fun r => FL.getD r (CE.cst 0 0),',
                  '    pc := fun t => pcL.getD t 0, h := fun t => hL.getD t 0,',
                  '    cR := fun j => cRL.getD j 0, cI := fun j => cIL.getD j 0,', '    V := fun a t => (VL.getD a []).getD t 0,',
                  '    rR := fun j => rRL.getD j 0, rI := fun j => rIL.getD j 0,', '    Y := fun a c => (YL.getD a []).getD c 0,',
                  '    Y1 := fun t a c => ((Y1L.getD t []).getD a []).getD c 0 }', '',
                  'def ellL : List Int := %s' % ilist(r['ell']), 'def ell : Nat → Int := fun a => ellL.getD a 0', '',
                  'def rlL : List Int := %s' % ilist([x[0] for x in rr]), 'def rhL : List Int := %s' % ilist([x[1] for x in rr]),
                  'def ilL : List Int := %s' % ilist([x[2] for x in rr]), 'def ihL : List Int := %s' % ilist([x[3] for x in rr]),
                  'def onL : List Bool := [%s]' % ', '.join('true' if c in SK[a_] else 'false' for c in range(7)),
                  'def R : NPTL1.PT2.RectZ :=', '  ⟨fun c => onL.getD c false, fun c => rlL.getD c 0, fun c => rhL.getD c 0, fun c => ilL.getD c 0,',
                  '   fun c => ihL.getD c 0⟩', '', 'def KILL : CE := %s' % ce_lean_sh3(to_tuple(kill)), '',
                  'theorem kfR_k : kfR.k = 3 := rfl', 'theorem kfR_n : kfR.kd.n = 7 := rfl', '',
                  'theorem cok : ∃ e : Nat → Int, NPTL1.CO43.certO43.ok D e = true := by',
                  '  refine ⟨ell, ?_⟩', '  rw [NPTL1.CO43.certO43_ok]', '  exact HKD.P43.ellOK4_of_ellOK4PP D ell (by decide +kernel)', '',
                  'theorem ckR : kfR.k ≤ 3 := le_of_eq kfR_k', '',
                  'theorem cTs : HRA1.RA.shapeOK D.toKDataA 3 D.pc D.h = true := by', '  decide +kernel', '',
                  'theorem cTn : D.n = kfR.kd.n := by', '  rw [kfR_n]', '  rfl', '',
                  'theorem cTF : ∀ r < D.n, D.F r = csubst (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs) (kfR.F r) :=',
                  '  NPTL1.CEQ.rows_eq_of_all 7 (fun r => D.F r) (fun r => csubst (NPTL1.PT2.shF 3 7 3 Qs) (kfR.F r)) (by decide +kernel)', '',
                  'theorem cnz : NPTL1.CO43.certO43.nz D (csubst (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs) kfR.ex) = true ∧',
                  '    NPTL1.CO43.certO43.nz D (csubst (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs) kfR.ey) = true :=',
                  '  ⟨by decide +kernel, by decide +kernel⟩', '',
                  'theorem killEq : csubst (NPTL1.PT2.shF 3 7 3 Qs) (kfR.kill %d) = KILL :=' % kc,
                  '  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)', '',
                  'theorem kpos : HKD.T43K.posT43 D KILL = true := by', '  decide +kernel', '',
                  'theorem cP : NPTL1.CO43.certO43.pos D (csubst (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs) (kfR.kill %d)) = true := by' % kc,
                  '  rw [NPTL1.CO43.certO43_pos, kfR_k, kfR_n, killEq]', '  exact kpos', '',
                  'theorem ok : NPAMMW1.PR4.RecOK4NG NPTL1.CO43.certO43 kfR 3 Qs D.pc D.h %d D :=' % kc,
                  '  ⟨cok, ckR, cTs, cTn, cTF, cnz, cP⟩', '',
                  'theorem cPh : NPTL1.CO43.certO43.pos D (csubst (NPTL1.PT2.shF 3 7 3 Qs)',
                  '    (NPAL1.FNR.ePh3T true (U.cR 0) (U.cI 0) (U.V 0 2) (U.V U.n 2) (U.pc 2) aU)) = true := by', '  decide +kernel', '',
                  'theorem rect : NPTL1.PT2.rectOK NPTL1.CO43.certO43 D (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs) kfR.k kfR.kd.n R = true := by',
                  '  decide +kernel', '',
                  'theorem qT : NPTL1.PT.qchkK 3 D.pc D.h (NPAL1.FNR4.LKQ %s %s %s %s %s %s ⟨%d, by decide⟩)' % (
                      qlean(w0), qlean(w1), qlean(q0), qlean(q1), qlean(t0), qlean(t1), a_),
                  '    (NPAL1.FNR4.HKQ %s %s %s %s %s ⟨%d, by decide⟩) = true := by' % (
                      qlean(w1), qlean(q0), qlean(q1), qlean(t0), qlean(t1), a_),
                  '  decide +kernel', '', 'end', '', 'end %s.R%03d' % (mod, i), '']
        txt = '\n'.join(L).replace('\ndef ', '\nnoncomputable def ')
        wr(os.path.join(base, 'B%d.lean' % b), txt)
    # ---- Lean: the piece
    W6 = tuple(qlean(x) for x in (w0, w1, q0, q1, t0, t1))
    W5 = tuple(qlean(x) for x in (w1, q0, q1, t0, t1))
    L = ['\n'.join('import %s.B%d' % (mod, b) for b in range(nb)), '', HDR,
         '/-! # %s.Piece (npa_kt4_emit_pm_v2): the PM NR piece on native k = 3 order-4 records over w [%s, %s], q [%s, %s],' % (
             mod, w0, w1, q0, q1) + ' t [%s, %s] -/' % (t0, t1), '',
         'namespace %s' % mod, '', 'open HA1.GK CHTail.GK L8B.F1.Iv HA1.GK.TM2 HRA1.RA NPAL1.RAG NPAL1.FNR', '', 'noncomputable section', '',
         'def TL : List KDataT := [%s]' % ', '.join('R%03d.D' % i for i in range(K)),
         'def QsL : List (Nat → CE) := [%s]' % ', '.join('R%03d.Qs' % i for i in range(K)),
         'def RL : List NPTL1.PT2.RectZ := [%s]' % ', '.join('R%03d.R' % i for i in range(K)),
         'def tagL : List (Fin 5) := [%s]' % ', '.join(str(t) for t in tags),
         'def kcL : List Nat := [%s]' % ', '.join(str(r['kc']) for r in recs),
         'def T : Fin %d → KDataT := fun i => TL.getD i.val R000.D' % K,
         'def Qs : Fin %d → Nat → CE := fun i => QsL.getD i.val R000.Qs' % K,
         'def R : Fin %d → NPTL1.PT2.RectZ := fun i => RL.getD i.val R000.R' % K,
         'def tag : Fin %d → Fin 5 := fun i => tagL.getD i.val 0' % K,
         'def kc : Fin %d → Nat := fun i => kcL.getD i.val 0' % K,
         'def cenT : Fin %d → Nat → Int := fun i => (T i).pc' % K,
         'def widT : Fin %d → Nat → Int := fun i => (T i).h' % K, '',
         'theorem okAll : ∀ i : Fin %d, NPAMMW1.PR4.RecOK4NG NPTL1.CO43.certO43 (kfQK2 (tag i)) 3 (Qs i) (cenT i) (widT i) (kc i) (T i) :=' % K,
         '  fun i => match i with']
    L += ['  | ⟨%d, _⟩ => R%03d.ok' % (i, i) for i in range(K)]
    L += ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % K, '',
          'theorem cPhAll : ∀ i : Fin %d, NPTL1.CO43.certO43.pos (T i) (csubst (NPTL1.PT2.shF 3 7 3 (Qs i))' % K,
          '    (ePh3T true (U.cR 0) (U.cI 0) (U.V 0 2) (U.V U.n 2) (U.pc 2) aU)) = true :=', '  fun i => match i with']
    L += ['  | ⟨%d, _⟩ => R%03d.cPh' % (i, i) for i in range(K)]
    L += ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % K, '',
          'theorem cRAll : ∀ i : Fin %d, NPTL1.PT2.rectOK NPTL1.CO43.certO43 (T i)' % K,
          '    (NPTL1.PT2.shF (kfQK2 (tag i)).k (kfQK2 (tag i)).kd.n 3 (Qs i)) (kfQK2 (tag i)).k (kfQK2 (tag i)).kd.n (R i) = true :=',
          '  fun i => match i with']
    L += ['  | ⟨%d, _⟩ => R%03d.rect' % (i, i) for i in range(K)]
    L += ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % K, '',
          'theorem hqTAll : ∀ i : Fin %d, NPTL1.PT.qchkK 3 (cenT i) (widT i)' % K,
          '    (NPAL1.FNR4.LKQ %s %s %s %s %s %s (tag i))' % W6,
          '    (NPAL1.FNR4.HKQ %s %s %s %s %s (tag i)) = true :=' % W5,
          '  fun i => match i with']
    L += ['  | ⟨%d, _⟩ => R%03d.qT' % (i, i) for i in range(K)]
    L += ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % K, '',
          'def LFL : List Int := %s' % ilist(L6), 'def DFL : List Int := %s' % ilist(D6),
          'def LF : Nat → Int := fun k => LFL.getD k 0', 'def DF : Nat → Int := fun k => DFL.getD k 0', '',
          'def check (i j : Nat) : Bool :=',
          '  NPAMMW1.PR4.pairM (RL.getD i R000.R) (RL.getD j R000.R) (decide (tagL.getD i 0 = tagL.getD j 0))',
          '    (commQ (tagL.getD i 0) (tagL.getD j 0)) GBC146C1.NPAK.sgC (kfQK2 (tagL.getD j 0)).kd.n',
          '    (NPAL1.TQ6.tieQ6 LF DF (tagL.getD i 0) (tagL.getD j 0)) (tieAQ %d (tagL.getD i 0) (tagL.getD j 0))' % KAP, '',
          'theorem pairsOK : pairsB %d check = true := by decide +kernel' % K, '',
          '/-- **the KT4 PM piece** (native k = 3 order-4 records, SU form, per-monomial ties) -/',
          'def piece : RGK1.D3G.PieceC (D3ASM1.Core.LeadCoreSU 1) :=',
          '  NPAL1.FNR4.pieceNR5kT43T6 %s %s %s %s %s %s (by decide +kernel)' % W6,
          '    U (by decide +kernel) U_ok (by decide +kernel) rfl rfl aU (by decide) rfl (by decide +kernel)',
          '    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) LF DF (by decide +kernel)',
          '    (by decide +kernel) %d (by decide +kernel) %d tag kc T Qs cenT widT hqTAll okAll cPhAll R cRAll' % (KAP, K),
          '    (fun i j h => pairs_of_pairsB %d check pairsOK i j h) (by norm_num)' % K, '',
          'end', '', 'end %s' % mod, '', '#print axioms %s.piece' % mod, '']
    txt = '\n'.join(L).replace('\ndef ', '\nnoncomputable def ')
    wr(os.path.join(base, 'Piece.lean'), txt)
    rep['modules'] = ['%s.UD' % mod] + ['%s.B%d' % (mod, b) for b in range(nb)] + ['%s.Piece' % mod]
    json.dump(rep, open(os.path.join(outdir, 'emit_%s.json' % mod), 'w'), indent=1)
    print('EMITTED %s: K %d U R %.3g aU %d pairs %s modules %s' % (mod, K, R, aU, how, rep['modules']))


if __name__ == '__main__':
    m = sys.argv[1]
    if m == 'emitCRF':
        CANON, RECT2, FULLU = True, True, True
        m = 'emit'
    if m == 'emitCR':
        CANON, RECT2 = True, True
        m = 'emit'
    if m in ('recsC', 'emitC'):
        CANON = True
        m = m[:-1]
    {'recs': mode_recs, 'emit': mode_emit}[m](sys.argv[2:])
