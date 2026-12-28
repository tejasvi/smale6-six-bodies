#!/usr/bin/env python3
"""npamh_emit_v5c.py: the emitter of the cells of the first kind (modes seeds, recs, emit).

  seeds GEN CONV W Q T OUT [NSTEP]    follow the 120 roots of CONV in NSTEP straight steps to the point (W, Q, T), by Newton steps in double precision
  recs GEN INV SEEDS W0 W1 Q0 Q1 T0 T1 GROUP OUT      one record with exact integers for every root of GROUP over the cell
  emit GEN INV W0 W1 Q0 Q1 T0 T1 OUTDIR MODULE RMIN BATCH RECS..      the tube around the root u, the comparison of all pairs, the Lean texts

GEN holds the equations of the five groups of roots, INV the equations of the group PNa with two unknowns inverted.
Options that the published texts use: --cross --canon --rect2 --u4 (order-4 tube for u), --crossL --ysign (two more tests that tell pairs apart),
--cubic (records around a cubic centre where the check allows it, the others as before).
The name of the first version, npamh_emit_v1, stands in the heads of the texts; this version writes the texts of all earlier ones.
Expression trees: ('cst', re, im) with integers over 2^80, ('var', i), ('add' | 'sub' | 'mul', a, b), ('neg' | 'conj', a)."""
import os
import sys
import json
import time
from fractions import Fraction as Fr
sys.dont_write_bytecode = True
sys.setrecursionlimit(1000000)
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import npamm_kt4_emit_v2 as EM  # noqa: E402
import numpy as np  # noqa: E402
from complex_sum import csum  # noqa: E402  (as sum() of Python 3.14)

EM.K3, EM.MASK, EM.KMASK, EM.REKILL, EM.MAG2 = True, False, True, False, False
EM.LKR = 3
C4, E3, UTB, GA = EM.C4, EM.E3, EM.UTB, EM.GA
G = C4.G
SC = EM.SC
KEYS, MENU8 = EM.KEYS, EM.MENU8
to_tuple, sh_tree, posT4, nzT4 = EM.to_tuple, EM.sh_tree, EM.posT4, EM.nzT4
INV_SLOTS = (2, 3)
EONE = ('cst', SC, 0)
CERT = 'NPTL1.CO43.certO43'
ELLPP = 'HKD.P43.ellOK4_of_ellOK4PP'
CANON = False   # --canon : canonical-end k = 3 engine HKD.P43C.KTE, C := certO43E
CN = None


RECT2 = False   # --rect2 : packed order-2 rectangle check HKD.RectP2.rectOK2 (+ hR_of_rectOK2)
GT2 = None


def set_rect2():
    """--rect2 (with --cross --canon): record rectangles from the ORDER-2 TM of csubst(shF 3 7 3 Qs)(var (3 + c)) over D.envX , checked by the four strict inequalities ROLLOUT_rectOK2_v1; Lean record line HKD.RectP2.rectOK2, piece NPAMH1.PI2T5R.pieceNR5kT43I2t5R (module NPAMH1.PieceNRI2T5R2V1, hR_of_rectOK2); never mixed with rectOK in one piece."""
    global RECT2, GT2, PIECEFN, PIECEMOD
    if not (CROSS and CANON):
        raise SystemExit('--rect2 needs --cross --canon (the only rectOK2 piece is NPAMH1.PI2T5R.pieceNR5kT43I2t5R)')
    sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
    import gk_tm2_v1
    GT2 = gk_tm2_v1
    RECT2 = True
    PIECEFN, PIECEMOD = 'NPAMH1.PI2T5R.pieceNR5kT43I2t5R', 'NPAMH1.PieceNRI2T5R2V1'


U4 = False
U4R = None   # v3: --u4R=R forces the order-4 u-tube radius


def set_u4():
    """--u4 (with --cross --canon --rect2): the ORDER-4 u-tube; piece NPAMH1.PI2T5RU4.pieceNR5kT43I2t5RU4 (module NPAMH1.PieceNRI2T5RU4V1); UD imports O3P1.TM4.U4ProvV1 ."""
    global U4, PIECEFN, PIECEMOD
    if not (CROSS and CANON and RECT2):
        raise SystemExit('--u4 needs --cross --canon --rect2 (the only order-4 U piece is NPAMH1.PI2T5RU4.pieceNR5kT43I2t5RU4)')
    U4 = True
    PIECEFN, PIECEMOD = 'NPAMH1.PI2T5RU4.pieceNR5kT43I2t5RU4', 'NPAMH1.PieceNRI2T5RU4V1'


def tm2_slot(D3, Q, c):
    """order-2 TM (re, im) of add (var (3 + c)) Q_c over the k = 3 record's envX (unknown radii rR / rI)"""
    k, n = 3, D3['n']
    X = GT2.Ctx(k, D3['h'])
    P = X.P

    def env(t):
        if t < k:
            return ((D3['pc'][t], [SC if s == t else 0 for s in range(k)], {p: 0 for p in P}, 0), GT2.tconst(0, k))
        if t < k + n:
            j = t - k
            return ((D3['cR'][j], list(D3['V'][j][:k]), {p: 0 for p in P}, D3['rR'][j]),
                    (D3['cI'][j], list(D3['V'][n + j][:k]), {p: 0 for p in P}, D3['rI'][j]))
        return (GT2.tconst(0, k), GT2.tconst(0, k))
    return GT2.ceval(('add', ('var', 3 + c), to_tuple(Q[c])), env, X, {})


def tdev2(T, h):
    return GT2.linmag(T, h) + GT2.quadmag(T, h) + T[3]


def rect2_of(D4, Q, pad=8):
    """order-2 rectangles of the 7 slots (scale SC), widened by max(pad, dev / 1000) so the strict checks pass"""
    D3 = EM.d3_of(D4)
    h = list(D3['h'])
    rr = []
    for c in range(7):
        re_, im_ = tm2_slot(D3, Q, c)
        dr, di = tdev2(re_, h), tdev2(im_, h)
        mr, mi = max(pad, dr // 1000), max(pad, di // 1000)
        rr.append([re_[0] - dr - mr, re_[0] + dr + mr, im_[0] - di - mi, im_[0] + di + mi])
    return rr


def rect2_ok(D4, Q, rr):
    """mirror of HKD.RectP2.slotOK2 on every slot: rl + dev < c, c + dev < rh, il + dev < c_im, c_im + dev < ih"""
    D3 = EM.d3_of(D4)
    h = list(D3['h'])
    for c in range(7):
        re_, im_ = tm2_slot(D3, Q, c)
        dr, di = tdev2(re_, h), tdev2(im_, h)
        lo, hi, il, ih = rr[c]
        if not (lo + dr < re_[0] and re_[0] + dr < hi and il + di < im_[0] and im_[0] + di < ih):
            return False
    return True


def set_canon():
    """--canon: records re-tuned by py/npamh_canon_v1.py , record leaf HKD.P43C.ellOK4E_of_ellOK4PPE, certificate layer CERT = $NPAMH1_CERTE , pieces GENERIC in C (NPAMH1.PI2TC.pieceNR5kT43I2tC for --tie6, NPAMH1.PI2T5C.pieceNR5kT43I2t5C for --cross) called with C := CERT. Do NOT emit Lean from canon-sized records before certO43E exists ."""
    global CANON, CN, CERT, ELLPP, PIECEFN, PIECEMOD
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    if not os.path.exists(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'npamh_canon_v1.py')):
        sys.path.insert(1, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
    import npamh_canon_v1
    if CROSS:
        PIECEFN, PIECEMOD = 'NPAMH1.PI2T5C.pieceNR5kT43I2t5C', 'NPAMH1.PieceNRI2T5CV1'
    elif TIE6 and not TIE2:
        PIECEFN, PIECEMOD = 'NPAMH1.PI2TC.pieceNR5kT43I2tC', 'NPAMH1.PieceNRI2TCV1'
    else:
        raise SystemExit('--canon needs --tie6 (w <= .87) or --cross (generic-C pieces exist only for those two forms)')
    CN = npamh_canon_v1
    CANON = True
    CERT = os.environ.get('NPAMH1_CERTE', 'NPTL1.CO43E.certO43E')
    ELLPP = 'HKD.P43C.ellOK4E_of_ellOK4PPE'
POS = 'HKD.T43K.posT43'
KF = 'NPAMH1.FQI2.kfQI2'
PIECEFN = 'NPAMH1.PI2.pieceNR5kT43I2'
PAIRFN = 'NPAMMW1.PR4.pairM'
PIECEMOD = 'NPAMH1.PieceNRI2V1'
FAMB = {'PNf'}


def set_mag2():
    """--mag2 : squared-modulus magnitude tie NPAMMW1.PM2.magR2 in the pair mirror (EM.MAG2) and the Lean pair check NPAMMW1.PM2.pairM2, piece NPAMH1.PI2M2.pieceNR5kT43I2m2 (module NPAMH1.PieceNRI2M2V1)"""
    global PIECEFN, PAIRFN, PIECEMOD
    EM.MAG2 = True
    PIECEFN, PAIRFN, PIECEMOD = 'NPAMH1.PI2M2.pieceNR5kT43I2m2', 'NPAMMW1.PM2.pairM2', 'NPAMH1.PieceNRI2M2V1'


# --tie6: ONE tie constant pair per tie monomial (NPAMH1.TQ6.tieQ6 L D; exponents exQ6 k = exQ order; pair -> k as in
# htieQ: PNa-PNb (48, 24), PNa-PNe (42, 24), PNa-PNf (28, 16), PNe-PNb (6, 0), PNf-PNb (20, 8), PNf-PNe (14, 8))
EXQ6 = [(48, 24), (42, 24), (28, 16), (6, 0), (20, 8), (14, 8)]
TIEK = {(0, 1): 0, (1, 0): 0, (0, 2): 1, (2, 0): 1, (0, 3): 1, (3, 0): 1, (0, 4): 2, (4, 0): 2,
        (2, 1): 3, (1, 2): 3, (3, 1): 3, (1, 3): 3, (4, 1): 4, (1, 4): 4, (4, 2): 5, (2, 4): 5, (4, 3): 5, (3, 4): 5}
TIE6 = False
_TC = [[2 ** 20] * 6, [1] * 6]   # current [L, D] per monomial (uniform unless --tie6)


EWKNS = 'NPAMH1.PI2'   # namespace of eWK / eCWK used in the record disc tests (V1: NPAMH1.PI2; V2: NPAMH1.PI22)


def set_tie6(v1names=False):
    """--tie6 (implies --mag2): pairM2 with the per-monomial tie table. PRODUCTION names : piece NPAMH1.PI2T2.pieceNR5kT43I2t (NPAMH1.PieceNRI2TV2), disc trees NPAMH1.PI22.eWK / eCWK. --v1names: the frozen V1 names the pilot NPAMH1.PIL3 used (NPAMH1.PI2T.pieceNR5kT43I2t, NPAMH1.PieceNRI2TV1, NPAMH1.PI2.eWK)"""
    global TIE6, PIECEFN, PIECEMOD, EWKNS
    set_mag2()
    TIE6 = True
    if v1names:
        PIECEFN, PIECEMOD, EWKNS = 'NPAMH1.PI2T.pieceNR5kT43I2t', 'NPAMH1.PieceNRI2TV1', 'NPAMH1.PI2'
    else:
        PIECEFN, PIECEMOD, EWKNS = 'NPAMH1.PI2T2.pieceNR5kT43I2t', 'NPAMH1.PieceNRI2TV2', 'NPAMH1.PI22'


TIE2 = False                     # --tie2: TWO-SIDED ties (reverse side NPAMH1.TQ6R.tieQ6r L2 D2, pair check NPAMH1.PM3.pairM3)
_TC2 = [[2 ** 20] * 6, [1] * 6]   # reverse-side [L2, D2] per monomial: D2_k = floor(L2 * w0^e1 * q0^e2)


def set_tie2():
    """--tie2 (implies --tie6): piece NPAMH1.PI2T3.pieceNR5kT43I2t3 (NPAMH1.PieceNRI2T3V1, V2 chain), pair check NPAMH1.PM3.pairM3"""
    global TIE2, PIECEFN, PIECEMOD, PAIRFN
    set_tie6()
    TIE2 = True
    PIECEFN, PIECEMOD, PAIRFN = 'NPAMH1.PI2T3.pieceNR5kT43I2t3', 'NPAMH1.PieceNRI2T3V1', 'NPAMH1.PM3.pairM3'


CROSS = False                    # --cross: the collinearity test on slot 4 for the PNb / PNe key pairs (NPAMH1.PCX.pairM5)
CROSSL = False   # v4 --crossL: collinearity on slots 4, 5, 6 (NPAMH1.PieceNRI2T5RU4V2 / pairM6 / crossQL)
YSIGN = False   # v5 --ysign: slot-3 product sign test (NPAMH1.PieceNRI2T5RU4V3 / pairM7 / ySignQ)
CROSSQ = {(1, 2): 4, (1, 3): 4, (2, 1): 4, (3, 1): 4}   # mirror of NPAMH1.CXQ.crossQ


def set_cross():

    """--cross (implies --tie2): piece NPAMH1.PI2T5.pieceNR5kT43I2t5 (NPAMH1.PieceNRI2T5V1), pair check NPAMH1.PCX.pairM5"""
    global CROSS, PIECEFN, PIECEMOD, PAIRFN
    set_tie2()
    CROSS = True
    PIECEFN, PIECEMOD, PAIRFN = 'NPAMH1.PI2T5.pieceNR5kT43I2t5', 'NPAMH1.PieceNRI2T5V1', 'NPAMH1.PCX.pairM5'


def set_crossL():
    global CROSSL, PIECEFN, PIECEMOD, PAIRFN
    if not U4:
        raise SystemExit('--crossL needs --cross --canon --rect2 --u4')
    CROSSL = True
    PIECEFN, PIECEMOD, PAIRFN = 'NPAMH1.PI2T5RU4L.pieceNR5kT43I2t5RU4L', 'NPAMH1.PieceNRI2T5RU4V2', 'NPAMH1.PCX2.pairM6'


def set_ysign():
    global YSIGN, PIECEFN, PIECEMOD, PAIRFN
    if not CROSSL:
        raise SystemExit('--ysign needs --cross --canon --rect2 --u4 --crossL')
    YSIGN = True
    PIECEFN, PIECEMOD, PAIRFN = 'NPAMH1.PI2T5RU4Y.pieceNR5kT43I2t5RU4Y', 'NPAMH1.PieceNRI2T5RU4V3', 'NPAMH1.PCX3.pairM7'


CUBIC = False
CUBIC_STRICT = False
WC = None


def set_cubic(twd=__import__('os').path.dirname(__import__('os').path.abspath(__file__)),
              twe=__import__('os').path.dirname(__import__('os').path.abspath(__file__)), strict=False):
    global CUBIC, CUBIC_STRICT, WC
    if not (CROSS and CANON and RECT2 and U4 and CROSSL and YSIGN):
        raise SystemExit('--cubic needs --cross --canon --rect2 --u4 --crossL --ysign')
    CUBIC = True
    CUBIC_STRICT = strict
    sys.path.insert(0, twe)
    sys.path.insert(0, twd)
    import w_convert_v3 as _WC  # noqa: E402
    WC = _WC


def cubic_nz(DC, e):
    """exact twin of HKD.T43KC.nzT43C over envX4W (radius + cbnd)"""
    h_ = list(DC['h'])
    v_ = WC.KO.c4eval(e, lambda t_: WC.envX4W(DC, t_), h_, {}, False)
    for part_ in v_:
        T_ = (part_.c, part_.l, {p_: part_.Q[p_] for p_ in WC.PAIRS},
              part_.e + WC.KO.t4ca(part_, h_) + WC.KO.t4da(part_, h_))
        dev_ = WC.T2.linmag(T_, h_) + WC.T2.quadmag(T_, h_) + T_[3]
        if dev_ < abs(part_.c):
            return True
    return False


def ySignR(RA, RB):
    """mirror of NPAMH1.PCX3.ySignR: Re/Im (RA[1] * RB[3]) and Re/Im (RA[3]) have opposite strict signs"""
    a1, a3, b3 = RA[1], RA[3], RB[3]
    reP = [x1 * x3 - y1 * y3 for x1 in (a1[0], a1[1]) for y1 in (a1[2], a1[3]) for x3 in (b3[0], b3[1]) for y3 in (b3[2], b3[3])]
    imP = [x1 * y3 + y1 * x3 for x1 in (a1[0], a1[1]) for y1 in (a1[2], a1[3]) for x3 in (b3[0], b3[1]) for y3 in (b3[2], b3[3])]
    return ((all(v > 0 for v in reP) and a3[1] < 0) or (all(v < 0 for v in reP) and 0 < a3[0]) or
            (all(v > 0 for v in imP) and a3[3] < 0) or (all(v < 0 for v in imP) and 0 < a3[2]))


def crossR(RA, RB, c, c2):
    """mirror of NPAMH1.PCX.crossR: xa yb - ya xb has one strict sign over the 16 corners"""
    a, b = RA[c], RB[c2]
    vals = [xa * yb - ya * xb for xa in (a[0], a[1]) for ya in (a[2], a[3]) for xb in (b[0], b[1]) for yb in (b[2], b[3])]
    return all(v > 0 for v in vals) or all(v < 0 for v in vals)


def pairMv(RA, RB, a, b, kap, S=EM.ALL7, SB=None):
    """EM.pairM (mirror of pairM / pairM2 / pairM3) with the tie constants of the key pair's monomial (_TC) and, with --tie2, the
    reverse side of the identity (flag flipped, constants _TC2)"""
    SA = S
    SB = S if SB is None else SB
    same = a == b
    p1 = any((same or EM.commQ(a, b, c)) and c in SA and c in SB and EM.sepC(RA, RB, c, False) for c in range(7))
    p2 = any((same or EM.commQ(a, b, c)) and c in SA and c in SB and EM.sepC(RA, RB, c, EM.SG[c]) for c in range(7))
    if p1 and p2:
        return 'rect'
    t = E3.tieQ(a, b)
    if t is not None:
        c, c2, rev = t
        ln, ld = _TC[0][TIEK[(a, b)]], _TC[1][TIEK[(a, b)]]
        if 0 <= ln and 0 < ld and c in SA and c2 in SB and EM.magok(RA, RB, c, c2, rev, ln, ld):
            return 'mag'
        if TIE2:
            ln2, ld2 = _TC2[0][TIEK[(a, b)]], _TC2[1][TIEK[(a, b)]]
            if 0 <= ln2 and 0 < ld2 and c in SA and c2 in SB and EM.magok(RA, RB, c, c2, not rev, ln2, ld2):
                return 'mag2side'
    if CROSS and (a, b) in CROSSQ:
        for cc in ((4, 5, 6) if CROSSL else (CROSSQ[(a, b)],)):
            if cc in SA and cc in SB and crossR(RA, RB, cc, cc):
                return 'cross'
    if YSIGN and (a, b) in ((1, 2), (1, 3)) and 1 in SA and 3 in SA and 3 in SB and ySignR(RA, RB):
        return 'ysign'
    if YSIGN and (a, b) in ((2, 1), (3, 1)) and 3 in SA and 1 in SB and 3 in SB and ySignR(RB, RA):
        return 'ysign'
    if (a, b) in ((2, 3), (3, 2)) and 2 in SA and 2 in SB and EM.maxabsR(RA, 2) + EM.maxabsR(RB, 2) < kap:
        return 'add'
    return None


def pair_alts_v(RA, RB, a, b, ln, ld, kap):
    """EM.pair_alts with the per-monomial constants (_TC; the ln / ld arguments are ignored); installed as EM.pair_alts so that
    EM.min_kmask uses it"""
    same = a == b
    alts = []
    C1 = [c for c in range(7) if (same or EM.commQ(a, b, c)) and EM.sepC(RA, RB, c, False)]
    C2 = [c for c in range(7) if (same or EM.commQ(a, b, c)) and EM.sepC(RA, RB, c, EM.SG[c])]
    for c in C1:
        for c2 in C2:
            m = (1 << c) | (1 << c2)
            alts.append((m, m))
    t = E3.tieQ(a, b)
    if t is not None:
        c, c2, rev = t
        lnk, ldk = _TC[0][TIEK[(a, b)]], _TC[1][TIEK[(a, b)]]
        if 0 <= lnk and 0 < ldk and EM.magok(RA, RB, c, c2, rev, lnk, ldk):
            alts.append((1 << c, 1 << c2))
        if TIE2:
            ln2, ld2 = _TC2[0][TIEK[(a, b)]], _TC2[1][TIEK[(a, b)]]
            if 0 <= ln2 and 0 < ld2 and EM.magok(RA, RB, c, c2, not rev, ln2, ld2):
                alts.append((1 << c, 1 << c2))
    if CROSS and (a, b) in CROSSQ:
        for cc in ((4, 5, 6) if CROSSL else (CROSSQ[(a, b)],)):
            if crossR(RA, RB, cc, cc):
                alts.append((1 << cc, 1 << cc))
    if YSIGN and (a, b) in ((1, 2), (1, 3)) and ySignR(RA, RB):
        alts.append(((1 << 1) | (1 << 3), 1 << 3))
    if YSIGN and (a, b) in ((2, 1), (3, 1)) and ySignR(RB, RA):
        alts.append((1 << 3, (1 << 1) | (1 << 3)))
    if (a, b) in ((2, 3), (3, 2)) and EM.maxabsR(RA, 2) + EM.maxabsR(RB, 2) < kap:
        alts.append((1 << 2, 1 << 2))
    return frozenset(alts)


EM.pair_alts = pair_alts_v


def fam_point(key, w, q, t):
    """record parameters of the key's family"""
    if key in FAMB:
        return [w ** 2, q ** 2, t]
    return [w ** 6, q ** 6, t]


def nodes(t):
    if t[0] in ('cst', 'var'):
        return 1
    return 1 + sum(nodes(x) for x in t[1:])


def inv_zeta(zeta, slots=INV_SLOTS):
    out = []
    for j, (a, b) in enumerate(zeta):
        z = complex(float(a), float(b))
        if j in slots:
            z = 1 / z
        out.append([repr(z.real), repr(z.imag)])
    return out


# ---------------------------------------------------------------- seeds (continuation)
def mode_seeds(a):
    gen, conv, W, Q, T, out = a[0], a[1], Fr(a[2]), Fr(a[3]), Fr(a[4]), a[5]
    nstep = int(a[6]) if len(a) > 6 else 16
    TR = json.load(open(gen))
    S = json.load(open(conv))
    w0, q0, t0 = [Fr(x) for x in S['target_wqt']]
    H = {}
    kinds = {}
    res = {'tool': 'npamh_emit_v1 seeds', 'source': conv, 'from_wqt': [str(w0), str(q0), str(t0)],
           'target_wqt': [str(W), str(Q), str(T)], 'nstep': nstep, 'seeds': []}
    nf = 0
    for s in S['seeds']:
        key = s['key']
        if key not in kinds:
            kinds[key] = G.Kind({'rows': TR['kinds'][key]['rows'], 'kills': {}, 'ex': ['var', 3], 'ey': ['var', 4]}, 3, 7, H)
        Kd = kinds[key]
        z = np.array([complex(float(x), float(y)) for x, y in s['zeta']])
        ok = True
        for k in range(1, nstep + 1):
            lam = Fr(k, nstep)
            p = fam_point(key, w0 + lam * (W - w0), q0 + lam * (Q - q0), t0 + lam * (T - t0))
            z, c = Kd.newton(np.array([float(x) for x in p]), z, 40)
            if not c:
                ok = False
                break
        nf += not ok
        res['seeds'].append({'idx': s['idx'], 'key': key, 'ok': ok,
                             'zeta': [[repr(float(c.real)), repr(float(c.imag))] for c in z]})
    # per-key distinctness of the tracked roots
    mind = {}
    for key in KEYS:
        zs = [np.array([complex(float(x), float(y)) for x, y in r['zeta']]) for r in res['seeds'] if r['key'] == key]
        m = float('inf')
        for i in range(len(zs)):
            for j in range(i + 1, len(zs)):
                m = min(m, float(np.max(np.abs(zs[i] - zs[j]))))
        mind[key] = m
    res['min_dist'] = mind
    res['track_failures'] = nf
    with open(out, 'x') as fo:
        json.dump(res, fo)
    print('SEEDS %d tracked %s -> %s in %d steps, failures %d, min per-key distance %s' % (
        len(res['seeds']), res['from_wqt'], res['target_wqt'], nstep, nf, {k: '%.3g' % v for k, v in mind.items()}))
    assert nf == 0 and all(v > 1e-6 for v in mind.values()), 'tracking failed or merged roots'


# ---------------------------------------------------------------- records
INVKEYS = {'PNa'}   # keys read in the {2, 3} inverted chart (--invkeys=K1,K2,..: RECORD TESTS ONLY for keys other than PNa, whose
                    # Lean kinds do not exist yet; emit refuses them)


def load_inv(invf):
    """INVTREES = one file or a comma list of npamh_invlean_v2 outputs (one inverted kind each); merged kinds + per-kind source"""
    IT = {'kinds': {}, 'src': {}}
    for f in invf.split(','):
        J = json.load(open(f))
        for k, v in J['kinds'].items():
            IT['kinds'][k] = v
            IT['src'][k] = J.get('source', '')
    return IT


def spec_of(gen_tr, inv_tr, key):
    if key in INVKEYS:
        return inv_tr['kinds'][key]
    return gen_tr['kinds'][key]


def korder_of(spec, key):
    if key in INVKEYS:
        return sorted(MENU8, key=lambda kid: (nodes(to_tuple(spec['kills'][kid])), MENU8.index(kid)))
    return EM.KORDER[key]


def mode_recs(a):
    gen, invf, seedf = a[0], a[1], a[2]
    w0, w1, q0, q1, t0, t1 = [Fr(x) for x in a[3:9]]
    key, out = a[9], a[10]
    TR = json.load(open(gen))
    IT = load_inv(invf)
    spec = spec_of(TR, IT, key)
    if key in INVKEYS:
        # PNa (production) must be the {2, 3} chart; other keys: RECORD TESTS of any inverted slot set (e.g. C slots 4, 5, 6)
        assert key != 'PNa' or IT['kinds'][key].get('slots') == list(INV_SLOTS), 'PNa inverted trees are not the {2, 3} forms'
        assert os.path.basename(IT['src'][key]) == os.path.basename(gen), ('inverted trees made from another GEN (label?)',
                                                                          IT['src'][key], gen)
    BA, BB = EM.boxes(w0, w1, q0, q1, t0, t1)
    box3 = BB if key in FAMB else BA
    S = json.load(open(seedf))
    wc, qc, tc = (w0 + w1) / 2, (q0 + q1) / 2, (t0 + t1) / 2
    tg = [Fr(x) for x in S['target_wqt']]
    assert all(abs(float(x - y)) < 1e-12 for x, y in zip(tg, (wc, qc, tc))), ('seeds not at the cell centre', tg)
    kills = {kid: to_tuple(spec['kills'][kid]) for kid in MENU8}
    ex, ey = to_tuple(spec['ex']), to_tuple(spec['ey'])
    eL = to_tuple(spec['eL']) if key in INVKEYS else EONE
    kord = korder_of(spec, key)
    H = {}
    n = ng = 0
    with open(out, 'w') as fo:
        for s in S['seeds']:
            if s.get('key') != key:
                continue
            n += 1
            t_0 = time.time()
            r = {'key': key, 'idx': s['idx'], 'box3': box3, 'cell': [str(x) for x in (w0, w1, q0, q1, t0, t1)],
                 'inv': key in INVKEYS, 'version': 'npamh_emit_v1', 'canon': CANON}
            zeta = inv_zeta(s['zeta'], IT['kinds'][key]['slots']) if key in INVKEYS else s['zeta']
            rec = C4.build(spec, key, zeta, box3, H, want_kills=False)
            r['ok'] = bool(rec['ok_ellOK4'])
            r['ell_worst'] = rec['ell_worst']
            if CANON:
                # --canon : re-tune the radii with the canonical-end twin (HKD.P43C.KTE); ell = ell_cend
                ct = CN.canon_tune(rec['D'], spec['rows'], rec['Q'])
                r['ok_plain'], r['ell_worst_plain'] = r['ok'], r['ell_worst']
                r['ok'], r['ell_worst'] = ct['ok'], ct['worst']
                rec['D']['rR'], rec['D']['rI'] = ct['rR'], ct['rI']
                rec['ell'] = ct['ell']
            if r['ok']:
                D = rec['D']
                Q = [to_tuple(q) for q in rec['Q']]
                kc = None
                for kid in kord:
                    pk, mg = posT4(D, sh_tree(kills[kid], Q))
                    if pk:
                        kc, r['kill_margin'], r['kill'] = MENU8.index(kid), mg, kid
                        break
                r['kc'] = kc
                r['nzx'] = nzT4(D, sh_tree(ex, Q))
                r['nzy'] = nzT4(D, sh_tree(ey, Q))
                r['nzL'] = nzT4(D, sh_tree(eL, Q))
                if RECT2:
                    # the usual (order-4 range) rectangles, checked by the order-2 twin; widened to cover the order-2 range only
                    # where a side fails
                    rr = EM.rect_of(D, Q)
                    if not rect2_ok(D, rec['Q'], rr):
                        r2 = rect2_of(D, rec['Q'])
                        rr = [[min(a[0], b[0]), max(a[1], b[1]), min(a[2], b[2]), max(a[3], b[3])] for a, b in zip(rr, r2)]
                        r['rect2_widened'] = True
                    r['rect_ok'] = rect2_ok(D, rec['Q'], rr)
                    r['rect2'] = True
                else:
                    rr = EM.rect_of(D, Q)
                    r['rect_ok'] = EM.rect_ok(D, Q, rr)
                r['rect'] = rr
                r['D'] = D
                r['Q'] = rec['Q']
                r['ell'] = rec['ell']
            r['good'] = bool(r['ok'] and r.get('kc') is not None and r.get('nzx') and r.get('nzy') and r.get('nzL')
                             and r.get('rect_ok'))
            ng += r['good']
            r['secs'] = round(time.time() - t_0, 1)
            fo.write(json.dumps(r) + '\n')
            fo.flush()
            print('class %s ok %s ell %.3g kill %s margin %s nz %s/%s/%s rect %s good %s secs %s' % (
                s['idx'], r['ok'], r['ell_worst'], r.get('kill'), ('%.3g' % r['kill_margin']) if 'kill_margin' in r else '-',
                r.get('nzx'), r.get('nzy'), r.get('nzL'), r.get('rect_ok'), r['good'], r['secs']), flush=True)
    print('DONE %s good %d / %d' % (key, ng, n), flush=True)


# ---------------------------------------------------------------- full-affine U disc test (mirror of NPAMH1.UFN / NPAMH1.PI2)
EWA = ('var', 1)
EWB = ('mul', ('var', 1), ('mul', ('var', 1), ('var', 1)))
ET3 = ('mul', ('var', 2), ('mul', ('var', 2), ('var', 2)))


def eCWA(cR, cI, V, pc):
    """NPAMH1.UFN.eCWA U"""
    cC, v0, v1, v2 = ('cst', cR, cI), ('cst', V[0][0], V[1][0]), ('cst', V[0][1], V[1][1]), ('cst', V[0][2], V[1][2])
    x0, x1 = ('var', 0), ('var', 1)
    return ('add', ('add', ('mul', cC, x1),
                    ('mul', v0, ('sub', ('mul', x1, ('mul', x1, x0)), ('mul', ('cst', pc[0], 0), x1)))),
            ('add', ('mul', v1, ('sub', ('cst', SC, 0), ('mul', ('cst', pc[1], 0), x1))),
             ('mul', v2, ('sub', ('mul', x1, ET3), ('mul', ('cst', pc[2], 0), x1)))))


def eCWB(cR, cI, V, pc):
    """NPAMH1.UFN.eCWB U"""
    cC, v0, v1, v2 = ('cst', cR, cI), ('cst', V[0][0], V[1][0]), ('cst', V[0][1], V[1][1]), ('cst', V[0][2], V[1][2])
    x0 = ('var', 0)
    return ('add', ('add', ('mul', cC, EWB),
                    ('mul', v0, ('sub', ('mul', EWB, ('mul', EWB, ('mul', x0, ('mul', x0, x0)))), ('mul', ('cst', pc[0], 0), EWB)))),
            ('add', ('mul', v1, ('sub', ('cst', SC, 0), ('mul', ('cst', pc[1], 0), EWB))),
             ('mul', v2, ('sub', ('mul', EWB, ET3), ('mul', ('cst', pc[2], 0), EWB)))))


def ePhG(eW, eCW, a):
    """NPAMMF1.UFV.ePhG eW eCW a = a W^2 - |W z0 - CW|^2"""
    d = ('sub', ('mul', eW, ('var', 3)), eCW)
    return ('sub', ('mul', ('cst', a, 0), ('mul', eW, eW)), ('mul', d, ('conj', d)))


def ePhGK(tag, cR, cI, V, pc, a):
    """NPAMMF1.UFV.ePhG (NPAMH1.PI2.eWK tag) (NPAMH1.PI2.eCWK U tag) a"""
    if tag == 4:
        return ePhG(EWB, eCWB(cR, cI, V, pc), a)
    return ePhG(EWA, eCWA(cR, cI, V, pc), a)


# ---------------------------------------------------------------- --u4: order-4 u-tube trees (mirror of NPAMMF1.CU4 / NPAMH1.UFN4)
def cpw4(e, k):
    """NPAMMF1.CU4.cpw e k (cpw e 0 = cst SC 0, cpw e (k + 1) = mul e (cpw e k))"""
    return ('cst', SC, 0) if k == 0 else ('mul', e, cpw4(e, k - 1))


def ePcU4(cs):
    """NPAMMF1.CU4.ePcU cs (cs = [(cr, ci, a, b, c)])"""
    t = ('cst', 0, 0)
    for (cr, ci, a, b, c) in reversed(cs):
        t = ('add', ('mul', ('cst', cr, ci), ('mul', cpw4(('var', 0), a), ('mul', cpw4(('var', 1), b), cpw4(('var', 2), c)))), t)
    return t


def ePcW4(cs, fam):
    """NPAMH1.UFN4.ePcWA cs (fam 0) / ePcWB cs (fam 1)"""
    t = ('cst', 0, 0)
    for (cr, ci, a, b, c) in reversed(cs):
        if fam == 0:
            mono = ('mul', cpw4(('var', 0), a), ('mul', cpw4(('var', 1), a + 3 - b), cpw4(('var', 2), 3 * c)))
        else:
            mono = ('mul', cpw4(('var', 0), 3 * a), ('mul', cpw4(('var', 1), 3 * a + 9 - 3 * b), cpw4(('var', 2), 3 * c)))
        t = ('add', ('mul', ('cst', cr, ci), mono), t)
    return t


def e4W(tag):
    """NPAMH1.UFN4.eW4K tag"""
    return cpw4(('var', 1), 9) if tag == 4 else cpw4(('var', 1), 3)


def e4CW(tag, D4, cs):
    """NPAMH1.UFN4.eCW4K D4.toKDataA cs tag"""
    if tag == 4:
        return ('add', ('mul', cpw4(('var', 1), 6), eCWB(D4['cR'][0], D4['cI'][0], D4['V'], D4['pc'])), ePcW4(cs, 1))
    return ('add', ('mul', cpw4(('var', 1), 2), eCWA(D4['cR'][0], D4['cI'][0], D4['V'], D4['pc'])), ePcW4(cs, 0))


def u4_record(lo, hi, pc, h, W, recs, tags, rmin, ncheb=6):
    """the order-4 u-tube of the cell: cubic centre cs (Chebyshev least squares of the FUQ root over the router box, expanded exactly to raw monomials), 1-unknown record D4 on csubst (shU cs) FUQ , radius = the smallest R >= max(1.5 * record u-spread around the centre, RMIN) on a 1.25 ladder where the canonical residual contracts AND every record passes its disc test posT4(ePhG (e4W tag) (e4CW tag D4 cs) aU) on its shifted rows. Returns (D4, cs, ell, aU, info)."""
    import itertools
    import math
    sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
    import npa_tm2_gen_v1 as G4
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    if not os.path.exists(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'npamh_canon_v1.py')):
        sys.path.insert(1, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
    import npamh_canon_v1 as NC4
    KC4, T24, GA4 = NC4.KC, NC4.T2, NC4.GA
    MON3 = [m for d in range(4) for m in itertools.product(range(4), repeat=3) if sum(m) == d]
    pcf = np.array([pc[t] / SC for t in range(3)])
    hf = np.array([h[t] / SC for t in range(3)])

    def root(p, w):
        for _ in range(80):
            f, df = UTB.poly_val(True, p[0], p[1], p[2], w, -1, -1)
            dw = -f / df
            w += dw
            if abs(dw) < 1e-17 * max(1.0, abs(w)):
                return w, True
        return w, bool(abs(dw) < 1e-12)
    W, okW = root(pcf, W)
    assert okW, 'U root Newton at the box centre'
    nodes = [float(np.cos((2 * i + 1) * np.pi / (2 * ncheb))) for i in range(ncheb)]
    A, Yv = [], []
    for xi in itertools.product(nodes, repeat=3):
        Wg, okg = root(pcf + hf * np.array(xi), W)
        assert okg and abs(Wg - W) < 0.5, ('U root branch lost on the Chebyshev grid', xi)
        A.append([float(np.prod([xi[t] ** m[t] for t in range(3)])) for m in MON3])
        Yv.append(Wg)
    A = np.array(A).astype(complex)
    cfit = np.linalg.lstsq(A, np.array(Yv), rcond=None)[0]
    pF = [Fr(pc[t], SC) for t in range(3)]
    hF = [Fr(h[t], SC) for t in range(3)]
    raw = {}
    for m, cm in zip(MON3, cfit):
        cr, ci = Fr(int(round(cm.real * SC)), SC), Fr(int(round(cm.imag * SC)), SC)
        polys = [{k: Fr(math.comb(m[t], k)) * (-pF[t]) ** (m[t] - k) / hF[t] ** m[t] for k in range(m[t] + 1)} for t in range(3)]
        for (ka, va), (kb, vb), (kc_, vc) in itertools.product(polys[0].items(), polys[1].items(), polys[2].items()):
            v = va * vb * vc
            re_, im_ = raw.get((ka, kb, kc_), (Fr(0), Fr(0)))
            raw[(ka, kb, kc_)] = (re_ + cr * v, im_ + ci * v)
    cs = []
    for (ka, kb, kc_), (re_, im_) in sorted(raw.items(), key=lambda kv: (sum(kv[0]), kv[0])):
        rr_, ii_ = int(round(re_ * SC)), int(round(im_ * SC))
        if rr_ or ii_:
            cs.append((rr_, ii_, ka, kb, kc_))
    assert all(a + b + c <= 3 for (_, _, a, b, c) in cs)

    def pcval(p):
        return csum(complex(cr, ci) / SC * p[0] ** a * p[1] ** b * p[2] ** c for (cr, ci, a, b, c) in cs)
    F0 = UTB.rowN2(False, False)
    F4 = KC4.sh3q(F0, [ePcU4(cs)])

    def to_list(e):
        return [to_list(x) if isinstance(x, tuple) else x for x in e]
    Kd = G4.Kind({'rows': [to_list(F4)], 'kills': {}, 'ex': ['var', 3], 'ey': ['var', 3]}, 3, 1, {})
    z0, convd = Kd.newton(pcf, np.array([W - pcval(pcf)]), 40)
    assert convd, 'U4 record centre Newton'
    D3, cond = G4.make_record(Kd, pcf, hf, z0, 1e-6)
    D4 = {'k': 3, 'n': 1, 'F': [F4], 'pc': list(pc), 'h': list(h), 'cR': D3['cR'], 'cI': D3['cI'], 'V': D3['V'],
          'rR': [0], 'rI': [0], 'Y': D3['Y'], 'Y1': D3['Y1']}
    slopes = [[GA4.slope3(F4, 3, 4)]]

    def rowq_at(R_):
        D4['rR'], D4['rI'] = [R_], [R_]
        _, Mm = T24.parts(D4, slopes)
        return KC4.rowq(D4, Mm, True, rows_canon=False)
    cen0 = complex(D4['cR'][0], D4['cI'][0]) / SC
    vv = [complex(D4['V'][0][t], D4['V'][1][t]) / SC for t in range(3)]
    spread = 0.0
    for r in recs:
        x = r['rect'][0]
        sr = router_of(r)
        cen = pcval(sr) + cen0 + csum(vv[t] * (sr[t] - pc[t] / SC) for t in range(3))
        for zr in (x[0], x[1]):
            for zi in (x[2], x[3]):
                spread = max(spread, abs(complex(zr, zi) / SC - cen))
    R = max(1.5 * spread, rmin, 1e-9)
    if U4R is not None:
        R = U4R
    tries = []
    for it in range(1 if U4R is not None else 40):
        Rr = int(R * SC)
        rq = rowq_at(Rr)
        okR = all(rq[a] < Rr * SC for a in range(2))
        aU = (Rr * Rr) // SC
        okph = okR and all(posT4(r['D'], sh_tree(ePhG(e4W(tg), e4CW(tg, D4, cs), aU), [to_tuple(q) for q in r['Q']]))[0]
                           for r, tg in zip(recs, tags))
        tries.append([R, bool(okR), bool(okph)])
        if okR and okph:
            ell = [KC4.cdiv(v, SC) for v in rq]
            assert all(ell[a] < Rr for a in range(2)), ('ell >= r', ell, Rr)
            info = {'W': [W.real, W.imag], 'cs_n': len(cs), 'cond': cond, 'spread': spread, 'R': R, 'aU': aU, 'ell': ell,
                    'tries': tries, 'pc': pc, 'h': h}
            return D4, cs, ell, aU, info
        R *= 1.25
    raise AssertionError(('no order-4 U radius passes the canonical residual + the record disc tests', tries))


def router_of(r):
    """(s, r, T) = parU of the record centre (record parameters of the key's family)"""
    x0, x1, x2 = [r['D']['pc'][t] / SC for t in range(3)]
    if r['key'] in FAMB:
        return (x1 * x0) ** 3, 1 / x1 ** 3, x2 ** 3
    return x1 * x0, 1 / x1, x2 ** 3


def mode_emit(a):
    gen, invf = a[0], a[1]
    w0, w1, q0, q1, t0, t1 = [Fr(x) for x in a[2:8]]
    outdir, mod, rmin, batch = a[8], a[9], float(a[10]), int(a[11])
    os.makedirs(outdir, exist_ok=True)
    recfiles = a[12:]
    TR = json.load(open(gen))
    IT = load_inv(invf)
    assert INVKEYS == {'PNa'}, 'emit: only key 0 has an inverted Lean kind (NPAMH1.FNRI2.kfPNaKI2)'
    recs = []
    for f in recfiles:
        for l in open(f):
            if l.strip():
                recs.append(json.loads(l))
    bad = [(r['key'], r['idx']) for r in recs if not r['good']]
    if bad:
        raise SystemExit('NOT GOOD records: %s' % bad[:10])
    cellS = [str(x) for x in (w0, w1, q0, q1, t0, t1)]
    assert all(r['cell'] == cellS for r in recs), 'records of another cell'
    assert all(bool(r.get('canon', False)) == CANON for r in recs), 'records sized by the other ell engine (--canon mismatch)'
    assert all(bool(r.get('rect2', False)) == RECT2 for r in recs), 'records with the other rectangle form (--rect2 mismatch)'
    recs.sort(key=lambda r: (KEYS.index(r['key']), r['idx']))
    K = len(recs)
    tags = [KEYS.index(r['key']) for r in recs]
    rep = {'mod': mod, 'box': cellS, 'K': K, 'counts': {k: sum(1 for r in recs if r['key'] == k) for k in KEYS},
           'version': 'npamh_emit_v1 (inverted PNa {2,3}, full-affine U, RecOK4, kmask)'}
    assert K >= 120, rep
    assert len(set((r['key'], r['idx']) for r in recs)) == K, 'duplicate records'
    # ---- full-affine U over the router box (MM phase-free centre W = z0)
    lo = [q0 ** 6 * w0 ** 6, 1 / q1 ** 6, t0 ** 3]     # NPAMM1.FNR.LU2
    hi = [q1 ** 6 * w1 ** 6, 1 / q0 ** 6, t1 ** 3]     # NPAMM1.FNR.HU
    pc = [((x + y) * SC) // 2 for x, y in zip(lo, hi)]
    h = []
    for t in range(3):
        c = Fr(pc[t], SC)
        wdt = max(c - lo[t], hi[t] - c)
        h.append(-((-wdt.numerator * SC) // wdt.denominator))
    sm, rm, Tm = [pc[t] / SC for t in range(3)]
    r0 = next(r for r in recs if r['key'] == 'PNb')
    W = complex(r0['D']['cR'][0], r0['D']['cI'][0]) / SC
    for _ in range(80):
        f, df = UTB.poly_val(True, sm, rm, Tm, W, -1, -1)
        dW = -f / df
        W += dW
        if abs(dW) < 1e-18 * max(1, abs(W)):
            break
    f, df = UTB.poly_val(True, sm, rm, Tm, W, -1, -1)
    if U4:
        D4U, CS4, ELL4, aU, info4 = u4_record(lo, hi, pc, h, W, recs, tags, rmin)
        rep["U4"] = info4
        R, spread, U = info4["R"], info4["spread"], None
        rep["U"] = {"W": info4["W"], "R": R, "aU": aU, "pc": pc, "h": h, "spread": spread, "order4": True}
    else:
        g = 1 / df
        cRU, cIU = int(round(W.real * SC)), int(round(W.imag * SC))

        def slope(i, d):
            p = [sm, rm, Tm]
            p[i] += d
            fp, _ = UTB.poly_val(True, p[0], p[1], p[2], W, -1, -1)
            p[i] -= 2 * d
            fm, _ = UTB.poly_val(True, p[0], p[1], p[2], W, -1, -1)
            return -((fp - fm) / (2 * d)) / df
        vS, vR, vT = slope(0, 1e-7), slope(1, 1e-7), slope(2, 1e-6)
        VU = [[int(round(v.real * SC)) for v in (vS, vR, vT)], [int(round(v.imag * SC)) for v in (vS, vR, vT)]]
        spread = 0.0
        for r in recs:
            x = r['rect'][0]
            s_r, r_r, T_r = router_of(r)
            cen = W + vS * (s_r - sm) + vR * (r_r - rm) + vT * (T_r - Tm)
            for zr in (x[0], x[1]):
                for zi in (x[2], x[3]):
                    spread = max(spread, abs(complex(zr, zi) / SC - cen))
        R = max(spread * 1.5, rmin, 1e-12)
        U, aU = None, None
        Yu = [[int(round(g.real * SC)), int(round(-g.imag * SC))], [int(round(g.imag * SC)), int(round(g.real * SC))]]
        for it in range(40):
            Rr = int(R * SC)
            aU = (Rr * Rr) // SC
            Dd = dict(k=3, n=1, F=[UTB.rowN2(False, False)], pc=pc, h=h, cR=[cRU], cI=[cIU], V=VU, rR=[Rr], rI=[Rr], Y=Yu)
            okph = all(posT4(r['D'], sh_tree(ePhGK(tg, cRU, cIU, VU, pc, aU), [to_tuple(q) for q in r['Q']]))[0]
                       for r, tg in zip(recs, tags))
            rep.setdefault('utry', []).append([R, bool(okph)])
            if okph:
                okU, worstU, _ = GA.kcheckA(Dd)
                rep['utry'][-1] += [bool(okU), worstU]
                if okU:
                    U = Dd
                    break
            R *= 1.25
        assert U is not None, ('no U radius passes the shifted disc tests + kcheckA', rep.get('utry'))
        rep['U'] = {'W': [W.real, W.imag], 'dW': [[v.real, v.imag] for v in (vS, vR, vT)], 'R': R, 'aU': aU, 'pc': pc, 'h': h,
                    'spread': spread}

    MXB = max(E3.zbound(Fr(0), w1, e1) * E3.zbound(q0, q1, e2) * E3.zbound(t0, t1, 0) for e1, e2 in E3.EXQ)
    LN = 2 ** 20
    LD = int(Fr(LN) / MXB)
    assert LD >= 1 and all(E3.zbound(Fr(0), w1, e1) * E3.zbound(q0, q1, e2) * E3.zbound(t0, t1, 0) * LD <= LN for e1, e2 in E3.EXQ)
    assert sorted(EXQ6) == sorted(E3.EXQ)
    if TIE6:
        _TC[0] = [LN] * 6
        _TC[1] = [int(Fr(LN) / (E3.zbound(Fr(0), w1, e1) * E3.zbound(q0, q1, e2) * E3.zbound(t0, t1, 0))) for e1, e2 in EXQ6]
        assert all(E3.zbound(Fr(0), w1, e1) * E3.zbound(q0, q1, e2) * E3.zbound(t0, t1, 0) * _TC[1][k] <= _TC[0][k]
                   for k, (e1, e2) in enumerate(EXQ6)) and all(d >= 1 for d in _TC[1])
    else:
        _TC[0], _TC[1] = [LN] * 6, [LD] * 6
    rep['tie_consts'] = {'L': list(_TC[0]), 'D': list(_TC[1]), 'bound': [d / l for l, d in zip(_TC[0], _TC[1])], 'tie6': TIE6,
                         'mag2': EM.MAG2}
    if TIE2:
        assert w0 > 0, '--tie2 needs w0 > 0 (reverse side uses 1 / w0^e1)'
        _TC2[0] = [LN] * 6
        _TC2[1] = [int(Fr(LN) / (E3.zbound(w0, w1, -e1) * E3.zbound(q0, q1, -e2) * E3.zbound(t0, t1, 0))) for e1, e2 in EXQ6]
        assert all(E3.zbound(w0, w1, -e1) * E3.zbound(q0, q1, -e2) * E3.zbound(t0, t1, 0) * _TC2[1][k] <= _TC2[0][k]
                   for k, (e1, e2) in enumerate(EXQ6)) and all(d >= 1 for d in _TC2[1])
        rep['tie_consts2'] = {'L2': list(_TC2[0]), 'D2': list(_TC2[1]), 'upper_ratio': [l / d for l, d in zip(_TC2[0], _TC2[1])]}
    KAP = (2 * SC * w1.denominator ** 12) // (w1.numerator ** 12)
    assert Fr(KAP) * w1 ** 12 <= 2 * SC
    badp, how = [], {}
    for i in range(K):
        for j in range(i + 1, K):
            m = pairMv(recs[i]['rect'], recs[j]['rect'], tags[i], tags[j], KAP)
            if m is None:
                badp.append([i, j, recs[i]['key'], recs[j]['key'], recs[i]['idx'], recs[j]['idx']])
            else:
                how[m] = how.get(m, 0) + 1
    rep['pairs'] = how
    rep['bad_pairs'] = badp
    if badp:
        json.dump(rep, open(os.path.join(outdir, 'emit_%s.json' % mod.split('.')[-1]), 'w'), indent=1)
        raise SystemExit('PAIRS FAIL %d (sample %s)' % (len(badp), badp[:5]))
    SK = EM.min_kmask(recs, tags, LN, LD, KAP)
    how = {}
    for i in range(K):
        for j in range(i + 1, K):
            m = pairMv(recs[i]['rect'], recs[j]['rect'], tags[i], tags[j], KAP, SK[tags[i]], SK[tags[j]])
            assert m is not None, ('mask fails pair', i, j)
            how[m] = how.get(m, 0) + 1
    rep['pairs_mask'] = how
    rep['mask'] = {KEYS[x]: sorted(SK[x]) for x in sorted(SK)}
    rep['rect_trees_per_piece'] = 4 * sum(len(SK[x]) for x in tags)
    rep['LN_LD_KAP'] = [LN, LD, KAP]

    def onl(x):
        return '[%s]' % ', '.join('true' if c in SK[x] else 'false' for c in range(7))
    ql = EM.qlean
    # ---- --cubic: exact cubic-centre twin pre-pass over ALL K records (automatic form-S fallback on any failure)
    cub_info = [None] * K
    cub_why = {}
    if CUBIC:
        t0c = time.time()
        ePh_by_tag = {tg: ePhG(e4W(tg), e4CW(tg, D4U, CS4), aU) for tg in range(5)}
        st_ell, st_kill, st_cb, n_alt = 0.0, 0.0, 0.0, 0
        for i in range(K):
            r = recs[i]
            a_ = tags[i]
            spec = spec_of(TR, IT, r['key'])
            D3 = EM.d3_of(r['D'])
            F0 = [WC.KO.tup(t) for t in spec['rows']]
            DC = WC.to_W({'num': '%s/%s' % (r['key'], r['idx']), 'D': D3,
                          'Q': {j: WC.KO.tup(q) for j, q in enumerate(r['Q'])}, 'F0': F0})
            qC = WC.rowq_once(DC, WC.mm_of_C(DC), WC.envC4W)
            ellC = [WC.KO.cdiv(x, WC.SC) for x in qC]
            rad = list(DC['rR']) + list(DC['rI'])
            why = []
            if not all(ellC[a] < rad[a] for a in range(14)):
                why.append('ell')
            kc_use = r['kc']
            kv = WC.killval(DC, WC.KO.tup(spec['kills'][MENU8[kc_use]]), WC.envX4W)
            if not (kv[0] < kv[1]):
                alt_kc = None
                for kname in korder_of(spec, r['key']):
                    if MENU8.index(kname) == kc_use:
                        continue
                    kv2 = WC.killval(DC, WC.KO.tup(spec['kills'][kname]), WC.envX4W)
                    if kv2[0] < kv2[1]:
                        alt_kc, kv = MENU8.index(kname), kv2
                        break
                if alt_kc is not None:
                    kc_use = alt_kc
                    n_alt += 1
                else:
                    why.append('kill')
            if not cubic_nz(DC, WC.KO.tup(spec['ex'])):
                why.append('nz_ex')
            if not cubic_nz(DC, WC.KO.tup(spec['ey'])):
                why.append('nz_ey')
            eL_t = WC.KO.tup(spec['eL']) if 'eL' in spec else EONE
            if not cubic_nz(DC, eL_t):
                why.append('nz_eL')
            dvP, cvP = WC.killval(DC, ePh_by_tag[a_], WC.envX4W)
            if not (dvP < cvP):
                why.append('cPh')
            rr = r['rect']
            sl = WC.slots(DC, [[rr[c][x] for c in range(7)] for x in range(4)])
            for c in sorted(SK[a_]):
                if not sl[c]:
                    why.append('slot%d' % c)
            st_ell = max(st_ell, max(ellC[a] / rad[a] for a in range(14)))
            st_kill = max(st_kill, (kv[0] / kv[1]) if kv[1] > 0 else float('inf'))
            st_cb = max(st_cb, max(DC['cbnd'][a] / rad[a] for a in range(14)))
            if why:
                cub_why[i] = ','.join(why)
                print('CUBIC FALLBACK R%03d %s/%s: %s' % (i, r['key'], r['idx'], cub_why[i]))
            else:
                cub_info[i] = (DC, ellC, kc_use)
        nC_ = sum(1 for x in cub_info if x is not None)
        nS_ = K - nC_
        rep['cubic'] = {'nC': nC_, 'nS': nS_, 'alt_kills': n_alt, 'ell_rad_max': st_ell, 'kill_dev_c_max': st_kill,
                        'cbnd_rad_max': st_cb, 'secs': round(time.time() - t0c, 2), 'fallbacks': cub_why}
        print('cubic twin: C %d / %d, S fallback %d (alt kills %d), ell/rad max %.4f, kill dev/c max %.4f, cbnd/rad max %.2f (%.1f s)'
              % (nC_, K, nS_, n_alt, st_ell, st_kill, st_cb, time.time() - t0c))
        if nS_ and CUBIC_STRICT:
            raise SystemExit('cubic twin failures (--cubic-strict): %s' % cub_why)
    # ---- Lean: UD
    base = os.path.join(outdir, *mod.split('.'))
    os.makedirs(base, exist_ok=True)
    # --canon: the record leaves name NPTL1.CO43E.certO43E and HKD.P43C.ellOK4E_of_ellOK4PPE: import certificate module
    # (it imports HKD.P43C.KTE); the generic-C pieces do not import it themselves
    L = ['import %s' % PIECEMOD, 'import NPTL1.CEEqV1', 'import HKD.P43.Row'] + (['import NPTL1.CertO43EV1'] if CANON else []) + ['', EM.HDR,
         '/-! # %s.UD (npaMMHi1 npamh_emit_v1): the FULL-AFFINE phase-free U tube of the inverted-PNa MM piece -/' % mod, '',
         'namespace %s' % mod, '', 'open HA1.GK L8B.F1.Iv', '',
         'noncomputable def U : HA1.GK.KDataA where', '  k := 3', '  n := 1', '  F := fun _ => NPAMM1.FNR.FUQ',
         '  pc := fun t => (%s : List Int).getD t 0' % EM.ilist(pc), '  h := fun t => (%s : List Int).getD t 0' % EM.ilist(h),
         '  cR := fun j => (%s : List Int).getD j 0' % EM.ilist([cRU]), '  cI := fun j => (%s : List Int).getD j 0' % EM.ilist([cIU]),
         '  V := fun a t => ((%s : List (List Int)).getD a []).getD t 0' % EM.ilist2(VU),
         '  rR := fun j => (%s : List Int).getD j 0' % EM.ilist([U['rR'][0]]),
         '  rI := fun j => (%s : List Int).getD j 0' % EM.ilist([U['rI'][0]]),
         '  Y := fun a c => ((%s : List (List Int)).getD a []).getD c 0' % EM.ilist2(U['Y']), '',
         'theorem U_ok : U.kcheckA = true := by decide +kernel', '', 'noncomputable def aU : Int := %d' % aU, '',
         'end %s' % mod, ''] if not U4 else None
    if U4:
        # --u4: the order-4 u-tube record D4 on csubst (shU cs) FUQ, its cubic centre cs, the canonical leaf and uniqueness
        L = ['import %s' % PIECEMOD, 'import NPTL1.CEEqV1', 'import HKD.P43.Row', 'import NPTL1.CertO43EV1', 'import O3P1.TM4.U4ProvV1'] + (
            ['import HKD.PieceMMRouteACV1'] if CUBIC else []) + [
             '', EM.HDR,
             '/-! # %s.UD (npaMMHi1 npamh_emit_v2 --u4): the ORDER-4 u-tube of the inverted-PNa MM piece (1-unknown record on the '
             'shifted NR U row around a cubic centre) -/' % mod, '',
             'namespace %s' % mod, '', 'open HA1.GK L8B.F1.Iv', '',
             'def csL : List NPAMMF1.CU4.Mono := [%s]' % ', '.join('⟨%d, %d, %d, %d, %d⟩' % m for m in CS4),
             'def cs : List NPAMMF1.CU4.Mono := csL', '',
             'theorem hcs : NPAMMF1.CU4.csOK cs = true := by decide', '',
             'def u4pcL : List Int := %s' % EM.ilist(D4U['pc']), 'def u4hL : List Int := %s' % EM.ilist(D4U['h']),
             'def u4VL : List (List Int) := %s' % EM.ilist2(D4U['V']), 'def u4YL : List (List Int) := %s' % EM.ilist2(D4U['Y']),
             'def u4Y1L : List (List (List Int)) := %s' % EM.ilist3(D4U['Y1']), '',
             'def D4 : HA1.GK.TM2.KDataT :=', '  { k := 3, n := 1, F := fun _ => CHTail.GK.csubst (NPAMMF1.CU4.shU cs) NPAMM1.FNR.FUQ,',
             '    pc := fun t => u4pcL.getD t 0, h := fun t => u4hL.getD t 0,',
             '    cR := fun j => (%s : List Int).getD j 0, cI := fun j => (%s : List Int).getD j 0,' % (
                 EM.ilist(D4U['cR']), EM.ilist(D4U['cI'])),
             '    V := fun a t => (u4VL.getD a []).getD t 0,',
             '    rR := fun j => (%s : List Int).getD j 0, rI := fun j => (%s : List Int).getD j 0,' % (
                 EM.ilist(D4U['rR']), EM.ilist(D4U['rI'])),
             '    Y := fun a c => (u4YL.getD a []).getD c 0,',
             '    Y1 := fun t a c => ((u4Y1L.getD t []).getD a []).getD c 0 }', '',
             'def ellL : List Int := %s' % EM.ilist(ELL4), 'def ell : Nat → Int := fun a => ellL.getD a 0', '',
             'theorem hok : HKD.P43C.ellOK4PPE D4 ell = true := by decide +kernel', '',
             'theorem hUq : ∀ q : Nat → ℝ, HA1.GK.qOK D4.k D4.h q → ∀ w1 w2 : ℂ,',
             '    D4.toKDataA.inX q 0 (w1 - NPAMMF1.CU4.PcVal D4.pc cs q) → D4.toKDataA.inX q 0 (w2 - NPAMMF1.CU4.PcVal D4.pc cs q) →',
             '    NPAMM1.FNR.FUQ.eval (D4.toKDataA.envR q (fun _ => w1)) = 0 →',
             '    NPAMM1.FNR.FUQ.eval (D4.toKDataA.envR q (fun _ => w2)) = 0 → w1 = w2 :=',
             '  O3P1.TM4.U4.uuniq_of_ellOK4PPE D4 ell hok rfl NPAMM1.FNR.FUQ (NPAMMF1.CU4.PcVal D4.pc cs)',
             '    (NPAMMF1.CU4.hsub_U4 D4 cs NPAMM1.FNR.FUQ rfl rfl rfl)', '',
             'noncomputable def aU : Int := %d' % aU, ''] + (
             ['theorem haU : (0 : Int) ≤ aU := by decide',
              'theorem hrRU : aU * SC ≤ D4.toKDataA.rR 0 * D4.toKDataA.rR 0 := by decide +kernel',
              'theorem hrIU : aU * SC ≤ D4.toKDataA.rI 0 * D4.toKDataA.rI 0 := by decide +kernel',
              'theorem hR0U : 0 ≤ D4.toKDataA.rR 0 := by decide +kernel',
              'theorem hI0U : 0 ≤ D4.toKDataA.rI 0 := by decide +kernel', ''] if CUBIC else []) + [
             'end %s' % mod, '']
    open(os.path.join(base, 'UD.lean'), 'w').write('\n'.join(L).replace('\ndef ', '\nnoncomputable def '))
    # ---- Lean: record batches
    nb = (K + batch - 1) // batch
    for b in range(nb):
        L = ['import %s.UD' % mod, '', EM.HDR,
             '/-! # %s.B%d (npaMMHi1 npamh_emit_v1): records %d .. %d (key 0 = PNa with x, y inverted; order-4 checks on %s; '
             'rectangle slots %s) -/' % (mod, b, b * batch, min(K, (b + 1) * batch) - 1, CERT, rep['mask']), '']
        for i in range(b * batch, min(K, (b + 1) * batch)):
            r = recs[i]
            a_ = tags[i]
            spec = spec_of(TR, IT, r['key'])
            rows = spec['rows']
            rr = r['rect']
            if CUBIC and cub_info[i] is not None:
                DC, ellC, kc = cub_info[i]
                kill = spec['kills'][MENU8[kc]]
                WL_s = EM.ilist3([[[DC['W'][a][(s, t)] if s <= t else 0 for t in range(3)] for s in range(3)] for a in range(14)])
                C3L_s = '[' + ', '.join(
                    EM.ilist3([[[DC['C3'][a].get((u, s, t), 0) if u <= s <= t else 0 for t in range(3)] for s in range(3)] for u in range(3)])
                    for a in range(14)) + ']'
                L += ['namespace %s.R%03d' % (mod, i), '', 'open HA1.GK CHTail.GK %s' % mod, '', 'noncomputable section', '',
                      'abbrev kfR := %s ⟨%d, by decide⟩' % (KF, a_), '',
                      'def pcL : List Int := %s' % EM.ilist(DC['pc']), 'def hL : List Int := %s' % EM.ilist(DC['h']),
                      'def cRL : List Int := %s' % EM.ilist(DC['cR']), 'def cIL : List Int := %s' % EM.ilist(DC['cI']),
                      'def VL : List (List Int) := %s' % EM.ilist2(DC['V']), 'def rRL : List Int := %s' % EM.ilist(DC['rR']),
                      'def rIL : List Int := %s' % EM.ilist(DC['rI']), 'def YL : List (List Int) := %s' % EM.ilist2(DC['Y']),
                      'def Y1L : List (List (List Int)) := %s' % EM.ilist3(DC['Y1']),
                      'def WL : List (List (List Int)) := %s' % WL_s,
                      'def C3L : List (List (List (List Int))) := %s' % C3L_s, '',
                      'def FL : List CE := [%s]' % ',\n  '.join(EM.ce_lean(t) for t in rows), '',
                      'def D : O3P1.TM4.KDataTC :=', '  { k := 3, n := 7, F := fun r => FL.getD r (CE.cst 0 0),',
                      '    pc := fun t => pcL.getD t 0, h := fun t => hL.getD t 0,',
                      '    cR := fun j => cRL.getD j 0, cI := fun j => cIL.getD j 0,', '    V := fun a t => (VL.getD a []).getD t 0,',
                      '    rR := fun j => rRL.getD j 0, rI := fun j => rIL.getD j 0,', '    Y := fun a c => (YL.getD a []).getD c 0,',
                      '    Y1 := fun t a c => ((Y1L.getD t []).getD a []).getD c 0,',
                      '    W := fun a s t => ((WL.getD a []).getD s []).getD t 0,',
                      '    C3 := fun a u s t => (((C3L.getD a []).getD u []).getD s []).getD t 0 }', '',
                      'def ellL : List Int := %s' % EM.ilist(ellC), 'def ell : Nat → Int := fun a => ellL.getD a 0', '',
                      'def rlL : List Int := %s' % EM.ilist([x[0] for x in rr]), 'def rhL : List Int := %s' % EM.ilist([x[1] for x in rr]),
                      'def ilL : List Int := %s' % EM.ilist([x[2] for x in rr]), 'def ihL : List Int := %s' % EM.ilist([x[3] for x in rr]),
                      'def onL : List Bool := %s' % onl(a_),
                      'def R : NPTL1.PT2.RectZ :=', '  ⟨fun c => onL.getD c false, fun c => rlL.getD c 0, fun c => rhL.getD c 0,',
                      '   fun c => ilL.getD c 0, fun c => ihL.getD c 0⟩', '', 'def KILL : CE := %s' % EM.ce_lean(kill), '',
                      'theorem kfR_k : kfR.k = 3 := rfl', 'theorem kfR_n : kfR.kd.n = 7 := rfl', '',
                      'theorem cok : ∃ e : Nat → Int, O3P1.TM4.KDataTC.ellOK4EC D e = true :=',
                      '  ⟨ell, HKD.KTC.ellOK4EC_of_ellOK4PPEC D ell (by decide +kernel)⟩', '',
                      'theorem cT3 : D.k = 3 := rfl', '',
                      'theorem cTs : HRA1.RA.shapeOK D.toKDataT.toKDataA 3 D.pc D.h = true := by', '  decide +kernel', '',
                      'theorem cTn : D.n = kfR.kd.n := by', '  rw [kfR_n]', '  rfl', '',
                      'theorem cTF : ∀ r < D.n, D.F r = kfR.F r :=',
                      '  NPTL1.CEQ.rows_eq_of_all 7 (fun r => D.F r) (fun r => kfR.F r) (by decide +kernel)', '',
                      'theorem cnz : HKD.T43KC.nzT43C D kfR.ex = true ∧ HKD.T43KC.nzT43C D kfR.ey = true :=',
                      '  ⟨by decide +kernel, by decide +kernel⟩', '',
                      'theorem cnzL : HKD.T43KC.nzT43C D kfR.eL = true := by', '  decide +kernel', '',
                      'theorem killEq : kfR.kill %d = KILL :=' % kc,
                      '  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)', '',
                      'theorem kpos : HKD.T43KC.posT43C D KILL = true := by', '  decide +kernel', '',
                      'theorem cP : HKD.T43KC.posT43C D (kfR.kill %d) = true := by' % kc,
                      '  rw [killEq]', '  exact kpos', '',
                      'theorem ok : HKD.PTC.RecOK4C kfR D.pc D.h %d D :=' % kc,
                      '  ⟨cok, kfR_k, cT3, cTs, cTn, cTF, cnz, cnzL, cP⟩', '',
                      'theorem cPh : HKD.T43KC.posT43C D',
                      '    (NPAMMF1.UFV.ePhG (NPAMH1.UFN4.eW4K ⟨%d, by decide⟩) (NPAMH1.UFN4.eCW4K D4.toKDataA cs ⟨%d, by decide⟩) aU) = true := by' % (a_, a_),
                      '  decide +kernel', '',
                      'theorem rect : HKD.PTC.rectOKC D kfR.kd.n R = true := by', '  decide +kernel', '',
                      'theorem qT : NPTL1.PT.qchkK 3 D.pc D.h (NPAMMW1.FNR4.LKQ %s %s %s %s %s %s ⟨%d, by decide⟩)' % (
                          ql(w0), ql(w1), ql(q0), ql(q1), ql(t0), ql(t1), a_),
                      '    (NPAMMW1.FNR4.HKQ %s %s %s %s %s ⟨%d, by decide⟩) = true := by' % (ql(w1), ql(q0), ql(q1), ql(t0), ql(t1), a_),
                      '  decide +kernel', '', 'end', '', 'end %s.R%03d' % (mod, i), '']
                continue
            D = EM.d3_of(r['D'])
            kc = r['kc']
            kill = spec['kills'][MENU8[kc]]
            L += ['namespace %s.R%03d' % (mod, i), '', 'open HA1.GK CHTail.GK %s' % mod, '', 'noncomputable section', '',
                  'abbrev kfR := %s ⟨%d, by decide⟩' % (KF, a_), '']
            for j, q in enumerate(r['Q']):
                L.append('def Q%d : CE := %s' % (j, EM.ce_lean(q)))
            L += ['def QL : List CE := [Q0, Q1, Q2, Q3, Q4, Q5, Q6]', 'def Qs : Nat → CE := fun j => QL.getD j (CE.cst 0 0)', '',
                  'def pcL : List Int := %s' % EM.ilist(D['pc']), 'def hL : List Int := %s' % EM.ilist(D['h']),
                  'def cRL : List Int := %s' % EM.ilist(D['cR']), 'def cIL : List Int := %s' % EM.ilist(D['cI']),
                  'def VL : List (List Int) := %s' % EM.ilist2(D['V']), 'def rRL : List Int := %s' % EM.ilist(D['rR']),
                  'def rIL : List Int := %s' % EM.ilist(D['rI']), 'def YL : List (List Int) := %s' % EM.ilist2(D['Y']),
                  'def Y1L : List (List (List Int)) := %s' % EM.ilist3(D['Y1']), '',
                  'def FL : List CE := [%s]' % ',\n  '.join(EM.ce_lean_sh(to_tuple(t)) for t in rows), '',
                  'def D : HA1.GK.TM2.KDataT :=', '  { k := 3, n := 7, F := fun r => FL.getD r (CE.cst 0 0),',
                  '    pc := fun t => pcL.getD t 0, h := fun t => hL.getD t 0,',
                  '    cR := fun j => cRL.getD j 0, cI := fun j => cIL.getD j 0,', '    V := fun a t => (VL.getD a []).getD t 0,',
                  '    rR := fun j => rRL.getD j 0, rI := fun j => rIL.getD j 0,', '    Y := fun a c => (YL.getD a []).getD c 0,',
                  '    Y1 := fun t a c => ((Y1L.getD t []).getD a []).getD c 0 }', '',
                  'def ellL : List Int := %s' % EM.ilist(r['ell']), 'def ell : Nat → Int := fun a => ellL.getD a 0', '',
                  'def rlL : List Int := %s' % EM.ilist([x[0] for x in rr]), 'def rhL : List Int := %s' % EM.ilist([x[1] for x in rr]),
                  'def ilL : List Int := %s' % EM.ilist([x[2] for x in rr]), 'def ihL : List Int := %s' % EM.ilist([x[3] for x in rr]),
                  'def onL : List Bool := %s' % onl(a_),
                  'def R : NPTL1.PT2.RectZ :=', '  ⟨fun c => onL.getD c false, fun c => rlL.getD c 0, fun c => rhL.getD c 0,',
                  '   fun c => ilL.getD c 0, fun c => ihL.getD c 0⟩', '', 'def KILL : CE := %s' % EM.ce_lean_sh(to_tuple(kill)), '',
                  'theorem kfR_k : kfR.k = 3 := rfl', 'theorem kfR_n : kfR.kd.n = 7 := rfl', '',
                  'theorem cok : ∃ e : Nat → Int, %s.ok D e = true := by' % CERT,
                  '  refine ⟨ell, ?_⟩', '  rw [%s_ok]' % CERT, '  exact %s D ell (by decide +kernel)' % ELLPP, '',
                  'theorem ckR : kfR.k ≤ 3 := le_of_eq kfR_k', '',
                  'theorem cTs : HRA1.RA.shapeOK D.toKDataA 3 D.pc D.h = true := by', '  decide +kernel', '',
                  'theorem cTn : D.n = kfR.kd.n := by', '  rw [kfR_n]', '  rfl', '',
                  'theorem cTF : ∀ r < D.n, D.F r = csubst (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs) (kfR.F r) :=',
                  '  NPTL1.CEQ.rows_eq_of_all 7 (fun r => D.F r) (fun r => csubst (NPTL1.PT2.shF 3 7 3 Qs) (kfR.F r)) (by decide +kernel)', '',
                  'theorem cnz : %s.nz D (csubst (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs) kfR.ex) = true ∧' % CERT,
                  '    %s.nz D (csubst (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs) kfR.ey) = true :=' % CERT,
                  '  ⟨by decide +kernel, by decide +kernel⟩', '',
                  'theorem cnzL : %s.nz D (csubst (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs) kfR.eL) = true := by' % CERT,
                  '  decide +kernel', '',
                  'theorem killEq : csubst (NPTL1.PT2.shF 3 7 3 Qs) (kfR.kill %d) = KILL :=' % kc,
                  '  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)', '',
                  'theorem kpos : %s D KILL = true := by' % POS, '  decide +kernel', '',
                  'theorem cP : %s.pos D (csubst (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs) (kfR.kill %d)) = true := by' % (CERT, kc),
                  '  rw [%s_pos, kfR_k, kfR_n, killEq]' % CERT, '  exact kpos', '',
                  'theorem ok : NPTL1.PT2.RecOK4 %s kfR 3 Qs D.pc D.h %d D :=' % (CERT, kc),
                  '  ⟨cok, ckR, cTs, cTn, cTF, cnz, cnzL, cP⟩', '',
                  'theorem cPh : %s.pos D (csubst (NPTL1.PT2.shF 3 7 3 Qs)' % CERT,
                  ('    (NPAMMF1.UFV.ePhG (NPAMH1.UFN4.eW4K ⟨%d, by decide⟩) (NPAMH1.UFN4.eCW4K D4.toKDataA cs ⟨%d, by decide⟩) aU)) = true := by'
                   % (a_, a_) if U4 else
                   '    (NPAMMF1.UFV.ePhG (%s.eWK ⟨%d, by decide⟩) (%s.eCWK U ⟨%d, by decide⟩) aU)) = true := by' % (EWKNS, a_, EWKNS, a_)),
                  '  decide +kernel', '',
                  ('theorem rect : HKD.RectP2.rectOK2 D (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs) kfR.k kfR.kd.n R = true := by' if RECT2
                   else 'theorem rect : NPTL1.PT2.rectOK %s D (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs) kfR.k kfR.kd.n R = true := by' % CERT),
                  '  decide +kernel', '',
                  'theorem qT : NPTL1.PT.qchkK 3 D.pc D.h (NPAMMW1.FNR4.LKQ %s %s %s %s %s %s ⟨%d, by decide⟩)' % (
                      ql(w0), ql(w1), ql(q0), ql(q1), ql(t0), ql(t1), a_),
                  '    (NPAMMW1.FNR4.HKQ %s %s %s %s %s ⟨%d, by decide⟩) = true := by' % (ql(w1), ql(q0), ql(q1), ql(t0), ql(t1), a_),
                  '  decide +kernel', '', 'end', '', 'end %s.R%03d' % (mod, i), '']
        txt = '\n'.join(L).replace('\ndef ', '\nnoncomputable def ')
        open(os.path.join(base, 'B%d.lean' % b), 'w').write(txt)
    # ---- Lean: the piece
    box6 = tuple(ql(x) for x in (w0, w1, q0, q1, t0, t1))
    if CUBIC:
        kc_used = [(cub_info[i][2] if cub_info[i] is not None else recs[i]['kc']) for i in range(K)]
        L = ['\n'.join('import %s.B%d' % (mod, b) for b in range(nb)), '', EM.HDR,
             '/-! # %s.Piece (hpAL2r1e1 npamh_emit_v5c --cubic): mixed-form MM NR piece (%d cubic + %d shifted records) over '
             'w [%s, %s], q [%s, %s], t [%s, %s] on HKD.PieceMMRouteACV1 (definitionally identical PieceC to NPAMH1.PieceNRI2T5RU4V3). -/'
             % (mod, rep['cubic']['nC'], rep['cubic']['nS'], w0, w1, q0, q1, t0, t1), '',
             'namespace %s' % mod, '', 'open HA1.GK L8B.F1.Iv HA1.GK.TM2 HRA1.RA NPAL1.RAG NPAMM1.FNR', '', 'noncomputable section', '',
             'def RL : List NPTL1.PT2.RectZ := [%s]' % ', '.join('R%03d.R' % i for i in range(K)),
             'def tagL : List (Fin 5) := [%s]' % ', '.join(str(t) for t in tags),
             'def kcL : List Nat := [%s]' % ', '.join(str(k_) for k_ in kc_used),
             'def cenTL : List (Nat → Int) := [%s]' % ', '.join('R%03d.D.pc' % i for i in range(K)),
             'def widTL : List (Nat → Int) := [%s]' % ', '.join('R%03d.D.h' % i for i in range(K)),
             'def R : Fin %d → NPTL1.PT2.RectZ := fun i => RL.getD i.val R000.R' % K,
             'def tag : Fin %d → Fin 5 := fun i => tagL.getD i.val 0' % K,
             'def kc : Fin %d → Nat := fun i => kcL.getD i.val 0' % K,
             'def cenT : Fin %d → Nat → Int := fun i => cenTL.getD i.val R000.D.pc' % K,
             'def widT : Fin %d → Nat → Int := fun i => widTL.getD i.val R000.D.h' % K, '']
        for i in range(K):
            a_ = tags[i]
            if cub_info[i] is not None:
                L.append('def memI%03d : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R%03d.D.toKDataT.toKDataA R%03d.D.pc (%s ⟨%d, by decide⟩).k (%s ⟨%d, by decide⟩).par (HKD.PTC.QsC R%03d.D R%03d.D.pc) P z'
                         % (i, i, i, KF, a_, KF, a_, i, i))
            else:
                L.append('def memI%03d : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R%03d.D.toKDataA R%03d.D.pc (%s ⟨%d, by decide⟩).k (%s ⟨%d, by decide⟩).par R%03d.Qs P z'
                         % (i, i, i, KF, a_, KF, a_, i))
        L += ['def memL : List ((Nat → ℝ) → (Nat → ℂ) → Prop) := [%s]' % ', '.join('memI%03d' % i for i in range(K)),
              'def mem : Fin %d → (Nat → ℝ) → (Nat → ℂ) → Prop := fun i => memL.getD i.val memI000' % K, '',
              'abbrev inBox := inBoxQ2 %s %s %s %s %s %s' % box6,
              'theorem hB : boxOK2 %s %s %s %s %s %s = true := by decide +kernel' % box6,
              'theorem hbaseB : ∀ P, inBox P → baseQ P := fun P hP => baseQ_of_box (box2_facts hB).1 P hP.1', '',
              'theorem hqTAll : ∀ i : Fin %d, NPTL1.PT.qchkK 3 (cenT i) (widT i)' % K,
              '    (NPAMMW1.FNR4.LKQ %s %s %s %s %s %s (tag i))' % box6,
              '    (NPAMMW1.FNR4.HKQ %s %s %s %s %s (tag i)) = true :=' % box6[1:],
              '  fun i => match i with']
        L += ['  | ⟨%d, _⟩ => R%03d.qT' % (i, i) for i in range(K)]
        L += ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % K, '',
              'theorem hqT\' : ∀ P, inBox P → ∀ i : Fin %d,' % K,
              '    qOK 3 (widT i) (HRA1.RA.qOf (cenT i) (NPTL1.PT2.parR (%s (tag i)).k (%s (tag i)).par) P) := by' % (KF, KF),
              '  intro P hP i',
              '  rw [NPAMH1.FQI2.kfQI2_k (tag i), NPAMH1.FQI2.kfQI2_par (tag i)]',
              '  exact NPTL1.PT.qOK_of_qchkK 3 (cenT i) (widT i) (NPTL1.PT2.parR 3 (kfQK2 (tag i)).par) P _ _ (hqTAll i)',
              '    (NPAMMW1.FNR43.boundsKQ3 hB (tag i) P hP)', '',
              'theorem semAll : ∀ i : Fin %d, HKD.PTM.RecSem inBox (%s (tag i)) (kc i) (mem i) :=' % (K, KF),
              '  fun i => match i with']
        for i in range(K):
            if cub_info[i] is not None:
                L.append('  | ⟨%d, _⟩ => HKD.PTM.RecSem_of_RecOK4C R%03d.ok inBox (fun P hP => hqT\' P hP ⟨%d, by decide⟩)' % (i, i, i))
            else:
                L.append('  | ⟨%d, _⟩ => HKD.PTM.RecSem_of_RecOK4 %s R%03d.ok inBox (fun P hP => hqT\' P hP ⟨%d, by decide⟩)' % (i, CERT, i, i))
        L += ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % K, '',
              'theorem hinAll : ∀ i : Fin %d, HKD.PMMA.HinU4Fact inBox D4.toKDataA cs (tag i) (mem i) :=' % K,
              '  fun i => match i with']
        for i in range(K):
            a_ = tags[i]
            if cub_info[i] is not None:
                L.append('  | ⟨%d, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨%d, by decide⟩ R%03d.D R%03d.D.pc R%03d.D.h %d R%03d.ok R%03d.cPh inBox hbaseB (fun P hP => hqT\' P hP ⟨%d, by decide⟩)'
                         % (i, a_, i, i, i, kc_used[i], i, i, i))
            else:
                L.append('  | ⟨%d, _⟩ => HKD.PMMA.HinU4Fact_of_S %s D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨%d, by decide⟩ R%03d.D R%03d.Qs R%03d.D.pc R%03d.D.h %d R%03d.ok R%03d.cPh inBox hbaseB (fun P hP => hqT\' P hP ⟨%d, by decide⟩)'
                         % (i, CERT, a_, i, i, i, i, kc_used[i], i, i, i))
        L += ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % K, '',
              'theorem hRAll : ∀ i : Fin %d, HKD.PTM.RectFact inBox (%s (tag i)) (mem i) (R i) :=' % (K, KF),
              '  fun i => match i with']
        for i in range(K):
            if cub_info[i] is not None:
                L.append('  | ⟨%d, _⟩ => HKD.PTM.RectFact_of_rectOKC R%03d.ok inBox (fun P hP => hqT\' P hP ⟨%d, by decide⟩) R%03d.R R%03d.rect' % (i, i, i, i, i))
            else:
                L.append('  | ⟨%d, _⟩ => HKD.PTM.RectFact_of_rectOK2 %s R%03d.ok inBox (fun P hP => hqT\' P hP ⟨%d, by decide⟩) R%03d.R R%03d.rect' % (i, CERT, i, i, i, i))
        IJ = '(tagL.getD i 0) (tagL.getD j 0)'
        TIEXS = '(NPAMH1.TQ6.tieQ6 Lf Df %s) (NPAMH1.TQ6R.tieQ6r L2f D2f %s) (NPAMH1.CXQ2.crossQL %s) (NPAMH1.CXQ3.ySignQ %s)' % (IJ, IJ, IJ, IJ)
        L += ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % K, '',
              'def LNL : List Int := %s' % EM.ilist(_TC[0]), 'def LDL : List Int := %s' % EM.ilist(_TC[1]),
              'def Lf : Nat → Int := fun k => LNL.getD k 0', 'def Df : Nat → Int := fun k => LDL.getD k 0',
              'def LN2L : List Int := %s' % EM.ilist(_TC2[0]), 'def LD2L : List Int := %s' % EM.ilist(_TC2[1]),
              'def L2f : Nat → Int := fun k => LN2L.getD k 0', 'def D2f : Nat → Int := fun k => LD2L.getD k 0', '',
              'def check (i j : Nat) : Bool :=',
              '  %s (RL.getD i R000.R) (RL.getD j R000.R) (decide (tagL.getD i 0 = tagL.getD j 0))' % PAIRFN,
              '    (commQ (tagL.getD i 0) (tagL.getD j 0)) (%s (tagL.getD j 0)).sg (%s (tagL.getD j 0)).kd.n' % (KF, KF),
              '    %s (tieAQ %d (tagL.getD i 0) (tagL.getD j 0))' % (TIEXS, KAP), '',
              'theorem pairsOK : pairsB %d check = true := by decide +kernel' % K, '',
              '/-- **the mixed-form cubic-centre MM NR piece** -/',
              'def piece : RGK1.D3G.PieceC (CHTail.LC.LeadCoreS 1) :=',
              '  HKD.PMMA.pieceNR5kT43I2t5RU4YM %s %s %s %s %s %s hB (by norm_num)' % box6,
              '    D4 cs hcs rfl rfl hUq (by decide +kernel)',
              '    Lf Df (by decide +kernel) (by decide +kernel) L2f D2f (by decide +kernel) (by decide +kernel)',
              '    %d (by decide +kernel) %d tag kc mem semAll hinAll R hRAll' % (KAP, K),
              '    (fun i j h => pairs_of_pairsB %d check pairsOK i j h) (by norm_num)' % K, '',
              'end', '', 'end %s' % mod, '', '#print axioms %s.piece' % mod, '']
        txt = '\n'.join(L).replace('\ndef ', '\nnoncomputable def ')
        open(os.path.join(base, 'Piece.lean'), 'w').write(txt)
        rep['modules'] = ['%s.UD' % mod] + ['%s.B%d' % (mod, b) for b in range(nb)] + ['%s.Piece' % mod]
        json.dump(rep, open(os.path.join(outdir, 'emit_%s.json' % mod.split('.')[-1]), 'w'), indent=1)
        print('EMITTED %s (CUBIC %d C + %d S): K %d U R %.3g (spread %.3g) aU %d pairs %s mask %s modules %s' % (
            mod, rep['cubic']['nC'], rep['cubic']['nS'], K, R, spread, aU, how, rep['mask'], rep['modules']))
        return
    L = ['\n'.join('import %s.B%d' % (mod, b) for b in range(nb)), '', EM.HDR,
         '/-! # %s.Piece (npaMMHi1 npamh_emit_v1): the MM NR piece with the x / y inverted PNa key over w [%s, %s], q [%s, %s], '
         't [%s, %s] -/' % (mod, w0, w1, q0, q1, t0, t1), '',
         'namespace %s' % mod, '', 'open HA1.GK L8B.F1.Iv HA1.GK.TM2 HRA1.RA NPAL1.RAG NPAMM1.FNR', '', 'noncomputable section', '',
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
         'theorem okAll : ∀ i : Fin %d, NPTL1.PT2.RecOK4 %s (%s (tag i)) 3 (Qs i) (cenT i) (widT i) (kc i) (T i) :=' % (K, CERT, KF),
         '  fun i => match i with']
    L += ['  | ⟨%d, _⟩ => R%03d.ok' % (i, i) for i in range(K)]
    L += ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % K, '',
          'theorem cPhAll : ∀ i : Fin %d, %s.pos (T i) (CHTail.GK.csubst (NPTL1.PT2.shF 3 7 3 (Qs i))' % (K, CERT),
          ('    (NPAMMF1.UFV.ePhG (NPAMH1.UFN4.eW4K (tag i)) (NPAMH1.UFN4.eCW4K D4.toKDataA cs (tag i)) aU)) = true :=' if U4 else
           '    (NPAMMF1.UFV.ePhG (%s.eWK (tag i)) (%s.eCWK U (tag i)) aU)) = true :=' % (EWKNS, EWKNS)), '  fun i => match i with']
    L += ['  | ⟨%d, _⟩ => R%03d.cPh' % (i, i) for i in range(K)]
    L += ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % K, '',
          ('theorem cRAll : ∀ i : Fin %d, HKD.RectP2.rectOK2 (T i)' % K if RECT2
           else 'theorem cRAll : ∀ i : Fin %d, NPTL1.PT2.rectOK %s (T i)' % (K, CERT)),
          '    (NPTL1.PT2.shF (%s (tag i)).k (%s (tag i)).kd.n 3 (Qs i)) (%s (tag i)).k (%s (tag i)).kd.n (R i) = true :=' % (KF, KF, KF, KF),
          '  fun i => match i with']
    L += ['  | ⟨%d, _⟩ => R%03d.rect' % (i, i) for i in range(K)]
    L += ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % K, '',
          'theorem hqTAll : ∀ i : Fin %d, NPTL1.PT.qchkK 3 (cenT i) (widT i)' % K,
          '    (NPAMMW1.FNR4.LKQ %s %s %s %s %s %s (tag i))' % box6,
          '    (NPAMMW1.FNR4.HKQ %s %s %s %s %s (tag i)) = true :=' % box6[1:],
          '  fun i => match i with']
    L += ['  | ⟨%d, _⟩ => R%03d.qT' % (i, i) for i in range(K)]
    IJ = '(tagL.getD i 0) (tagL.getD j 0)'
    if TIE6:
        TIEXS = '(NPAMH1.TQ6.tieQ6 Lf Df %s)' % IJ
        CARGS = 'Lf Df (by decide +kernel)'
        L += ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % K, '',
              'def LNL : List Int := %s' % EM.ilist(_TC[0]), 'def LDL : List Int := %s' % EM.ilist(_TC[1]),
              'def Lf : Nat → Int := fun k => LNL.getD k 0', 'def Df : Nat → Int := fun k => LDL.getD k 0']
        if TIE2:
            # --tie2: the reverse side; argument order of pieceNR5kT43I2t3: .. L D hD hBt L2 D2 hD2 hBt2 kap ..
            TIEXS += ' (NPAMH1.TQ6R.tieQ6r L2f D2f %s)' % IJ
            CARGS += ' (by decide +kernel) L2f D2f (by decide +kernel)'
            L += ['def LN2L : List Int := %s' % EM.ilist(_TC2[0]), 'def LD2L : List Int := %s' % EM.ilist(_TC2[1]),
                  'def L2f : Nat → Int := fun k => LN2L.getD k 0', 'def D2f : Nat → Int := fun k => LD2L.getD k 0']
            if CROSS:
                # --cross: pairM5's collinearity slot table comes right after the reverse tie (same piece arguments as t3)
                TIEXS += (' (NPAMH1.CXQ2.crossQL %s)' if CROSSL else ' (NPAMH1.CXQ.crossQ %s)') % IJ
                if YSIGN:
                    TIEXS += ' (NPAMH1.CXQ3.ySignQ %s)' % IJ
    else:
        TIEXS, CARGS = '(tieQ %d %d %s)' % (LN, LD, IJ), '%d %d (by decide)' % (LN, LD)
        L += ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % K]
    L += ['',
          'def check (i j : Nat) : Bool :=',
          '  %s (RL.getD i R000.R) (RL.getD j R000.R) (decide (tagL.getD i 0 = tagL.getD j 0))' % PAIRFN,
          '    (commQ (tagL.getD i 0) (tagL.getD j 0)) (%s (tagL.getD j 0)).sg (%s (tagL.getD j 0)).kd.n' % (KF, KF),
          '    %s (tieAQ %d (tagL.getD i 0) (tagL.getD j 0))' % (TIEXS, KAP), '',
          'theorem pairsOK : pairsB %d check = true := by decide +kernel' % K, '',
          '/-- **the MM NR piece with the x / y inverted PNa key** -/',
          'def piece : RGK1.D3G.PieceC (CHTail.LC.LeadCoreS 1) :=',
          '  %s %s %s %s %s %s %s (by decide +kernel)%s' % ((PIECEFN + (' ' + CERT if CANON else ''),) + box6 +
                                                             (' (by norm_num)' if TIE2 else '',)),
          # no hV in the I2 pieces (full-affine U), so after hUk come only hrR hrI hR0 hI0
          ('    D4 cs hcs rfl rfl hUq (by decide +kernel) aU (by decide)' if U4 else
           '    U (by decide +kernel) U_ok (by decide +kernel) rfl rfl aU (by decide) rfl'),
          '    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) %s' % CARGS,
          '    (by decide +kernel) %d (by decide +kernel) %d tag kc T Qs cenT widT hqTAll okAll cPhAll R cRAll' % (KAP, K),
          '    (fun i j h => pairs_of_pairsB %d check pairsOK i j h) (by norm_num)' % K, '',
          'end', '', 'end %s' % mod, '', '#print axioms %s.piece' % mod, '']
    txt = '\n'.join(L).replace('\ndef ', '\nnoncomputable def ')
    open(os.path.join(base, 'Piece.lean'), 'w').write(txt)
    rep['modules'] = ['%s.UD' % mod] + ['%s.B%d' % (mod, b) for b in range(nb)] + ['%s.Piece' % mod]
    json.dump(rep, open(os.path.join(outdir, 'emit_%s.json' % mod.split('.')[-1]), 'w'), indent=1)
    print('EMITTED %s: K %d U R %.3g (spread %.3g) aU %d pairs %s mask %s modules %s' % (
        mod, K, R, spread, aU, how, rep['mask'], rep['modules']))


def mode_pairdiag(a):
    """pairdiag EMIT.json RECS.jsonl...: for the failing pairs of an emit report, the magnitude-tie numbers (tieQ slots c, c' of the
    key pair): ratio_L1 = maxabsR(A, c) / minabsR(B, c') (pairM, needs < LD / LN) and ratio_sq = sqrt(maxabs2R / minabs2R) (pairM2),
    plus the centre ratio |z_c(A)| / |z_c'(B)| of the records (the true separation the tie has to show)"""
    rep = json.load(open(a[0]))
    recs = []
    for f in a[1:]:
        for l in open(f):
            if l.strip():
                recs.append(json.loads(l))
    recs.sort(key=lambda r: (KEYS.index(r['key']), r['idx']))
    LN, LD = 2 ** 20, None
    w1 = Fr(rep['box'][1])
    q0, q1, t0, t1 = [Fr(x) for x in rep['box'][2:6]]
    MXB = max(E3.zbound(Fr(0), w1, e1) * E3.zbound(q0, q1, e2) * E3.zbound(t0, t1, 0) for e1, e2 in E3.EXQ)
    LD = int(Fr(LN) / MXB)
    bound = LD / LN
    out = {}
    for i, j, ka, kb, ia, ib in rep['bad_pairs']:
        a_, b_ = KEYS.index(ka), KEYS.index(kb)
        t = E3.tieQ(a_, b_)
        if t is None:
            out.setdefault((ka, kb, 'no tie'), []).append(0.0)
            continue
        c, c2, rev = t
        RA, RB = recs[i]['rect'], recs[j]['rect']
        DA, DB = recs[i]['D'], recs[j]['D']
        if rev:
            RA, RB, c, c2, DA, DB = RB, RA, c2, c, DB, DA
        mn = EM.minabsR(RB, c2)
        mn2 = EM.minabs2R(RB, c2)
        r1 = EM.maxabsR(RA, c) / mn if mn > 0 else float('inf')
        r2 = (EM.maxabs2R(RA, c) / mn2) ** 0.5 if mn2 > 0 else float('inf')
        rc = abs(complex(DA['cR'][c], DA['cI'][c])) / max(abs(complex(DB['cR'][c2], DB['cI'][c2])), 1)
        relA = ((RA[c][1] - RA[c][0]) + (RA[c][3] - RA[c][2])) / 2 / max(abs(complex(DA['cR'][c], DA['cI'][c])), 1)
        relB = ((RB[c2][1] - RB[c2][0]) + (RB[c2][3] - RB[c2][2])) / 2 / max(abs(complex(DB['cR'][c2], DB['cI'][c2])), 1)
        out.setdefault((ka, kb, 'c%d/c%d%s' % (c, c2, ' rev' if rev else '')), []).append((r1, r2, rc, relA, relB))
    print('tie bound LD / LN = %.4f (LD %d); bad pairs %d' % (bound, LD, len(rep['bad_pairs'])))
    for k, v in sorted(out.items()):
        if v and isinstance(v[0], tuple):
            n2 = sum(1 for x in v if x[1] < bound)
            nc = sum(1 for x in v if x[2] < bound)
            print('%s %s %s: %d pairs; ratio_L1 %.3f .. %.3f; ratio_sq %.3f .. %.3f (pass %d); CENTRE ratio %.3f .. %.3f (below the '
                  'bound %d); rect rel. width A %.3g .. %.3g, B %.3g .. %.3g' % (
                      k[0], k[1], k[2], len(v), min(x[0] for x in v), max(x[0] for x in v), min(x[1] for x in v),
                      max(x[1] for x in v), n2, min(x[2] for x in v), max(x[2] for x in v), nc, min(x[3] for x in v),
                      max(x[3] for x in v), min(x[4] for x in v), max(x[4] for x in v)))
        else:
            print('%s %s %s: %d pairs' % (k[0], k[1], k[2], len(v)))


def mode_rect2check(a):
    """rect2check RECS.jsonl...: the order-2 rectangle twin (HKD.RectP2.rectOK2 mirror) on the EXISTING record rectangles: per record
    pass / fail and the worst slack ratio dev / (half rectangle width) per slot; no records are changed"""
    global GT2
    sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
    import gk_tm2_v1
    GT2 = gk_tm2_v1
    n = npass = 0
    worst = 0.0
    for f in a:
        for l in open(f):
            if not l.strip():
                continue
            r = json.loads(l)
            if not r.get('good'):
                continue
            n += 1
            ok = rect2_ok(r['D'], r['Q'], r['rect'])
            npass += ok
            D3 = EM.d3_of(r['D'])
            h = list(D3['h'])
            for c in range(7):
                re_, im_ = tm2_slot(D3, r['Q'], c)
                x = r['rect'][c]
                for dev, cc, lo, hi in ((tdev2(re_, h), re_[0], x[0], x[1]), (tdev2(im_, h), im_[0], x[2], x[3])):
                    room = min(cc - lo, hi - cc)
                    worst = max(worst, dev / room if room > 0 else float('inf'))
            if not ok:
                print('FAIL %s %s' % (r['key'], r['idx']))
    print('rect2check: %d / %d records pass with their existing rectangles; worst order-2 dev / room %.3f' % (npass, n, worst))


def mode_pairwin(a):
    """pairwin EMIT.json RECS.jsonl...: for the failing pairs of a --tie2 emit report, the squared-modulus ratio interval
    [r_lo, r_hi] of the tie slot (oriented as the forward test) against the forward bound D / L (pass iff r_hi < D / L) and the reverse
    bound L2 / D2 (pass iff r_lo > L2 / D2), plus the centre ratio"""
    rep = json.load(open(a[0]))
    recs = []
    for f in a[1:]:
        for l in open(f):
            if l.strip():
                recs.append(json.loads(l))
    recs.sort(key=lambda r: (KEYS.index(r['key']), r['idx']))
    tc, tc2 = rep['tie_consts'], rep.get('tie_consts2')
    out = []
    for i, j, ka, kb, ia, ib in rep['bad_pairs']:
        a_, b_ = KEYS.index(ka), KEYS.index(kb)
        t = E3.tieQ(a_, b_)
        if t is None:
            print('pair %s-%s (%s, %s): no tie' % (ka, kb, ia, ib))
            continue
        c, c2, rev = t
        RA, RB, DA, DB = recs[i]['rect'], recs[j]['rect'], recs[i]['D'], recs[j]['D']
        if rev:
            RA, RB, c, c2, DA, DB = RB, RA, c2, c, DB, DA
        k = TIEK[(a_, b_)]
        rhi = (EM.maxabs2R(RA, c) / max(EM.minabs2R(RB, c2), 1)) ** 0.5
        rlo = (EM.minabs2R(RA, c) / max(EM.maxabs2R(RB, c2), 1)) ** 0.5
        rc = abs(complex(DA['cR'][c], DA['cI'][c])) / max(abs(complex(DB['cR'][c2], DB['cI'][c2])), 1)
        fb = tc['D'][k] / tc['L'][k]
        rb = (tc2['L2'][k] / tc2['D2'][k]) if tc2 else float('nan')
        out.append((ka, kb, ia, ib, rlo, rc, rhi, fb, rb))
    for x in sorted(out, key=lambda x: x[5]):
        print('%s %s %s %s: ratio [%.4f, %.4f] centre %.4f | forward bound %.4f (need r_hi below), reverse bound %.4f (need r_lo above)' % (
            x[0], x[1], x[2], x[3], x[4], x[6], x[5], x[7], x[8]))


def mode_uscan(a):
    """see the description at the beginning of the file"""
    S = json.load(open(a[0]))
    z0 = next(s['zeta'][0] for s in S['seeds'] if s['key'] == 'PNb')
    Wg = complex(float(z0[0]), float(z0[1]))
    for l in open(a[1]):
        p = l.split()
        if len(p) < 7 or p[0].startswith('#'):
            continue
        name = p[0]
        w0, w1, q0, q1, t0, t1 = [Fr(x) for x in p[1:7]]
        lo = [q0 ** 6 * w0 ** 6, 1 / q1 ** 6, t0 ** 3]
        hi = [q1 ** 6 * w1 ** 6, 1 / q0 ** 6, t1 ** 3]
        pc = [((x + y) * SC) // 2 for x, y in zip(lo, hi)]
        h = []
        for t in range(3):
            c = Fr(pc[t], SC)
            wdt = max(c - lo[t], hi[t] - c)
            h.append(-((-wdt.numerator * SC) // wdt.denominator))
        sm, rm, Tm = [pc[t] / SC for t in range(3)]
        W = Wg
        for _ in range(80):
            f, df = UTB.poly_val(True, sm, rm, Tm, W, -1, -1)
            dW = -f / df
            W += dW
            if abs(dW) < 1e-18 * max(1, abs(W)):
                break
        f, df = UTB.poly_val(True, sm, rm, Tm, W, -1, -1)
        g = 1 / df

        def slope(i, d):
            q = [sm, rm, Tm]
            q[i] += d
            fp, _ = UTB.poly_val(True, q[0], q[1], q[2], W, -1, -1)
            q[i] -= 2 * d
            fm, _ = UTB.poly_val(True, q[0], q[1], q[2], W, -1, -1)
            return -((fp - fm) / (2 * d)) / df
        vS, vR, vT = slope(0, 1e-7), slope(1, 1e-7), slope(2, 1e-6)
        VU = [[int(round(v.real * SC)) for v in (vS, vR, vT)], [int(round(v.imag * SC)) for v in (vS, vR, vT)]]
        Yu = [[int(round(g.real * SC)), int(round(-g.imag * SC))], [int(round(g.imag * SC)), int(round(g.real * SC))]]
        best, bR, okR = None, None, []
        for k in range(45):
            R = 1e-3 * 1.25 ** k
            Rr = int(R * SC)
            Dd = dict(k=3, n=1, F=[UTB.rowN2(False, False)], pc=pc, h=h, cR=[int(round(W.real * SC))], cI=[int(round(W.imag * SC))],
                      V=VU, rR=[Rr], rI=[Rr], Y=Yu)
            okU, worst, _ = GA.kcheckA(Dd)
            if best is None or worst < best:
                best, bR = worst, R
            if okU:
                okR.append(R)
        print('%s w [%s, %s] q [%s, %s] t [%s, %s]: |W| %.3f |dW/ds| %.2f |dW/dr| %.2f; best U.kcheckA worst %.3f at R %.3g; pass R %s' % (
            name, w0, w1, q0, q1, t0, t1, abs(W), abs(vS), abs(vR), best, bR,
            ('%.3g .. %.3g' % (min(okR), max(okR))) if okR else 'NONE'), flush=True)


def mode_tiemargins(a):
    """tiemargins EMIT.json RECS.jsonl...: for EVERY tied key pair of a piece (not only failing ones), per tie monomial k: the record
    centre ratio (the quantity the tie must bound, as oriented in magok) and the squared rectangle ratio, against the per-monomial
    bound D_k / L_k of the emit report (tie_consts) and against 1 / (w^e1 q^e2) at the far corner w1 = 1, ... (reported for a few w)"""
    rep = json.load(open(a[0]))
    recs = []
    for f in a[1:]:
        for l in open(f):
            if l.strip():
                recs.append(json.loads(l))
    recs.sort(key=lambda r: (KEYS.index(r['key']), r['idx']))
    tc = rep.get('tie_consts')
    bnd = tc['bound'] if tc else None
    st = {}
    K = len(recs)
    for i in range(K):
        for j in range(i + 1, K):
            a_, b_ = KEYS.index(recs[i]['key']), KEYS.index(recs[j]['key'])
            t = E3.tieQ(a_, b_)
            if t is None:
                continue
            c, c2, rev = t
            RA, RB, DA, DB = recs[i]['rect'], recs[j]['rect'], recs[i]['D'], recs[j]['D']
            if rev:
                RA, RB, c, c2, DA, DB = RB, RA, c2, c, DB, DA
            mn2 = EM.minabs2R(RB, c2)
            r2 = (EM.maxabs2R(RA, c) / mn2) ** 0.5 if mn2 > 0 else float('inf')
            rc = abs(complex(DA['cR'][c], DA['cI'][c])) / max(abs(complex(DB['cR'][c2], DB['cI'][c2])), 1)
            k = TIEK[(a_, b_)]
            x = st.setdefault(k, [0, 0.0, 0.0, set()])
            x[0] += 1
            x[1] = max(x[1], rc)
            x[2] = max(x[2], r2)
            x[3].add((KEYS[a_], KEYS[b_]))
    q1 = float(Fr(rep['box'][3]))
    for k in sorted(st):
        n, mrc, mr2, pairs = st[k]
        e1, e2 = EXQ6[k]
        far = ', '.join('w %.3f: %.3g' % (w, 1 / (w ** e1 * q1 ** e2)) for w in (0.88, 0.90, 0.92))
        print('monomial %d w^%d q^%d (%s): %d pairs; max centre ratio %.3f, max squared rect ratio %.3f; bound here %s; bound at q1 %.3f, %s' % (
            k, e1, e2, ' '.join('%s-%s' % p for p in sorted(pairs)), n, mrc, mr2, ('%.4g' % bnd[k]) if bnd else '-', q1, far))


if __name__ == '__main__':
    flags = [x for x in sys.argv[1:] if x.startswith('--')]
    args = [x for x in sys.argv[1:] if not x.startswith('--')]
    for f_ in flags:
        assert f_ in ('--mag2', '--tie6', '--tie2', '--cross', '--canon', '--rect2', '--u4', '--crossL', '--ysign', '--v1names',
                      '--cubic', '--cubic-strict') or f_.startswith('--invkeys=') or f_.startswith('--u4R=') or f_.startswith('--twin-dir=') or f_.startswith('--twin-ext='), \
            'unknown flag %s' % f_
    if '--mag2' in flags:
        set_mag2()
    if '--tie6' in flags:
        set_tie6(v1names='--v1names' in flags)
    if '--tie2' in flags:
        assert '--v1names' not in flags, '--tie2 exists only on the V2 chain'
        set_tie2()
    if '--cross' in flags:
        assert '--v1names' not in flags, '--cross exists only on the V2 chain'
        set_cross()
    if '--canon' in flags:
        assert '--v1names' not in flags, '--canon exists only on the V2 chain'
        set_canon()
    if '--rect2' in flags:
        set_rect2()
    if '--u4' in flags:
        set_u4()
    if '--crossL' in flags:
        set_crossL()
    if '--ysign' in flags:
        set_ysign()
    if '--cubic' in flags:
        twd_ = __import__('os').path.dirname(__import__('os').path.abspath(__file__))
        twe_ = __import__('os').path.dirname(__import__('os').path.abspath(__file__))
        for f_ in flags:
            if f_.startswith('--twin-dir='):
                twd_ = f_.split('=', 1)[1]
            if f_.startswith('--twin-ext='):
                twe_ = f_.split('=', 1)[1]
        set_cubic(twd_, twe_, strict='--cubic-strict' in flags)
    for f_ in flags:
        if f_.startswith('--u4R='):
            assert '--u4' in flags, '--u4R needs --u4'
            U4R = float(f_.split('=', 1)[1])
            assert U4R > 0, U4R
    for f_ in flags:
        if f_.startswith('--invkeys='):
            INVKEYS = set(f_.split('=', 1)[1].split(','))
            assert INVKEYS <= set(KEYS), INVKEYS
    m = args[0]
    {'seeds': mode_seeds, 'recs': mode_recs, 'emit': mode_emit, 'pairdiag': mode_pairdiag,
     'tiemargins': mode_tiemargins, 'uscan': mode_uscan, 'pairwin': mode_pairwin, 'rect2check': mode_rect2check}[m](args[1:])
