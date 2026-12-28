import os as os_
ROOT_ = os_.path.abspath(__file__)
for _ in range(3):
    ROOT_ = os_.path.dirname(ROOT_)
import os
import sys
import json
import time
from fractions import Fraction as Fr
sys.dont_write_bytecode = True
sys.setrecursionlimit(1000000)
sys.path.insert(0, ROOT_ + '/program/record')
import npamm_kt4_emit_v2 as EM
import numpy as np
EM.K3, EM.MASK, EM.KMASK, EM.REKILL, EM.MAG2 = (True, False, True, False, False)
EM.LKR = 3
C4, E3, UTB, GA = (EM.C4, EM.E3, EM.UTB, EM.GA)
G = C4.G
SC = EM.SC
KEYS, MENU8 = (EM.KEYS, EM.MENU8)
to_tuple, sh_tree, posT4, nzT4 = (EM.to_tuple, EM.sh_tree, EM.posT4, EM.nzT4)
INV_SLOTS = (2, 3)
EONE = ('cst', SC, 0)
CERT = 'NPTL1.CO43.certO43'
ELLPP = 'HKD.P43.ellOK4_of_ellOK4PP'
CANON = False
CN = None
RECT2 = False
GT2 = None

def set_rect2():
    global RECT2, GT2, PIECEFN, PIECEMOD
    if not (CROSS and CANON):
        raise SystemExit('--rect2 needs --cross --canon (the only rectOK2 piece is NPAMH1.PI2T5R.pieceNR5kT43I2t5R)')
    sys.path.insert(0, ROOT_ + '/program/models')
    import gk_tm2_v1
    GT2 = gk_tm2_v1
    RECT2 = True
    PIECEFN, PIECEMOD = ('NPAMH1.PI2T5R.pieceNR5kT43I2t5R', 'NPAMH1.PieceNRI2T5R2V1')

def tm2_slot(D3, Q, c):
    k, n = (3, D3['n'])
    X = GT2.Ctx(k, D3['h'])
    P = X.P

    def env(t):
        if t < k:
            return ((D3['pc'][t], [SC if s == t else 0 for s in range(k)], {p: 0 for p in P}, 0), GT2.tconst(0, k))
        if t < k + n:
            j = t - k
            return ((D3['cR'][j], list(D3['V'][j][:k]), {p: 0 for p in P}, D3['rR'][j]), (D3['cI'][j], list(D3['V'][n + j][:k]), {p: 0 for p in P}, D3['rI'][j]))
        return (GT2.tconst(0, k), GT2.tconst(0, k))
    return GT2.ceval(('add', ('var', 3 + c), to_tuple(Q[c])), env, X, {})

def tdev2(T, h):
    return GT2.linmag(T, h) + GT2.quadmag(T, h) + T[3]

def rect2_of(D4, Q, pad=8):
    D3 = EM.d3_of(D4)
    h = list(D3['h'])
    rr = []
    for c in range(7):
        re_, im_ = tm2_slot(D3, Q, c)
        dr, di = (tdev2(re_, h), tdev2(im_, h))
        mr, mi = (max(pad, dr // 1000), max(pad, di // 1000))
        rr.append([re_[0] - dr - mr, re_[0] + dr + mr, im_[0] - di - mi, im_[0] + di + mi])
    return rr

def rect2_ok(D4, Q, rr):
    D3 = EM.d3_of(D4)
    h = list(D3['h'])
    for c in range(7):
        re_, im_ = tm2_slot(D3, Q, c)
        dr, di = (tdev2(re_, h), tdev2(im_, h))
        lo, hi, il, ih = rr[c]
        if not (lo + dr < re_[0] and re_[0] + dr < hi and (il + di < im_[0]) and (im_[0] + di < ih)):
            return False
    return True

def set_canon():
    global CANON, CN, CERT, ELLPP, PIECEFN, PIECEMOD
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import npamh_canon_v1
    if CROSS:
        PIECEFN, PIECEMOD = ('NPAMH1.PI2T5C.pieceNR5kT43I2t5C', 'NPAMH1.PieceNRI2T5CV1')
    elif TIE6 and (not TIE2):
        PIECEFN, PIECEMOD = ('NPAMH1.PI2TC.pieceNR5kT43I2tC', 'NPAMH1.PieceNRI2TCV1')
    else:
        raise SystemExit('--canon needs --tie6 (w <= .87) or --cross (generic-C pieces exist only for those two forms)')
    CN = npamh_canon_v1
    CANON = True
    CERT = os.environ.get('NPAMH1_CERTE', 'NPTL1.CO43E.certO43E')
    ELLPP = 'HKD.P43C.ellOK4E_of_ellOK4PPE'
PIECEFN = 'NPAMH1.PI2.pieceNR5kT43I2'
PAIRFN = 'NPAMMW1.PR4.pairM'
PIECEMOD = 'NPAMH1.PieceNRI2V1'
FAMB = {'PNf'}

def set_mag2():
    global PIECEFN, PAIRFN, PIECEMOD
    EM.MAG2 = True
    PIECEFN, PAIRFN, PIECEMOD = ('NPAMH1.PI2M2.pieceNR5kT43I2m2', 'NPAMMW1.PM2.pairM2', 'NPAMH1.PieceNRI2M2V1')
EXQ6 = [(48, 24), (42, 24), (28, 16), (6, 0), (20, 8), (14, 8)]
TIEK = {(0, 1): 0, (1, 0): 0, (0, 2): 1, (2, 0): 1, (0, 3): 1, (3, 0): 1, (0, 4): 2, (4, 0): 2, (2, 1): 3, (1, 2): 3, (3, 1): 3, (1, 3): 3, (4, 1): 4, (1, 4): 4, (4, 2): 5, (2, 4): 5, (4, 3): 5, (3, 4): 5}
TIE6 = False
_TC = [[2 ** 20] * 6, [1] * 6]
EWKNS = 'NPAMH1.PI2'

def set_tie6(v1names=False):
    global TIE6, PIECEFN, PIECEMOD, EWKNS
    set_mag2()
    TIE6 = True
    if v1names:
        PIECEFN, PIECEMOD, EWKNS = ('NPAMH1.PI2T.pieceNR5kT43I2t', 'NPAMH1.PieceNRI2TV1', 'NPAMH1.PI2')
    else:
        PIECEFN, PIECEMOD, EWKNS = ('NPAMH1.PI2T2.pieceNR5kT43I2t', 'NPAMH1.PieceNRI2TV2', 'NPAMH1.PI22')
TIE2 = False
_TC2 = [[2 ** 20] * 6, [1] * 6]

def set_tie2():
    global TIE2, PIECEFN, PIECEMOD, PAIRFN
    set_tie6()
    TIE2 = True
    PIECEFN, PIECEMOD, PAIRFN = ('NPAMH1.PI2T3.pieceNR5kT43I2t3', 'NPAMH1.PieceNRI2T3V1', 'NPAMH1.PM3.pairM3')
CROSS = False
CROSSQ = {(1, 2): 4, (1, 3): 4, (2, 1): 4, (3, 1): 4}

def set_cross():
    global CROSS, PIECEFN, PIECEMOD, PAIRFN
    set_tie2()
    CROSS = True
    PIECEFN, PIECEMOD, PAIRFN = ('NPAMH1.PI2T5.pieceNR5kT43I2t5', 'NPAMH1.PieceNRI2T5V1', 'NPAMH1.PCX.pairM5')

def crossR(RA, RB, c, c2):
    a, b = (RA[c], RB[c2])
    vals = [xa * yb - ya * xb for xa in (a[0], a[1]) for ya in (a[2], a[3]) for xb in (b[0], b[1]) for yb in (b[2], b[3])]
    return all((v > 0 for v in vals)) or all((v < 0 for v in vals))

def pairMv(RA, RB, a, b, kap, S=EM.ALL7, SB=None):
    SA = S
    SB = S if SB is None else SB
    same = a == b
    p1 = any(((same or EM.commQ(a, b, c)) and c in SA and (c in SB) and EM.sepC(RA, RB, c, False) for c in range(7)))
    p2 = any(((same or EM.commQ(a, b, c)) and c in SA and (c in SB) and EM.sepC(RA, RB, c, EM.SG[c]) for c in range(7)))
    if p1 and p2:
        return 'rect'
    t = E3.tieQ(a, b)
    if t is not None:
        c, c2, rev = t
        ln, ld = (_TC[0][TIEK[a, b]], _TC[1][TIEK[a, b]])
        if 0 <= ln and 0 < ld and (c in SA) and (c2 in SB) and EM.magok(RA, RB, c, c2, rev, ln, ld):
            return 'mag'
        if TIE2:
            ln2, ld2 = (_TC2[0][TIEK[a, b]], _TC2[1][TIEK[a, b]])
            if 0 <= ln2 and 0 < ld2 and (c in SA) and (c2 in SB) and EM.magok(RA, RB, c, c2, not rev, ln2, ld2):
                return 'mag2side'
    if CROSS and (a, b) in CROSSQ:
        cc = CROSSQ[a, b]
        if cc in SA and cc in SB and crossR(RA, RB, cc, cc):
            return 'cross'
    if (a, b) in ((2, 3), (3, 2)) and 2 in SA and (2 in SB) and (EM.maxabsR(RA, 2) + EM.maxabsR(RB, 2) < kap):
        return 'add'
    return None

def pair_alts_v(RA, RB, a, b, ln, ld, kap):
    same = a == b
    alts = []
    C1 = [c for c in range(7) if (same or EM.commQ(a, b, c)) and EM.sepC(RA, RB, c, False)]
    C2 = [c for c in range(7) if (same or EM.commQ(a, b, c)) and EM.sepC(RA, RB, c, EM.SG[c])]
    for c in C1:
        for c2 in C2:
            m = 1 << c | 1 << c2
            alts.append((m, m))
    t = E3.tieQ(a, b)
    if t is not None:
        c, c2, rev = t
        lnk, ldk = (_TC[0][TIEK[a, b]], _TC[1][TIEK[a, b]])
        if 0 <= lnk and 0 < ldk and EM.magok(RA, RB, c, c2, rev, lnk, ldk):
            alts.append((1 << c, 1 << c2))
        if TIE2:
            ln2, ld2 = (_TC2[0][TIEK[a, b]], _TC2[1][TIEK[a, b]])
            if 0 <= ln2 and 0 < ld2 and EM.magok(RA, RB, c, c2, not rev, ln2, ld2):
                alts.append((1 << c, 1 << c2))
    if CROSS and (a, b) in CROSSQ:
        cc = CROSSQ[a, b]
        if crossR(RA, RB, cc, cc):
            alts.append((1 << cc, 1 << cc))
    if (a, b) in ((2, 3), (3, 2)) and EM.maxabsR(RA, 2) + EM.maxabsR(RB, 2) < kap:
        alts.append((1 << 2, 1 << 2))
    return frozenset(alts)
EM.pair_alts = pair_alts_v

def fam_point(key, w, q, t):
    if key in FAMB:
        return [w ** 2, q ** 2, t]
    return [w ** 6, q ** 6, t]

def nodes(t):
    if t[0] in ('cst', 'var'):
        return 1
    return 1 + sum((nodes(x) for x in t[1:]))

def inv_zeta(zeta, slots=INV_SLOTS):
    out = []
    for j, (a, b) in enumerate(zeta):
        z = complex(float(a), float(b))
        if j in slots:
            z = 1 / z
        out.append([repr(z.real), repr(z.imag)])
    return out
INVKEYS = {'PNa'}

def load_inv(invf):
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
