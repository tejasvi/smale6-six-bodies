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
U4 = False
U4R = None

def set_u4():
    global U4, PIECEFN, PIECEMOD
    if not (CROSS and CANON and RECT2):
        raise SystemExit('--u4 needs --cross --canon --rect2 (the only order-4 U piece is NPAMH1.PI2T5RU4.pieceNR5kT43I2t5RU4)')
    U4 = True
    PIECEFN, PIECEMOD = ('NPAMH1.PI2T5RU4.pieceNR5kT43I2t5RU4', 'NPAMH1.PieceNRI2T5RU4V1')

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
CROSSL = False
YSIGN = False
CROSSQ = {(1, 2): 4, (1, 3): 4, (2, 1): 4, (3, 1): 4}

def set_cross():
    global CROSS, PIECEFN, PIECEMOD, PAIRFN
    set_tie2()
    CROSS = True
    PIECEFN, PIECEMOD, PAIRFN = ('NPAMH1.PI2T5.pieceNR5kT43I2t5', 'NPAMH1.PieceNRI2T5V1', 'NPAMH1.PCX.pairM5')

def set_crossL():
    global CROSSL, PIECEFN, PIECEMOD, PAIRFN
    if not U4:
        raise SystemExit('--crossL needs --cross --canon --rect2 --u4')
    CROSSL = True
    PIECEFN, PIECEMOD, PAIRFN = ('NPAMH1.PI2T5RU4L.pieceNR5kT43I2t5RU4L', 'NPAMH1.PieceNRI2T5RU4V2', 'NPAMH1.PCX2.pairM6')

def set_ysign():
    global YSIGN, PIECEFN, PIECEMOD, PAIRFN
    if not CROSSL:
        raise SystemExit('--ysign needs --cross --canon --rect2 --u4 --crossL')
    YSIGN = True
    PIECEFN, PIECEMOD, PAIRFN = ('NPAMH1.PI2T5RU4Y.pieceNR5kT43I2t5RU4Y', 'NPAMH1.PieceNRI2T5RU4V3', 'NPAMH1.PCX3.pairM7')

def ySignR(RA, RB):
    a1, a3, b3 = (RA[1], RA[3], RB[3])
    reP = [x1 * x3 - y1 * y3 for x1 in (a1[0], a1[1]) for y1 in (a1[2], a1[3]) for x3 in (b3[0], b3[1]) for y3 in (b3[2], b3[3])]
    imP = [x1 * y3 + y1 * x3 for x1 in (a1[0], a1[1]) for y1 in (a1[2], a1[3]) for x3 in (b3[0], b3[1]) for y3 in (b3[2], b3[3])]
    return all((v > 0 for v in reP)) and a3[1] < 0 or (all((v < 0 for v in reP)) and 0 < a3[0]) or (all((v > 0 for v in imP)) and a3[3] < 0) or (all((v < 0 for v in imP)) and 0 < a3[2])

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
        for cc in (4, 5, 6) if CROSSL else (CROSSQ[a, b],):
            if cc in SA and cc in SB and crossR(RA, RB, cc, cc):
                return 'cross'
    if YSIGN and (a, b) in ((1, 2), (1, 3)) and (1 in SA) and (3 in SA) and (3 in SB) and ySignR(RA, RB):
        return 'ysign'
    if YSIGN and (a, b) in ((2, 1), (3, 1)) and (3 in SA) and (1 in SB) and (3 in SB) and ySignR(RB, RA):
        return 'ysign'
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
        for cc in (4, 5, 6) if CROSSL else (CROSSQ[a, b],):
            if crossR(RA, RB, cc, cc):
                alts.append((1 << cc, 1 << cc))
    if YSIGN and (a, b) in ((1, 2), (1, 3)) and ySignR(RA, RB):
        alts.append((1 << 1 | 1 << 3, 1 << 3))
    if YSIGN and (a, b) in ((2, 1), (3, 1)) and ySignR(RB, RA):
        alts.append((1 << 3, 1 << 1 | 1 << 3))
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
EWB = ('mul', ('var', 1), ('mul', ('var', 1), ('var', 1)))
ET3 = ('mul', ('var', 2), ('mul', ('var', 2), ('var', 2)))

def eCWA(cR, cI, V, pc):
    cC, v0, v1, v2 = (('cst', cR, cI), ('cst', V[0][0], V[1][0]), ('cst', V[0][1], V[1][1]), ('cst', V[0][2], V[1][2]))
    x0, x1 = (('var', 0), ('var', 1))
    return ('add', ('add', ('mul', cC, x1), ('mul', v0, ('sub', ('mul', x1, ('mul', x1, x0)), ('mul', ('cst', pc[0], 0), x1)))), ('add', ('mul', v1, ('sub', ('cst', SC, 0), ('mul', ('cst', pc[1], 0), x1))), ('mul', v2, ('sub', ('mul', x1, ET3), ('mul', ('cst', pc[2], 0), x1)))))

def eCWB(cR, cI, V, pc):
    cC, v0, v1, v2 = (('cst', cR, cI), ('cst', V[0][0], V[1][0]), ('cst', V[0][1], V[1][1]), ('cst', V[0][2], V[1][2]))
    x0 = ('var', 0)
    return ('add', ('add', ('mul', cC, EWB), ('mul', v0, ('sub', ('mul', EWB, ('mul', EWB, ('mul', x0, ('mul', x0, x0)))), ('mul', ('cst', pc[0], 0), EWB)))), ('add', ('mul', v1, ('sub', ('cst', SC, 0), ('mul', ('cst', pc[1], 0), EWB))), ('mul', v2, ('sub', ('mul', EWB, ET3), ('mul', ('cst', pc[2], 0), EWB)))))

def ePhG(eW, eCW, a):
    d = ('sub', ('mul', eW, ('var', 3)), eCW)
    return ('sub', ('mul', ('cst', a, 0), ('mul', eW, eW)), ('mul', d, ('conj', d)))

def cpw4(e, k):
    return ('cst', SC, 0) if k == 0 else ('mul', e, cpw4(e, k - 1))

def ePcU4(cs):
    t = ('cst', 0, 0)
    for cr, ci, a, b, c in reversed(cs):
        t = ('add', ('mul', ('cst', cr, ci), ('mul', cpw4(('var', 0), a), ('mul', cpw4(('var', 1), b), cpw4(('var', 2), c)))), t)
    return t

def ePcW4(cs, fam):
    t = ('cst', 0, 0)
    for cr, ci, a, b, c in reversed(cs):
        if fam == 0:
            mono = ('mul', cpw4(('var', 0), a), ('mul', cpw4(('var', 1), a + 3 - b), cpw4(('var', 2), 3 * c)))
        else:
            mono = ('mul', cpw4(('var', 0), 3 * a), ('mul', cpw4(('var', 1), 3 * a + 9 - 3 * b), cpw4(('var', 2), 3 * c)))
        t = ('add', ('mul', ('cst', cr, ci), mono), t)
    return t

def e4W(tag):
    return cpw4(('var', 1), 9) if tag == 4 else cpw4(('var', 1), 3)

def e4CW(tag, D4, cs):
    if tag == 4:
        return ('add', ('mul', cpw4(('var', 1), 6), eCWB(D4['cR'][0], D4['cI'][0], D4['V'], D4['pc'])), ePcW4(cs, 1))
    return ('add', ('mul', cpw4(('var', 1), 2), eCWA(D4['cR'][0], D4['cI'][0], D4['V'], D4['pc'])), ePcW4(cs, 0))

def u4_record(lo, hi, pc, h, W, recs, tags, rmin, ncheb=6):
    import itertools
    import math
    sys.path.insert(0, ROOT_ + '/program/text')
    import npa_tm2_gen_v1 as G4
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import npamh_canon_v1 as NC4
    KC4, T24, GA4 = (NC4.KC, NC4.T2, NC4.GA)
    MON3 = [m for d in range(4) for m in itertools.product(range(4), repeat=3) if sum(m) == d]
    pcf = np.array([pc[t] / SC for t in range(3)])
    hf = np.array([h[t] / SC for t in range(3)])

    def root(p, w):
        for _ in range(80):
            f, df = UTB.poly_val(True, p[0], p[1], p[2], w, -1, -1)
            dw = -f / df
            w += dw
            if abs(dw) < 1e-17 * max(1.0, abs(w)):
                return (w, True)
        return (w, bool(abs(dw) < 1e-12))
    W, okW = root(pcf, W)
    assert okW, 'U root Newton at the box centre'
    nodes = [float(np.cos((2 * i + 1) * np.pi / (2 * ncheb))) for i in range(ncheb)]
    A, Yv = ([], [])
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
        cr, ci = (Fr(int(round(cm.real * SC)), SC), Fr(int(round(cm.imag * SC)), SC))
        polys = [{k: Fr(math.comb(m[t], k)) * (-pF[t]) ** (m[t] - k) / hF[t] ** m[t] for k in range(m[t] + 1)} for t in range(3)]
        for (ka, va), (kb, vb), (kc_, vc) in itertools.product(polys[0].items(), polys[1].items(), polys[2].items()):
            v = va * vb * vc
            re_, im_ = raw.get((ka, kb, kc_), (Fr(0), Fr(0)))
            raw[ka, kb, kc_] = (re_ + cr * v, im_ + ci * v)
    cs = []
    for (ka, kb, kc_), (re_, im_) in sorted(raw.items(), key=lambda kv: (sum(kv[0]), kv[0])):
        rr_, ii_ = (int(round(re_ * SC)), int(round(im_ * SC)))
        if rr_ or ii_:
            cs.append((rr_, ii_, ka, kb, kc_))
    assert all((a + b + c <= 3 for _, _, a, b, c in cs))

    def pcval(p):
        return UTB.csum((complex(cr, ci) / SC * p[0] ** a * p[1] ** b * p[2] ** c for cr, ci, a, b, c in cs))
    F0 = UTB.rowN2(False, False)
    F4 = KC4.sh3q(F0, [ePcU4(cs)])

    def to_list(e):
        return [to_list(x) if isinstance(x, tuple) else x for x in e]
    Kd = G4.Kind({'rows': [to_list(F4)], 'kills': {}, 'ex': ['var', 3], 'ey': ['var', 3]}, 3, 1, {})
    z0, convd = Kd.newton(pcf, np.array([W - pcval(pcf)]), 40)
    assert convd, 'U4 record centre Newton'
    D3, cond = G4.make_record(Kd, pcf, hf, z0, 1e-06)
    D4 = {'k': 3, 'n': 1, 'F': [F4], 'pc': list(pc), 'h': list(h), 'cR': D3['cR'], 'cI': D3['cI'], 'V': D3['V'], 'rR': [0], 'rI': [0], 'Y': D3['Y'], 'Y1': D3['Y1']}
    slopes = [[GA4.slope3(F4, 3, 4)]]

    def rowq_at(R_):
        D4['rR'], D4['rI'] = ([R_], [R_])
        _, Mm = T24.parts(D4, slopes)
        return KC4.rowq(D4, Mm, True, rows_canon=False)
    cen0 = complex(D4['cR'][0], D4['cI'][0]) / SC
    vv = [complex(D4['V'][0][t], D4['V'][1][t]) / SC for t in range(3)]
    spread = 0.0
    for r in recs:
        x = r['rect'][0]
        sr = router_of(r)
        cen = pcval(sr) + cen0 + UTB.csum((vv[t] * (sr[t] - pc[t] / SC) for t in range(3)))
        for zr in (x[0], x[1]):
            for zi in (x[2], x[3]):
                spread = max(spread, abs(complex(zr, zi) / SC - cen))
    R = max(1.5 * spread, rmin, 1e-09)
    if U4R is not None:
        R = U4R
    tries = []
    for it in range(1 if U4R is not None else 40):
        Rr = int(R * SC)
        rq = rowq_at(Rr)
        okR = all((rq[a] < Rr * SC for a in range(2)))
        aU = Rr * Rr // SC
        okph = okR and all((posT4(r['D'], sh_tree(ePhG(e4W(tg), e4CW(tg, D4, cs), aU), [to_tuple(q) for q in r['Q']]))[0] for r, tg in zip(recs, tags)))
        tries.append([R, bool(okR), bool(okph)])
        if okR and okph:
            ell = [KC4.cdiv(v, SC) for v in rq]
            assert all((ell[a] < Rr for a in range(2))), ('ell >= r', ell, Rr)
            info = {'W': [W.real, W.imag], 'cs_n': len(cs), 'cond': cond, 'spread': spread, 'R': R, 'aU': aU, 'ell': ell, 'tries': tries, 'pc': pc, 'h': h}
            return (D4, cs, ell, aU, info)
        R *= 1.25
    raise AssertionError(('no order-4 U radius passes the canonical residual + the record disc tests', tries))

def router_of(r):
    x0, x1, x2 = [r['D']['pc'][t] / SC for t in range(3)]
    if r['key'] in FAMB:
        return ((x1 * x0) ** 3, 1 / x1 ** 3, x2 ** 3)
    return (x1 * x0, 1 / x1, x2 ** 3)
