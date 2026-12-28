import os as _os; _ROOT = _os.path.abspath(__file__).rsplit('/program/', 1)[0] + '/program'
import importlib.util
import math
import re
import sys
from fractions import Fraction as Fr
sys.dont_write_bytecode = True


def load(name, path):
    sp = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(sp)
    sp.loader.exec_module(m)
    return m


def maxabs2R(R, c):
    x = R[c]
    return max(x[0] ** 2, x[1] ** 2) + max(x[2] ** 2, x[3] ** 2)


def minabs2R(R, c):
    x = R[c]
    return max(x[0], -x[1], 0) ** 2 + max(x[2], -x[3], 0) ** 2


def magok2(RA, RB, c, rev, ln, ld):
    if not (0 <= ln and 0 < ld):
        return False
    if rev:
        return ln ** 2 * maxabs2R(RB, c) < ld ** 2 * minabs2R(RA, c)
    return ln ** 2 * maxabs2R(RA, c) < ld ** 2 * minabs2R(RB, c)


XD = 2 ** 30
RT = {}
RV = {}
XA = []
SGC = [False, False, False, False, True, True, True]


def set_window(w0, w1):
    a0 = math.floor(Fr(w0) ** 6 * XD)
    a1 = math.ceil(Fr(w1) ** 6 * XD)
    assert 0 < a0 <= a1, (a0, a1)
    XA[:] = [a0, a1]
    for k in ((2, 1), (3, 1)):
        RT[k] = (a0, XD, a1, XD)
    for k in ((1, 2), (1, 3)):
        RT[k] = (XD, a1, XD, a0)
    for k in ((1, 2), (1, 3)):
        RV[k] = (4, XD, a0, True)
    for k in ((2, 1), (3, 1)):
        RV[k] = (4, XD, a0, False)


def sepR1(lx, ux, ly, uy, ln, ld, hn, hd):
    return (ux * ld < ln * ly and ux * hd < hn * ly) or (ln * uy < lx * ld and hn * uy < lx * hd)


def ratSepR(RA, RB, c, neg, t):
    ln, ld, hn, hd = t
    if not (0 < ld and 0 < hd):
        return False
    a, b = RA[c], RB[c]
    if neg:
        return sepR1(a[0], a[1], -b[1], -b[0], ln, ld, hn, hd) or sepR1(a[2], a[3], -b[3], -b[2], ln, ld, hn, hd)
    return sepR1(a[0], a[1], b[0], b[1], ln, ld, hn, hd) or sepR1(a[2], a[3], b[2], b[3], ln, ld, hn, hd)


def ratok(RA, RB, a, b, c):
    t = RT.get((a, b))
    return t is not None and ratSepR(RA, RB, c, False, t) and ratSepR(RA, RB, c, SGC[c], t)


NRAT = {4: 0, 5: 0, "rev": 0}


def revok(RA, RB, a, b):
    t = RV.get((a, b))
    return t is not None and magok2(RA, RB, t[0], t[3], t[1], t[2])


def patch(M):
    pass
    _pairM, _alts = M.pairM, M.pair_alts
    assert list(M.SG) == SGC, M.SG
    all7 = M.ALL7

    def pairMX(RA, RB, a, b, L6, D6, kap, SA=all7, SB=all7):
        m = _pairM(RA, RB, a, b, L6, D6, kap, SA, SB)
        if m is not None:
            return m
        if 4 in SA and 4 in SB and revok(RA, RB, a, b):
            NRAT["rev"] += 1
            return "rev4"
        for c in (4, 5):
            if c in SA and c in SB and ratok(RA, RB, a, b, c):
                NRAT[c] += 1
                return 'rat%d' % c
        return None

    def altsX(RA, RB, a, b, L6, D6, kap):
        al = set(_alts(RA, RB, a, b, L6, D6, kap))
        if revok(RA, RB, a, b):
            al.add((1 << 4, 1 << 4))
        for c in (4, 5):
            if ratok(RA, RB, a, b, c):
                al.add((1 << c, 1 << c))
        return frozenset(al)
    M.pairM, M.pair_alts = pairMX, altsX


NH = {}
CHECKRE = re.compile(r"\(tieAQ (-?\d+) \(tagL\.getD i 0\) \(tagL\.getD j 0\)\)\n")
CTORRE = re.compile(r"\(by decide \+kernel\) (-?\d+) \(by decide \+kernel\) (\d+) tag kc T Qs ")


def rewrite(text, piece_old, piece_new, imp_old):
    a0, a1 = XA
    reps = ((imp_old, imp_old + "import NPAPMC1.KitXV1\n"), ("NPAMMW1.PR4.pairM ", "NPAPMC1.PRX.pairX "), (piece_old, piece_new))
    for a, b in reps:
        NH[a] = NH.get(a, 0) + text.count(a)
        text = text.replace(a, b)
    n1 = len(CHECKRE.findall(text))
    NH['check'] = NH.get('check', 0) + n1
    text = CHECKRE.sub(lambda m: m.group(0)[:-1] + "\n    (NPAPMC1.PRX.tieRevQ %d %d (tagL.getD i 0) (tagL.getD j 0))\n    (NPAPMC1.PRX.tieRQ %d %d %d 4 (tagL.getD i 0) (tagL.getD j 0))"
                       " (NPAPMC1.PRX.tieRQ %d %d %d 5 (tagL.getD i 0) (tagL.getD j 0))\n" % (a0, XD, a0, a1, XD, a0, a1, XD), text)
    n2 = len(CTORRE.findall(text))
    NH['ctor'] = NH.get('ctor', 0) + n2
    text = CTORRE.sub(lambda m: "(by decide +kernel) %s (by decide +kernel) %d %d %d (by decide +kernel) (by decide +kernel)"
                      " (by decide +kernel) (by decide +kernel) %s tag kc T Qs " % (m.group(1), a0, a1, XD, m.group(2)), text)
    return text


if __name__ == '__main__':
    mode, args = sys.argv[1], sys.argv[2:]
    set_window(args[1], args[2])
    if mode == 'emitCRF':
        V = load('v5c', (_ROOT + '/cubic/kdag/py/emit/npa_kt4_emit_pm_v5c.py'))
        V.CANON, V.RECT2, V.FULLU, V.CUBIC = True, True, True, False
        V.magok = magok2
        patch(V)
        _ft = V.fulltext
        V.fulltext = lambda t: rewrite(_ft(t), 'NPAL1.FUV.pieceNR5kT43T6CRF ', 'NPAPMC1.KitX.pieceNR5kT43T6CRFx ', 'import NPAL1.PieceNR5K4FUV1\n')
        V.mode_emit(args)
    elif mode == 'emitCRFI':
        I = load('emi', (_ROOT + '/inverted/py/npa_kt4_emit_pm_inv_v1.py'))
        I.E5.magok = magok2
        patch(I.E5)
        _inv = I.invtext

        def invtext2(text):
            t, n = _inv(text)
            return rewrite(t, 'NPPI1.PPI2F.pieceNR5kT43I2T6CRF ', 'NPAPMC1.KitX.pieceNR5kT43I2T6CRFx ', 'import NPPI1.PiecePMI2FV1\n'), n
        I.invtext = invtext2
        I.mode_emitCRFI(args)
    else:
        raise SystemExit('mode must be emitCRF or emitCRFI')
    vals = list(NH.values())
    assert len(vals) == 5 and all(v == 1 for v in vals), ('ratio-tie rewrites', NH)
    print('X LAYER rewrites', NH, 'window', XA, XD, 'pairs by ratio tie', NRAT, flush=True)
