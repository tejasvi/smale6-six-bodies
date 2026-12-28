#!/usr/bin/env python3
# The sum with a running correction is the method of A. Neumaier (1974) in the order of steps of the function sum() of CPython:
# Copyright (c) 2001-2025 Python Software Foundation, PSF-2.0; the licence text stands in THIRD_PARTY of this release.
"""parts of the first writer that the light one uses"""
import os
import sys
import json
import time
from fractions import Fraction as Fr

sys.dont_write_bytecode = True
sys.setrecursionlimit(1000000)
sys.set_int_max_str_digits(0)
os.environ.setdefault('OMP_NUM_THREADS', '1')

import numpy as np
_HERE = os.path.dirname(os.path.abspath(__file__))
_P4 = _HERE

sys.path.insert(0, os.path.join(_P4, 'ext_box'))
import npamm_kt4_emit_v2 as EM  # noqa: E402
sys.path.insert(0, os.path.join(_P4, 'ext'))
import gk_tm2_v1 as GT2  # noqa: E402
sys.path.insert(0, os.path.join(_P4, 'ext_box'))
import kt43c_twin_v2 as TW  # noqa: E402
sys.path.insert(0, os.path.join(_P4, 'ext_box'))
import npa_tp_taylor_v1 as TT  # noqa: E402
sys.path.insert(0, _HERE)
sys.path.insert(0, os.path.join(_HERE, 'ext'))
import npa_ce_v1 as C  # noqa: E402
import npa_tm2_gen_v1 as G  # noqa: E402
import npa_utube_v1 as UTB  # noqa: E402

EM.K3, EM.LKR, EM.MAG2 = True, 3, True
SC = EM.SC
to_tuple, sh_tree, posT4, nzT4 = EM.to_tuple, EM.sh_tree, EM.posT4, EM.nzT4
SG = [False, False, False, False, True, True, True]

# 11-key table matching NPAMMF1.FFM4.kfF4 : Fin 11
KEYS11 = ['PFcP', 'PFcM', 'PFdP', 'PFdM', 'PFe', 'PFf', 'PFaPP', 'PFaMM', 'PFbPP', 'PFbMM', 'PFeB2']
FAMOF11 = [0, 0, 1, 1, 0, 0, 2, 2, 3, 3, 0]   # 0=A (w^6), 1=B (w^2), 2=C (w^3), 3=D (w^1)
WEXP = [6, 2, 3, 1]

MENU8 = ['T2p', 'T2m', 'T3rep', 'T3rem', 'T3ab', 'S', 'TKp', 'TKm']
MENU15 = MENU8 + ['TXKp', 'TXKm', 'T3Xrep', 'T3Xrem', 'T3Xab', 'T2Xp', 'T2Xm']
MENU14_PFE = MENU8 + ['TXKp', 'TXKm', 'T3Xrep', 'T3Xrem', 'T2Xp', 'T2Xm']
MENU16_PFEB = MENU8 + ['TKpBs', 'TKmBs', 'TXKpBs', 'TXKmBs', 'T3XrepBs', 'T3XremBs', 'T2XpB', 'T2XmB']


def csum(v):
    '''what sum(v) gives since Python 3.14, under every version: since then Python's own complex numbers are added with a running correction, before one by one;
    numbers of another type (numpy's complex128) are added one by one in every version. The type of the running sum decides, as in sum() itself.'''
    it, r = iter(v), 0
    for z in it:
        r = r + z
        if type(r) is complex:
            break
    else:
        return r
    s, e = [r.real, r.imag], [0.0, 0.0]
    for z in it:
        if type(z) is complex:
            w = (z.real, z.imag)
        elif isinstance(z, (int, float)):
            w = (float(z),)
        else:
            r = complex(s[0] + e[0] if e[0] else s[0], s[1] + e[1] if e[1] else s[1]) + z
            for z in it:
                r = r + z
            return r
        for i, x in enumerate(w):
            t = s[i] + x
            e[i] += (s[i] - t) + x if abs(s[i]) >= abs(x) else (x - t) + s[i]
            s[i] = t
    return complex(s[0] + e[0] if e[0] else s[0], s[1] + e[1] if e[1] else s[1])


def menu_of(kind):
    if kind in ('PFaPP', 'PFaMM'):
        return MENU15
    if kind == 'PFe':
        return MENU14_PFE
    if kind in ('PFeB2', 'PFeB3'):
        return MENU16_PFEB
    return MENU8


# 13 exponent pairs matching NPAMMF1.FFM4.exF13
EXF13 = [
    (14, 6), (9, 9), (15, 15), (21, 21), (63, 39),
    (23, 15), (35, 27), (57, 33), (12, 12), (54, 30),
    (26, 18), (48, 24), (42, 18),
]

# Mirror of NPAMMF1.FFM4.tieF4 : (a, b) -> (c, c', ex_idx, rev)
TIEF4 = {
    (0, 2): (5, 5, 0, False), (0, 3): (5, 5, 0, False), (0, 4): (4, 4, 8, True), (0, 5): (4, 4, 9, True),
    (0, 6): (4, 4, 1, False), (0, 7): (4, 4, 1, False), (0, 8): (5, 5, 5, False), (0, 9): (5, 5, 5, False), (0, 10): (4, 4, 8, True),
    (1, 2): (5, 5, 0, False), (1, 3): (5, 5, 0, False), (1, 4): (4, 4, 8, True), (1, 5): (4, 4, 9, True),
    (1, 6): (4, 4, 1, False), (1, 7): (4, 4, 1, False), (1, 8): (5, 5, 5, False), (1, 9): (5, 5, 5, False), (1, 10): (4, 4, 8, True),
    (2, 0): (5, 5, 0, True), (2, 1): (5, 5, 0, True), (2, 4): (5, 5, 10, True), (2, 5): (4, 4, 11, True),
    (2, 6): (4, 4, 2, False), (2, 7): (4, 4, 2, False), (2, 8): (4, 4, 1, False), (2, 9): (4, 4, 1, False),
    (3, 0): (5, 5, 0, True), (3, 1): (5, 5, 0, True), (3, 4): (5, 5, 10, True), (3, 5): (4, 4, 11, True),
    (3, 6): (4, 4, 2, False), (3, 7): (4, 4, 2, False), (3, 8): (4, 4, 1, False), (3, 9): (4, 4, 1, False),
    (4, 0): (4, 4, 8, False), (4, 1): (4, 4, 8, False), (4, 2): (5, 5, 10, False), (4, 3): (5, 5, 10, False),
    (4, 5): (4, 4, 12, True), (4, 6): (4, 4, 3, False), (4, 7): (4, 4, 3, False), (4, 8): (5, 5, 6, False), (4, 9): (5, 5, 6, False),
    (5, 0): (4, 4, 9, False), (5, 1): (4, 4, 9, False), (5, 2): (4, 4, 11, False), (5, 3): (4, 4, 11, False),
    (5, 4): (4, 4, 12, False), (5, 6): (4, 4, 4, False), (5, 7): (4, 4, 4, False), (5, 8): (4, 4, 7, False), (5, 9): (4, 4, 7, False), (5, 10): (4, 4, 12, False),
    (6, 0): (4, 4, 1, True), (6, 1): (4, 4, 1, True), (6, 2): (4, 4, 2, True), (6, 3): (4, 4, 2, True),
    (6, 4): (4, 4, 3, True), (6, 5): (4, 4, 4, True), (6, 8): (5, 5, 0, False), (6, 9): (5, 5, 0, False), (6, 10): (4, 4, 3, True),
    (7, 0): (4, 4, 1, True), (7, 1): (4, 4, 1, True), (7, 2): (4, 4, 2, True), (7, 3): (4, 4, 2, True),
    (7, 4): (4, 4, 3, True), (7, 5): (4, 4, 4, True), (7, 8): (5, 5, 0, False), (7, 9): (5, 5, 0, False), (7, 10): (4, 4, 3, True),
    (8, 0): (5, 5, 5, True), (8, 1): (5, 5, 5, True), (8, 2): (4, 4, 1, True), (8, 3): (4, 4, 1, True),
    (8, 4): (5, 5, 6, True), (8, 5): (4, 4, 7, True), (8, 6): (5, 5, 0, True), (8, 7): (5, 5, 0, True),
    (9, 0): (5, 5, 5, True), (9, 1): (5, 5, 5, True), (9, 2): (4, 4, 1, True), (9, 3): (4, 4, 1, True),
    (9, 4): (5, 5, 6, True), (9, 5): (4, 4, 7, True), (9, 6): (5, 5, 0, True), (9, 7): (5, 5, 0, True),
    (10, 0): (4, 4, 8, False), (10, 1): (4, 4, 8, False), (10, 5): (4, 4, 12, True), (10, 6): (4, 4, 3, False), (10, 7): (4, 4, 3, False),
}

# Mirror of NPAMMF1.FFM4.tiePF4 : (a, b) -> (c, b1, b2, ex_idx, rev, pA)
TIEPF4 = {
    (2, 10): (5, 3, 5, 10, True, False),
    (3, 10): (5, 3, 5, 10, True, False),
    (8, 10): (5, 3, 5, 6, True, False),
    (9, 10): (5, 3, 5, 6, True, False),
    (10, 2): (5, 3, 5, 10, False, True),
    (10, 3): (5, 3, 5, 10, False, True),
    (10, 8): (5, 3, 5, 6, False, True),
    (10, 9): (5, 3, 5, 6, False, True),
}

# Mirror of NPAMMF1.FFM4.tieAF4 : (a, b) -> (slot, kap_idx) where kap_idx in (0=kac, 1=kad, 2=kaa, 3=kab)
TIEAF4 = {
    (0, 1): (2, 0), (1, 0): (2, 0),
    (2, 3): (3, 1), (3, 2): (3, 1),
    (6, 7): (2, 2), (7, 6): (2, 2),
    (8, 9): (2, 3), (9, 8): (2, 3),
}


def commF4(a, b, c):
    if (a, b) in ((0, 1), (1, 0)):
        return c < 7 and c != 2
    if (a, b) in ((2, 3), (3, 2)):
        return c < 7 and c != 3
    if (a, b) in ((6, 7), (7, 6), (8, 9), (9, 8)):
        return c < 7 and c != 2 and c != 3
    if (a, b) in ((4, 10), (10, 4)):
        return c < 5
    return False


# ---- Order-4 u-tube trees (exact mirror of NPAMMF1.FFM.U4B & NPAMMF1.CU4)
def sp2t(e):
    return ('mul', e, e)


def sp3t(e):
    return ('mul', e, sp2t(e))


def sp4t(e):
    return ('mul', sp2t(e), sp2t(e))


def sp6t(e):
    return ('mul', sp3t(e), sp3t(e))


EWF = sp2t(('var', 1))
ERWF = ('cst', SC, 0)
ETWF = ('mul', sp3t(('var', 2)), sp2t(('var', 1)))


def eSWFt(f):
    x1, x0 = ('var', 1), ('var', 0)
    return ('mul', sp4t(x1), [x0, sp3t(x0), sp2t(x0), sp6t(x0)][min(f, 3)])


def cpwT(e, k):
    r = ('cst', SC, 0)
    for _ in range(k):
        r = ('mul', e, r)
    return r


def dvT(pc, s):
    return ('sub', ('var', s), ('cst', pc[s], 0))


def qTermT(pc, m):
    cr, ci, a, b, c = m
    return ('mul', ('cst', cr, ci), ('mul', cpwT(dvT(pc, 0), a), ('mul', cpwT(dvT(pc, 1), b), cpwT(dvT(pc, 2), c))))


def qPolyT(pc, cs):
    r = ('cst', 0, 0)
    for m in reversed(cs):
        r = ('add', qTermT(pc, m), r)
    return r


def devWT(pc, f, s):
    if s == 0:
        return ('sub', eSWFt(f), ('mul', ('cst', pc[0], 0), EWF))
    if s == 1:
        return ('sub', ERWF, ('mul', ('cst', pc[1], 0), EWF))
    return ('sub', ETWF, ('mul', ('cst', pc[2], 0), EWF))


def ePcW2T(pc, f, cs):
    r = ('cst', 0, 0)
    for m in reversed(cs):
        cr, ci, a, b, c = m
        term = ('mul', ('cst', cr, ci), ('mul', cpwT(EWF, 3 - (a + b + c)),
                ('mul', cpwT(devWT(pc, f, 0), a), ('mul', cpwT(devWT(pc, f, 1), b), cpwT(devWT(pc, f, 2), c)))))
        r = ('add', term, r)
    return r


def eCWFT(cR, cI, V, pc, f):
    return ('add', ('mul', ('cst', cR, cI), EWF),
            ('add', ('add', ('mul', ('cst', V[0][0], V[1][0]), ('sub', eSWFt(f), ('mul', ('cst', pc[0], 0), EWF))),
                     ('mul', ('cst', V[0][1], V[1][1]), ('sub', ERWF, ('mul', ('cst', pc[1], 0), EWF)))),
             ('mul', ('cst', V[0][2], V[1][2]), ('sub', ETWF, ('mul', ('cst', pc[2], 0), EWF)))))


EW6BT = cpwT(EWF, 3)


def eCW6T(cR, cI, V, pc, f, cs):
    return ('add', ('mul', cpwT(EWF, 2), eCWFT(cR, cI, V, pc, f)), ePcW2T(pc, f, cs))


def ePhGT(eW, eCW, a):
    d = ('sub', ('mul', eW, ('var', 3)), eCW)
    return ('sub', ('mul', ('cst', a, 0), ('mul', eW, eW)), ('mul', d, ('conj', d)))


# ---- Packed order-2 rectangles (exact mirror of HKD.RectP2.rectOK2)
def tm2_slot(D3, Q, c):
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
    D3 = EM.d3_of(D4)
    h = list(D3['h'])
    for c in range(7):
        re_, im_ = tm2_slot(D3, Q, c)
        dr, di = tdev2(re_, h), tdev2(im_, h)
        lo, hi, il, ih = rr[c]
        if not (lo + dr < re_[0] and re_[0] + dr < hi and il + di < im_[0] and im_[0] + di < ih):
            return False
    return True


# ---- Pair check mirror of NPAFK1.PFEB.pairMP
def maxabs2R(R, c):
    x = R[c]
    return max(x[0] ** 2, x[1] ** 2) + max(x[2] ** 2, x[3] ** 2)


def minabs2R(R, c):
    x = R[c]
    return max(max(x[0], -x[1]), 0) ** 2 + max(max(x[2], -x[3]), 0) ** 2


def magR2_ok(RA, RB, c, c2, rev, ln, ld):
    if ln < 0 or ld <= 0:
        return False
    if rev:
        return ln * ln * maxabs2R(RB, c2) < ld * ld * minabs2R(RA, c)
    return ln * ln * maxabs2R(RA, c) < ld * ld * minabs2R(RB, c2)


def magP_ok(RA, RB, c, b1, b2, rev, pA, ln, ld):
    if ln < 0 or ld <= 0:
        return False
    if pA:
        if minabs2R(RA, b1) <= 0:
            return False
        if rev:
            return ln * ln * (SC * SC * maxabs2R(RB, c)) < ld * ld * (minabs2R(RA, b1) * minabs2R(RA, b2))
        return ln * ln * (maxabs2R(RA, b1) * maxabs2R(RA, b2)) < ld * ld * (SC * SC * minabs2R(RB, c))
    else:
        if minabs2R(RB, b1) <= 0:
            return False
        if rev:
            return ln * ln * (maxabs2R(RB, b1) * maxabs2R(RB, b2)) < ld * ld * (SC * SC * minabs2R(RA, c))
        return ln * ln * (SC * SC * maxabs2R(RA, c)) < ld * ld * (minabs2R(RB, b1) * minabs2R(RB, b2))


def prod_box(RB, s):
    u0, u1, v0, v1 = RB[3]
    w0, w1, y0, y1 = RB[s]
    pReLo = min(u0*w0, u0*w1, u1*w0, u1*w1) - max(v0*y0, v0*y1, v1*y0, v1*y1)
    pReHi = max(u0*w0, u0*w1, u1*w0, u1*w1) - min(v0*y0, v0*y1, v1*y0, v1*y1)
    pImLo = min(u0*y0, u0*y1, u1*y0, u1*y1) + min(v0*w0, v0*w1, v1*w0, v1*w1)
    pImHi = max(u0*y0, u0*y1, u1*y0, u1*y1) + max(v0*w0, v0*w1, v1*w0, v1*w1)
    return pReLo, pReHi, pImLo, pImHi


def prodSepS_ok(RP, RB, s, neg):
    pReLo, pReHi, pImLo, pImHi = prod_box(RB, s)
    rl, rh, il, ih = RP[s]
    if neg:
        return rh * SC < -pReHi or -pReLo < rl * SC or ih * SC < -pImHi or -pImLo < il * SC
    return rh * SC < pReLo or pReHi < rl * SC or ih * SC < pImLo or pImHi < il * SC


def pfeBSep_ok(RA, RB, a, b, SA, SB):
    if (a, b) == (4, 10):
        RP, RB_, SP, SB_ = RA, RB, SA, SB
    elif (a, b) == (10, 4):
        RP, RB_, SP, SB_ = RB, RA, SB, SA
    else:
        return False
    if 3 not in SB_ or minabs2R(RB_, 3) <= 0:
        return False
    p0 = (any(c in SP and c in SB_ and EM.sepC(RP, RB_, c, False) for c in range(5)) or
          (5 in SP and 5 in SB_ and prodSepS_ok(RP, RB_, 5, False)) or
          (6 in SP and 6 in SB_ and prodSepS_ok(RP, RB_, 6, False)))
    p1 = (any(c in SP and c in SB_ and EM.sepC(RP, RB_, c, SG[c]) for c in range(5)) or
          (5 in SP and 5 in SB_ and prodSepS_ok(RP, RB_, 5, True)) or
          (6 in SP and 6 in SB_ and prodSepS_ok(RP, RB_, 6, True)))
    return p0 and p1


def pairMP_ok(RA, RB, a, b, L_arr, D_arr, kaps, SA=None, SB=None):
    if SA is None:
        SA = set(range(7))
    if SB is None:
        SB = set(range(7))
    same = (a == b)
    p1 = any((same or commF4(a, b, c)) and c in SA and c in SB and EM.sepC(RA, RB, c, False) for c in range(7))
    p2 = any((same or commF4(a, b, c)) and c in SA and c in SB and EM.sepC(RA, RB, c, SG[c]) for c in range(7))
    if p1 and p2:
        return 'rect'
    t = TIEF4.get((a, b))
    if t is not None:
        c, c2, exk, rev = t
        if c in SA and c2 in SB and magR2_ok(RA, RB, c, c2, rev, L_arr[exk], D_arr[exk]):
            return 'mag'
    ta = TIEAF4.get((a, b))
    if ta is not None:
        c, ki = ta
        if c in SA and c in SB and EM.maxabsR(RA, c) + EM.maxabsR(RB, c) < kaps[ki]:
            return 'add'
    tp = TIEPF4.get((a, b))
    if tp is not None:
        c, b1, b2, exk, rev, pA = tp
        ok_on = (b1 in SA and b2 in SA and c in SB) if pA else (c in SA and b1 in SB and b2 in SB)
        if ok_on and magP_ok(RA, RB, c, b1, b2, rev, pA, L_arr[exk], D_arr[exk]):
            return 'prod'
    if pfeBSep_ok(RA, RB, a, b, SA, SB):
        return 'pfeb'
    return None


def pair_alts_f4(RA, RB, a, b, L_arr, D_arr, kaps):
    same = (a == b)
    alts = []
    C1 = [c for c in range(7) if (same or commF4(a, b, c)) and EM.sepC(RA, RB, c, False)]
    C2 = [c for c in range(7) if (same or commF4(a, b, c)) and EM.sepC(RA, RB, c, SG[c])]
    for c in C1:
        for c2 in C2:
            m = (1 << c) | (1 << c2)
            alts.append((m, m))
    t = TIEF4.get((a, b))
    if t is not None:
        c, c2, exk, rev = t
        if magR2_ok(RA, RB, c, c2, rev, L_arr[exk], D_arr[exk]):
            alts.append((1 << c, 1 << c2))
    ta = TIEAF4.get((a, b))
    if ta is not None:
        c, ki = ta
        if EM.maxabsR(RA, c) + EM.maxabsR(RB, c) < kaps[ki]:
            alts.append((1 << c, 1 << c))
    tp = TIEPF4.get((a, b))
    if tp is not None:
        c, b1, b2, exk, rev, pA = tp
        if magP_ok(RA, RB, c, b1, b2, rev, pA, L_arr[exk], D_arr[exk]):
            if pA:
                alts.append(((1 << b1) | (1 << b2), 1 << c))
            else:
                alts.append((1 << c, (1 << b1) | (1 << b2)))
    if (a, b) in ((4, 10), (10, 4)):
        pA = (a == 10)
        RP, RB_ = (RB, RA) if pA else (RA, RB)
        if minabs2R(RB_, 3) > 0:
            A0 = [(1 << c, (1 << c) | (1 << 3)) for c in range(5) if EM.sepC(RP, RB_, c, False)]
            A0 += [(1 << s, (1 << s) | (1 << 3)) for s in (5, 6) if prodSepS_ok(RP, RB_, s, False)]
            A1 = [(1 << c, (1 << c) | (1 << 3)) for c in range(5) if EM.sepC(RP, RB_, c, SG[c])]
            A1 += [(1 << s, (1 << s) | (1 << 3)) for s in (5, 6) if prodSepS_ok(RP, RB_, s, True)]
            for mp0, mb0 in A0:
                for mp1, mb1 in A1:
                    mp, mb = mp0 | mp1, mb0 | mb1
                    alts.append((mb, mp) if pA else (mp, mb))
    return frozenset(alts)


def min_kmask_f4(rects, tags, L_arr, D_arr, kaps):
    """greedy per-key slot mask covering every pair (minimal number of rectangle slots)"""
    K = len(rects)
    by_ab = {}
    for i in range(K):
        for j in range(i + 1, K):
            alts = pair_alts_f4(rects[i], rects[j], tags[i], tags[j], L_arr, D_arr, kaps)
            assert alts, ('pair fails even with all 7 slots', i, j, KEYS11[tags[i]], KEYS11[tags[j]])
            by_ab.setdefault((tags[i], tags[j]), []).append(alts)
    # Start with all 7 slots on per key, greedily drop any slot that keeps all pairs covered
    present = sorted(set(tags))
    mask = {a: 127 for a in present}
    for a in present:
        for c in range(7):
            cand = mask[a] & ~(1 << c)
            ok = True
            for (u, v), lst in by_ab.items():
                if u != a and v != a:
                    continue
                mu = cand if u == a else mask[u]
                mv = cand if v == a else mask[v]
                if not all(any((m1 & mu) == m1 and (m2 & mv) == m2 for m1, m2 in alts) for alts in lst):
                    ok = False
                    break
            if ok:
                mask[a] = cand
    return {a: {c for c in range(7) if (mask[a] >> c) & 1} for a in present}


def router_of_rec(D3, fam):
    x0, x1, x2 = [D3['pc'][t] / SC for t in range(3)]
    w6 = x0 ** (6 // WEXP[fam])
    return x1 * x1 * w6, 1.0 / (x1 * x1), x2 ** 3


def main():
    t_start = time.time()
    genx, pfeb2 = sys.argv[1], sys.argv[2]
    w0, w1, q0, q1, t0, t1 = [Fr(x) for x in sys.argv[3:9]]
    outdir, mod = sys.argv[9], sys.argv[10]
    rmin = float(sys.argv[11])
    batch = int(sys.argv[12])
    recfiles = sys.argv[13:]
    assert mod.startswith(('NPAMMF1.', 'NPAMC2.')), mod
    os.makedirs(outdir, exist_ok=True)

    TX = json.load(open(genx))
    TB = json.load(open(pfeb2))
    raw_recs = []
    for fn in recfiles:
        for line in open(fn):
            if line.strip():
                raw_recs.append(json.loads(line))
    recs = [r for r in raw_recs if r.get('good')]
    for r in recs:
        if r.get('kind') in ('PFeB', 'PFeB3'):
            r['kind'] = 'PFeB2'
    assert len(recs) >= 120, ('need >= 120 good records', len(recs), len(raw_recs))
    recs.sort(key=lambda r: (KEYS11.index(r['kind']), r['idx']))
    K = len(recs)
    tags = [KEYS11.index(r['kind']) for r in recs]

    # Validate each record: k = 4 -> D3 (k = 3), kill index in Lean menu, qchkK against LF4/HF4, rectOK2
    LH = {f: ([w0 ** WEXP[f], q0 ** 3, t0], [w1 ** WEXP[f], q1 ** 3, t1]) for f in range(4)}
    D3s, Qs_list, kcs, rects = [], [], [], []
    for i, r in enumerate(recs):
        kind = r['kind']
        a = tags[i]
        fam = FAMOF11[a]
        D4 = r['rec']['D']
        D3 = EM.d3_of(D4)
        L_, H_ = LH[fam]
        assert all(Fr(D3['pc'][t] - D3['h'][t]) <= L_[t] * SC and H_[t] * SC <= Fr(D3['pc'][t] + D3['h'][t]) for t in range(3)), (
            'qchkK fail', i, kind, r['idx'])
        menu = menu_of(kind)
        kid = r['kill']
        assert kid in menu, ('kill not in Lean menu', kind, kid, menu)
        kc = menu.index(kid)
        Q = r['rec']['Q']
        rr = rect2_of(D4, Q)
        assert rect2_ok(D4, Q, rr), ('rect2_ok fail', i, kind, r['idx'])
        D3s.append(D3)
        Qs_list.append(Q)
        kcs.append(kc)
        rects.append(rr)

    # ---- Order-4 deviation-form U4 u-tube (exact mirror of PieceFMV3U4V2 / npa_emit_fmpiece_v7)
    loU = [q0 ** 6 * w0 ** 6, Fr(1) / q1 ** 6, t0 ** 3]
    hiU = [q1 ** 6 * w1 ** 6, Fr(1) / q0 ** 6, t1 ** 3]
    pcU = [((a + b) * SC) // 2 for a, b in zip(loU, hiU)]
    hU = []
    for t in range(3):
        c = Fr(pcU[t], SC)
        wdt = max(c - loU[t], hiU[t] - c)
        hU.append(-((-wdt.numerator * SC) // wdt.denominator))
    sm, rm, Tm = [pcU[t] / SC for t in range(3)]
    W = complex(D3s[0]['cR'][0], D3s[0]['cI'][0]) / SC
    # For shifted records z0 = D.c + Q_0(pc), estimate W from rect[0] centre
    W = complex((rects[0][0][0] + rects[0][0][1]) / (2 * SC), (rects[0][0][2] + rects[0][0][3]) / (2 * SC))
    for _ in range(80):
        fv, dfv = UTB.poly_val(False, sm, rm, Tm, W, -1, -1)
        dW = -fv / dfv
        W += dW
        if abs(dW) < 1e-18 * max(1.0, abs(W)):
            break
    H = {}
    RF = C.load(UTB.rowF2(False, False), H)
    v0 = abs(C.feval(RF, [sm, rm, Tm, W]))
    v1 = abs(C.feval(RF, [sm, rm, Tm, W * 1.01]))
    assert v0 <= 1e-9 * max(v1, 1e-300), ('rowF2 vs poly_val mismatch', v0, v1)
    pcF = np.array([pcU[t] / SC for t in range(3)])
    hF = np.array([hU[t] / SC for t in range(3)])
    KdU = G.Kind({'rows': [UTB.rowF2(False, False)], 'kills': {}, 'ex': ['var', 3], 'ey': ['var', 3]}, 3, 1, H)
    z0v, conv = KdU.newton(pcF, np.array([W]), 40)
    assert conv, 'U4 centre Newton failed'
    D3U, condU = G.make_record(KdU, pcF, hF, z0v, 1e-6)
    _, Jz0, _ = KdU.jac(pcF, z0v)
    rowT = TW.tup(UTB.rowF2(False, False))
    zt, tmonos, _ = TT.taylor([rowT], 3, 1, pcF, z0v, 3, Jz0)
    coef = zt.T
    cs = []
    for i, m in enumerate(tmonos):
        m = tuple(int(x) for x in m)
        if sum(m) in (2, 3):
            cc = complex(coef[i][0])
            cr, ci = int(round(cc.real * SC)), int(round(cc.imag * SC))
            if cr or ci:
                cs.append((cr, ci) + m)
    assert all(m[2] + m[3] + m[4] <= 3 for m in cs)
    QU = qPolyT(pcU, cs)
    D4b = {
        'k': 3, 'n': 1, 'F': [TW.sh3q(rowT, [QU])], 'pc': list(pcU), 'h': list(hU),
        'cR': list(D3U['cR']), 'cI': list(D3U['cI']),
        'V': [list(row[:3]) for row in D3U['V']], 'Y': D3U['Y'], 'Y1': D3U['Y1'][:3],
    }
    cRU, cIU, VU = D4b['cR'][0], D4b['cI'][0], D4b['V']
    u4_slopes = [[TW.GA.slope3(D4b['F'][0], 3, 4)]]

    def kt4_u(Rr):
        Du = dict(D4b, rR=[Rr], rI=[Rr])
        _, Mm = TW.T2.parts(Du, u4_slopes)
        rq = TW.rowq(Du, Mm, True, rows_canon=False)
        ell = [TW.cdiv(x, SC) for x in rq]
        return all(ell[a] < Rr for a in range(2)), ell

    def w4(s_, r_, T_):
        dq = [s_ - sm, r_ - rm, T_ - Tm]
        v = complex(cRU, cIU) / SC + csum(complex(VU[0][t], VU[1][t]) / SC * dq[t] for t in range(3))
        return v + csum(complex(m[0], m[1]) / SC * dq[0] ** m[2] * dq[1] ** m[3] * dq[2] ** m[4] for m in cs)

    spread = 0.0
    for i in range(K):
        s_r, r_r, T_r = router_of_rec(D3s[i], FAMOF11[tags[i]])
        cen = w4(s_r, r_r, T_r)
        x = rects[i][0]
        for zr in (x[0], x[1]):
            for zi in (x[2], x[3]):
                spread = max(spread, abs(complex(zr, zi) / SC - cen))
    need_e = float(os.environ['FM_NEED']) if os.environ.get('FM_NEED') else None
    force_R = float(os.environ['FM_U4R']) if os.environ.get('FM_U4R') else None
    # Exact cubic remainder bound over the cell's full router box [pcU - hU, pcU + hU] so R - BR/BI > need_e!
    Qh = [hU[t] / SC for t in range(3)]
    bR_cell = sum(abs(m[0]) / SC * (Qh[0] ** m[2]) * (Qh[1] ** m[3]) * (Qh[2] ** m[4]) for m in cs)
    bI_cell = sum(abs(m[1]) / SC * (Qh[0] ** m[2]) * (Qh[1] ** m[3]) * (Qh[2] ** m[4]) for m in cs)
    bmax_cell = max(bR_cell, bI_cell)
    # Do NOT multiply un-centered full-box spread by 1.15 (rects[i][0] moves linearly across the cell);
    # start at the router containment floor (need_e + bmax_cell) * 1.05 (or rmin), ladder upward until all 120 ePhG pass!
    R0 = max((need_e + bmax_cell) * 1.05 if need_e else 0.0, rmin)
    cands = [force_R] if force_R is not None else [R0 * (1.05 ** k) for k in range(80)]
    U4, ELL4, aU, R_ok = None, None, None, None
    utries = []
    # Pre-convert record Q tuples once
    Q_tups = [[to_tuple(q) for q in Q] for Q in Qs_list]
    for R in cands:
        Rr = int(R * SC)
        okU, ell = kt4_u(Rr)
        aU_ = (Rr * Rr) // SC
        okph = False
        if okU:
            okph = True
            for i in range(K):
                fam = FAMOF11[tags[i]]
                eT = ePhGT(EW6BT, eCW6T(cRU, cIU, VU, pcU, fam, cs), aU_)
                if not posT4(recs[i]['rec']['D'], sh_tree(eT, Q_tups[i]))[0]:
                    okph = False
                    break
        utries.append([round(R, 6), bool(okU), bool(okph), [round(ell[0] / Rr, 4), round(ell[1] / Rr, 4)]])
        if okU and okph:
            U4 = dict(D4b, rR=[Rr], rI=[Rr])
            ELL4, aU, R_ok = ell, aU_, R
            break
    assert U4 is not None, ('no U4 radius passes ellOK4PPE + record disc tests', spread, utries[:12])

    # ---- Per-exponent tie constants (exF13) + additive tie constants (kac, kad, kaa, kab)
    LN = 2 ** 20
    L_arr = [LN] * 13
    D_arr = [int(Fr(LN) / (w1 ** e1 * q1 ** e2)) for e1, e2 in EXF13]
    assert all(d >= 1 and (w1 ** e1 * q1 ** e2) * d <= LN for (e1, e2), d in zip(EXF13, D_arr))
    KAC = int(Fr(2 * SC) / (q1 ** 12 * w1 ** 12))
    KAD = int(Fr(2 * SC) / (q1 ** 12 * w1 ** 28))
    KAA = int(Fr(2 * SC) / (q1 ** 30 * w1 ** 30))
    KAB = int(Fr(2 * SC) / (q1 ** 18 * w1 ** 18))
    kaps = [KAC, KAD, KAA, KAB]
    assert Fr(KAC) * q1 ** 12 * w1 ** 12 <= 2 * SC
    assert Fr(KAD) * q1 ** 12 * w1 ** 28 <= 2 * SC
    assert Fr(KAA) * q1 ** 30 * w1 ** 30 <= 2 * SC
    assert Fr(KAB) * q1 ** 18 * w1 ** 18 <= 2 * SC

    # ---- Pair verification + per-key minimal rectangle masks
    how = {}
    badp = []
    for i in range(K):
        for j in range(i + 1, K):
            m = pairMP_ok(rects[i], rects[j], tags[i], tags[j], L_arr, D_arr, kaps)
            if m is None:
                badp.append([i, j, recs[i]['kind'], recs[j]['kind'], recs[i]['idx'], recs[j]['idx']])
            else:
                how[m] = how.get(m, 0) + 1
    if badp:
        raise AssertionError(('PAIRS FAIL', len(badp), badp[:8]))
    SK = min_kmask_f4(rects, tags, L_arr, D_arr, kaps)
    how_m = {}
    for i in range(K):
        for j in range(i + 1, K):
            m = pairMP_ok(rects[i], rects[j], tags[i], tags[j], L_arr, D_arr, kaps, SK[tags[i]], SK[tags[j]])
            assert m is not None, ('mask fails pair', i, j)
            how_m[m] = how_m.get(m, 0) + 1

    def onl(a):
        return '[%s]' % ', '.join('true' if c in SK[a] else 'false' for c in range(7))

    ql = EM.qlean
    box6 = tuple(ql(x) for x in (w0, w1, q0, q1, t0, t1))
    base = os.path.join(outdir, *mod.split('.'))
    os.makedirs(base, exist_ok=True)

    # ---- Lean: UD.lean
    L = [
        'import NPAMMF1.PieceFMV4V2',
        'import NPTL1.CEEqV1',
        'import HKD.P43.Row',
        'import NPTL1.CertO43EV1',
        'import O3P1.TM4.U4ProvV1',
        '',
        EM.HDR,
        '/-! # %s.UD (npa_emit_fmv4_v1): ORDER-4 deviation-form u-tube of PieceFMV4S cell -/' % mod,
        '',
        'namespace %s' % mod,
        '',
        'open HA1.GK L8B.F1.Iv',
        '',
        'def csL : List NPAMMF1.CU4.Mono := [%s]' % ', '.join('⟨%d, %d, %d, %d, %d⟩' % m for m in cs),
        'def cs : List NPAMMF1.CU4.Mono := csL',
        '',
        'theorem hcs : NPAMMF1.CU4.csOK cs = true := by decide',
        '',
        'def u4pcL : List Int := %s' % EM.ilist(U4['pc']),
        'def u4hL : List Int := %s' % EM.ilist(U4['h']),
        'def u4VL : List (List Int) := %s' % EM.ilist2(U4['V']),
        'def u4YL : List (List Int) := %s' % EM.ilist2(U4['Y']),
        'def u4Y1L : List (List (List Int)) := %s' % EM.ilist3(U4['Y1']),
        '',
        'def D4 : HA1.GK.TM2.KDataT :=',
        '  { k := 3, n := 1, F := fun _ => CHTail.GK.csubst (NPAMMF1.CU4.shQ (NPAMMF1.CU4.qPoly (fun t => u4pcL.getD t 0) cs)) NPAMMF1.FFM.FUF,',
        '    pc := fun t => u4pcL.getD t 0, h := fun t => u4hL.getD t 0,',
        '    cR := fun j => (%s : List Int).getD j 0, cI := fun j => (%s : List Int).getD j 0,' % (EM.ilist(U4['cR']), EM.ilist(U4['cI'])),
        '    V := fun a t => (u4VL.getD a []).getD t 0,',
        '    rR := fun j => (%s : List Int).getD j 0, rI := fun j => (%s : List Int).getD j 0,' % (EM.ilist(U4['rR']), EM.ilist(U4['rI'])),
        '    Y := fun a c => (u4YL.getD a []).getD c 0,',
        '    Y1 := fun t a c => ((u4Y1L.getD t []).getD a []).getD c 0 }',
        '',
        'def ellL : List Int := %s' % EM.ilist(ELL4),
        'def ell : Nat → Int := fun a => ellL.getD a 0',
        '',
        'theorem hok : HKD.P43C.ellOK4PPE D4 ell = true := by decide +kernel',
        '',
        'theorem hUq : ∀ q : Nat → ℝ, HA1.GK.qOK D4.k D4.h q → ∀ w1 w2 : ℂ,',
        '    D4.toKDataA.inX q 0 (w1 - NPAMMF1.CU4.PcVal2 cs q) → D4.toKDataA.inX q 0 (w2 - NPAMMF1.CU4.PcVal2 cs q) →',
        '    NPAMMF1.FFM.FUF.eval (D4.toKDataA.envR q (fun _ => w1)) = 0 →',
        '    NPAMMF1.FFM.FUF.eval (D4.toKDataA.envR q (fun _ => w2)) = 0 → w1 = w2 :=',
        '  O3P1.TM4.U4.uuniq_of_ellOK4PPE D4 ell hok rfl NPAMMF1.FFM.FUF (NPAMMF1.CU4.PcVal2 cs)',
        '    (NPAMMF1.CU4.hsub2_U4 D4 cs NPAMMF1.FFM.FUF rfl rfl rfl)',
        '',
        'noncomputable def aU : Int := %d' % aU,
        '',
        'end %s' % mod,
        '',
        '#print axioms %s.hUq' % mod,
        '',
    ]
    open(os.path.join(base, 'UD.lean'), 'w').write('\n'.join(L).replace('\ndef ', '\nnoncomputable def '))

    # ---- Lean: B0..B<nb-1>.lean
    CERT = 'NPTL1.CO43E.certO43E'
    ELLPP = 'HKD.P43C.ellOK4E_of_ellOK4PPE'
    POS = 'HKD.T43K.posT43'
    KF = 'NPAMMF1.PFM4V2.kfF4X'
    nb = (K + batch - 1) // batch
    for b in range(nb):
        L = [
            'import %s.UD' % mod,
            '',
            EM.HDR,
            '/-! # %s.B%d (npa_emit_fmv4_v1): KT4E records %d .. %d (kfF4 incl. PFeB2, rectOK2) -/' % (
                mod, b, b * batch, min(K, (b + 1) * batch) - 1),
            '',
        ]
        for i in range(b * batch, min(K, (b + 1) * batch)):
            r = recs[i]
            kind = r['kind']
            a_ = tags[i]
            fam = FAMOF11[a_]
            D = D3s[i]
            Q = Qs_list[i]
            kc = kcs[i]
            rr = rects[i]
            spec = TB['kinds'][kind] if kind == 'PFeB2' else TX['kinds'][kind]
            rows = spec['rows']
            kill = spec['kills'][r['kill']]
            L += [
                'namespace %s.R%03d' % (mod, i),
                '',
                'open HA1.GK CHTail.GK %s' % mod,
                '',
                'noncomputable section',
                '',
                'abbrev kfR := %s ⟨%d, by decide⟩' % (KF, a_),
                '',
            ]
            for j, q in enumerate(Q):
                L.append('def Q%d : CE := %s' % (j, EM.ce_lean(to_tuple(q))))
            L += [
                'def QL : List CE := [Q0, Q1, Q2, Q3, Q4, Q5, Q6]',
                'def Qs : Nat → CE := fun j => QL.getD j (CE.cst 0 0)',
                '',
                'def pcL : List Int := %s' % EM.ilist(D['pc']),
                'def hL : List Int := %s' % EM.ilist(D['h']),
                'def cRL : List Int := %s' % EM.ilist(D['cR']),
                'def cIL : List Int := %s' % EM.ilist(D['cI']),
                'def VL : List (List Int) := %s' % EM.ilist2(D['V']),
                'def rRL : List Int := %s' % EM.ilist(D['rR']),
                'def rIL : List Int := %s' % EM.ilist(D['rI']),
                'def YL : List (List Int) := %s' % EM.ilist2(D['Y']),
                'def Y1L : List (List (List Int)) := %s' % EM.ilist3(D['Y1']),
                '',
                'def FL : List CE := [%s]' % ',\n  '.join(EM.ce_lean_sh(to_tuple(t)) for t in rows),
                '',
                'def D : HA1.GK.TM2.KDataT :=',
                '  { k := 3, n := 7, F := fun r => FL.getD r (CE.cst 0 0),',
                '    pc := fun t => pcL.getD t 0, h := fun t => hL.getD t 0,',
                '    cR := fun j => cRL.getD j 0, cI := fun j => cIL.getD j 0,',
                '    V := fun a t => (VL.getD a []).getD t 0,',
                '    rR := fun j => rRL.getD j 0, rI := fun j => rIL.getD j 0,',
                '    Y := fun a c => (YL.getD a []).getD c 0,',
                '    Y1 := fun t a c => ((Y1L.getD t []).getD a []).getD c 0 }',
                '',
                'def ellL : List Int := %s' % EM.ilist(r['ell_cend']),
                'def ell : Nat → Int := fun a => ellL.getD a 0',
                '',
                'def rlL : List Int := %s' % EM.ilist([x[0] for x in rr]),
                'def rhL : List Int := %s' % EM.ilist([x[1] for x in rr]),
                'def ilL : List Int := %s' % EM.ilist([x[2] for x in rr]),
                'def ihL : List Int := %s' % EM.ilist([x[3] for x in rr]),
                'def onL : List Bool := %s' % onl(a_),
                'def R : NPTL1.PT2.RectZ :=',
                '  ⟨fun c => onL.getD c false, fun c => rlL.getD c 0, fun c => rhL.getD c 0,',
                '   fun c => ilL.getD c 0, fun c => ihL.getD c 0⟩',
                '',
                'def KILL : CE := %s' % EM.ce_lean_sh(to_tuple(kill)),
                '',
                'theorem kfR_k : kfR.k = 3 := rfl',
                'theorem kfR_n : kfR.kd.n = 7 := rfl',
                '',
                'theorem cok : ∃ e : Nat → Int, %s.ok D e = true := by' % CERT,
                '  refine ⟨ell, ?_⟩',
                '  rw [%s_ok]' % CERT,
                '  exact %s D ell (by decide +kernel)' % ELLPP,
                '',
                'theorem ckR : kfR.k ≤ 3 := le_of_eq kfR_k',
                '',
                'theorem cTs : HRA1.RA.shapeOK D.toKDataA 3 D.pc D.h = true := by',
                '  decide +kernel',
                '',
                'theorem cTn : D.n = kfR.kd.n := by',
                '  rw [kfR_n]',
                '  rfl',
                '',
                'theorem cTF : ∀ r < D.n, D.F r = csubst (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs) (kfR.F r) :=',
                '  NPTL1.CEQ.rows_eq_of_all 7 (fun r => D.F r) (fun r => csubst (NPTL1.PT2.shF 3 7 3 Qs) (kfR.F r)) (by decide +kernel)',
                '',
                'theorem cnz : %s.nz D (csubst (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs) kfR.ex) = true ∧' % CERT,
                '    %s.nz D (csubst (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs) kfR.ey) = true :=' % CERT,
                '  ⟨by decide +kernel, by decide +kernel⟩',
                '',
                'theorem cnzL : %s.nz D (csubst (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs) kfR.eL) = true := by' % CERT,
                '  decide +kernel',
                '',
                'theorem killEq : csubst (NPTL1.PT2.shF 3 7 3 Qs) (kfR.kill %d) = KILL :=' % kc,
                '  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)',
                '',
                'theorem kpos : %s D KILL = true := by' % POS,
                '  decide +kernel',
                '',
                'theorem cP : %s.pos D (csubst (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs) (kfR.kill %d)) = true := by' % (CERT, kc),
                '  rw [%s_pos, kfR_k, kfR_n, killEq]' % CERT,
                '  exact kpos',
                '',
                'theorem ok : NPTL1.PT2.RecOK4 %s kfR 3 Qs D.pc D.h %d D :=' % (CERT, kc),
                '  ⟨cok, ckR, cTs, cTn, cTF, cnz, cnzL, cP⟩',
                '',
                'theorem cPh : %s.pos D (csubst (NPTL1.PT2.shF 3 7 3 Qs)' % CERT,
                '    (NPAMMF1.UFV.ePhG NPAMMF1.FFM.U4B.eW6b (NPAMMF1.FFM.U4B.eCW6 D4.toKDataA cs (NPAMMF1.FFM4.famF4 ⟨%d, by decide⟩)) aU)) = true := by' % a_,
                '  decide +kernel',
                '',
                'theorem rect : HKD.RectP2.rectOK2 D (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs) kfR.k kfR.kd.n R = true := by',
                '  decide +kernel',
                '',
                'theorem qT : NPTL1.PT.qchkK 3 D.pc D.h (NPAMMF1.FFM4.LF4 %s %s %s %s %s %s ⟨%d, by decide⟩)' % (box6 + (a_,)),
                '    (NPAMMF1.FFM4.HF4 %s %s %s %s %s %s ⟨%d, by decide⟩) = true := by' % (box6 + (a_,)),
                '  decide +kernel',
                '',
                'end',
                '',
                'end %s.R%03d' % (mod, i),
                '',
            ]
        open(os.path.join(base, 'B%d.lean' % b), 'w').write('\n'.join(L).replace('\ndef ', '\nnoncomputable def '))

    # ---- Lean: Piece.lean
    L = [
        '\n'.join('import %s.B%d' % (mod, b) for b in range(nb)),
        '',
        EM.HDR,
        '/-! # %s.Piece (npa_emit_fmv4_v1): high-band MM far singles-only piece over w [%s, %s], q [%s, %s], t [%s, %s] -/' % (
            mod, w0, w1, q0, q1, t0, t1),
        '',
        'namespace %s' % mod,
        '',
        'open HA1.GK L8B.F1.Iv HA1.GK.TM2 HRA1.RA NPAL1.RAG NPAMM1.FNR NPAMMF1.FFM4 NPAMMF1.PFM4V2 NPAMMF1.PPB',
        '',
        'noncomputable section',
        '',
        'def TL : List KDataT := [%s]' % ', '.join('R%03d.D' % i for i in range(K)),
        'def QsL : List (Nat → CE) := [%s]' % ', '.join('R%03d.Qs' % i for i in range(K)),
        'def RL : List NPTL1.PT2.RectZ := [%s]' % ', '.join('R%03d.R' % i for i in range(K)),
        'def tagL : List (Fin 11) := [%s]' % ', '.join(str(t) for t in tags),
        'def kcL : List Nat := [%s]' % ', '.join(str(k) for k in kcs),
        'def T : Fin %d → KDataT := fun i => TL.getD i.val R000.D' % K,
        'def Qs : Fin %d → Nat → CE := fun i => QsL.getD i.val R000.Qs' % K,
        'def R : Fin %d → NPTL1.PT2.RectZ := fun i => RL.getD i.val R000.R' % K,
        'def tag : Fin %d → Fin 11 := fun i => tagL.getD i.val 0' % K,
        'def kc : Fin %d → Nat := fun i => kcL.getD i.val 0' % K,
        'def cenT : Fin %d → Nat → Int := fun i => (T i).pc' % K,
        'def widT : Fin %d → Nat → Int := fun i => (T i).h' % K,
        '',
        'theorem okAll : ∀ i : Fin %d, NPTL1.PT2.RecOK4 %s (%s (tag i)) 3 (Qs i) (cenT i) (widT i) (kc i) (T i) :=' % (K, CERT, KF),
        '  fun i => match i with',
    ]
    L += ['  | ⟨%d, _⟩ => R%03d.ok' % (i, i) for i in range(K)]
    L += [
        '  | ⟨n + %d, h⟩ => absurd h (by omega)' % K,
        '',
        'theorem cPhAll : ∀ i : Fin %d, %s.pos (T i) (CHTail.GK.csubst (NPTL1.PT2.shF 3 7 3 (Qs i))' % (K, CERT),
        '    (NPAMMF1.UFV.ePhG NPAMMF1.FFM.U4B.eW6b (NPAMMF1.FFM.U4B.eCW6 D4.toKDataA cs (famF4 (tag i))) aU)) = true :=',
        '  fun i => match i with',
    ]
    L += ['  | ⟨%d, _⟩ => R%03d.cPh' % (i, i) for i in range(K)]
    L += [
        '  | ⟨n + %d, h⟩ => absurd h (by omega)' % K,
        '',
        'theorem cRAll : ∀ i : Fin %d, HKD.RectP2.rectOK2 (T i)' % K,
        '    (NPTL1.PT2.shF (%s (tag i)).k (%s (tag i)).kd.n 3 (Qs i)) (%s (tag i)).k (%s (tag i)).kd.n (R i) = true :=' % (KF, KF, KF, KF),
        '  fun i => match i with',
    ]
    L += ['  | ⟨%d, _⟩ => R%03d.rect' % (i, i) for i in range(K)]
    L += [
        '  | ⟨n + %d, h⟩ => absurd h (by omega)' % K,
        '',
        'theorem hqTAll : ∀ i : Fin %d, NPTL1.PT.qchkK 3 (cenT i) (widT i)' % K,
        '    (LF4 %s %s %s %s %s %s (tag i))' % box6,
        '    (HF4 %s %s %s %s %s %s (tag i)) = true :=' % box6,
        '  fun i => match i with',
    ]
    L += ['  | ⟨%d, _⟩ => R%03d.qT' % (i, i) for i in range(K)]
    L += [
        '  | ⟨n + %d, h⟩ => absurd h (by omega)' % K,
        '',
        'def LNL : List Int := %s' % EM.ilist(L_arr),
        'def LDL : List Int := %s' % EM.ilist(D_arr),
        'def Lf : Nat → Int := fun k => LNL.getD k 0',
        'def Df : Nat → Int := fun k => LDL.getD k 0',
        '',
        'def check (i j : Nat) : Bool :=',
        '  NPAMMF1.PPB.pairMP2 (RL.getD i R000.R) (RL.getD j R000.R) (decide (tagL.getD i 0 = tagL.getD j 0))',
        '    (commF4 (tagL.getD i 0) (tagL.getD j 0)) (%s (tagL.getD j 0)).sg (%s (tagL.getD j 0)).kd.n' % (KF, KF),
        '    (tieF4 Lf Df (tagL.getD i 0) (tagL.getD j 0)) (tieAF4 %d %d %d %d (tagL.getD i 0) (tagL.getD j 0))' % (KAC, KAD, KAA, KAB),
        '    (tiePF4 Lf Df (tagL.getD i 0) (tagL.getD j 0)) (pfeBF4 (tagL.getD i 0) (tagL.getD j 0))',
        '',
        'theorem pairsOK : pairsB %d check = true := by decide +kernel' % K,
        '',
        '/-- **the MM far high-band singles-only piece (`PieceFMV4S`)** -/',
        'def piece : RGK1.D3G.PieceC (CHTail.LC.LeadCoreS 1) :=',
        '  NPAMMF1.PFM4V2.pieceFM4S2 %s %s %s %s %s %s %s (by decide +kernel)' % ((CERT,) + box6),
        '    D4 cs hcs rfl rfl hUq (by decide +kernel) aU (by decide)',
        '    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)',
        '    Lf Df (by decide +kernel) (by decide +kernel)',
        '    %d %d %d %d (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)' % (KAC, KAD, KAA, KAB),
        '    %d tag kc T Qs cenT widT hqTAll okAll cPhAll R cRAll' % K,
        '    (fun i j h => pairs_of_pairsB %d check pairsOK i j h) (by norm_num)' % K,
        '',
        'end',
        '',
        'end %s' % mod,
        '',
        '#print axioms %s.piece' % mod,
        '',
    ]
    open(os.path.join(base, 'Piece.lean'), 'w').write('\n'.join(L).replace('\ndef ', '\nnoncomputable def '))

    rep = {
        'mod': mod,
        'box': [str(x) for x in (w0, w1, q0, q1, t0, t1)],
        'K': K,
        'U4': {'W': [W.real, W.imag], 'R': R_ok, 'spread': spread, 'aU': aU, 'ell': ELL4, 'cs_n': len(cs), 'cond': condU},
        'pairs': how,
        'pairs_mask': how_m,
        'mask': {KEYS11[a]: sorted(SK[a]) for a in sorted(SK)},
        'modules': ['%s.UD' % mod] + ['%s.B%d' % (mod, b) for b in range(nb)] + ['%s.Piece' % mod],
        'secs': round(time.time() - t_start, 2),
    }
    open(os.path.join(base, 'emit_report.json'), 'w').write(json.dumps(rep, indent=1) + '\n')
    print('EMITTED %s: K %d U4 R %.4g (spread %.4g) ell4/R [%.4g, %.4g] aU %d pairs %s mask_slots %d secs %.1f' % (
        mod, K, R_ok, spread, ELL4[0] / (R_ok * SC), ELL4[1] / (R_ok * SC), aU, how_m,
        sum(len(SK[t]) for t in tags), rep['secs']), flush=True)


if __name__ == '__main__':
    main()
