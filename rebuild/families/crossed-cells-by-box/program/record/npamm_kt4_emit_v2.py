import os as os_
ROOT_ = os_.path.abspath(__file__)
for _ in range(3):
    ROOT_ = os_.path.dirname(ROOT_)
import os
import sys
import json
import math
import time
from fractions import Fraction as Fr
sys.dont_write_bytecode = True
sys.setrecursionlimit(1000000)
sys.path.insert(0, ROOT_ + '/program/tree')
import npa_kt4_core_v1 as C4
sys.path.insert(0, ROOT_ + '/program/packed')
import kt4_ct4p_v1 as CT
sys.path.insert(0, ROOT_ + '/program/text')
import npa_emit_piece_v3 as E3
sys.path.insert(0, ROOT_ + '/program/order')
import kt43c_twin_v2 as KC
SC = 2 ** 80
TM = CT.T2
GA = E3.GA
UTB = E3.UTB
KEYS = ['PNa', 'PNb', 'PNeP', 'PNeM', 'PNf']
MENU8 = ['T2p', 'T2m', 'T3rep', 'T3rem', 'T3ab', 'S', 'TKp', 'TKm']
KORDER = {'PNa': ['T3rep', 'T3rem', 'T2p', 'T2m', 'TKp', 'T3ab', 'TKm', 'S'], 'PNb': ['T3rep', 'T3rem', 'TKp', 'T3ab', 'TKm', 'T2p', 'T2m', 'S'], 'PNeP': ['T3rep', 'T3rem', 'TKp', 'T3ab', 'TKm', 'T2p', 'T2m', 'S'], 'PNeM': ['T3rep', 'T3rem', 'TKp', 'T3ab', 'TKm', 'T2p', 'T2m', 'S'], 'PNf': ['T3rep', 'T3rem', 'T2p', 'T2m', 'T3ab', 'TKm', 'TKp', 'S']}
assert all((sorted(v) == sorted(MENU8) for v in KORDER.values()))
SG = [False, False, False, False, True, True, True]
D2 = 2 ** 20

def to_tuple(e):
    if e[0] in ('cst', 'var'):
        return tuple(e)
    return (e[0],) + tuple((to_tuple(x) for x in e[1:]))
LKR = 4

def sh_tree(t, Q):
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
        return (op, sh_tree(t[1], Q), sh_tree(t[2], Q))
    return (op, sh_tree(t[1], Q))

def d3_of(D):
    assert D['k'] == 4 and D['pc'][3] == 0 and (D['h'][3] == 0), 'D4 dummy parameter not zero'
    E = dict(D)
    E['k'] = 3
    E['pc'] = D['pc'][:3]
    E['h'] = D['h'][:3]
    E['V'] = [row[:3] for row in D['V']]
    E['Y1'] = D['Y1'][:3]
    return E

def canon_ell(D4, Q, rows):
    Qt = [KC.tup(q) for q in Q]
    n = D4['n']
    F = [KC.sh3q(KC.tup(r), Qt) for r in rows]
    D3 = {'k': 3, 'n': n, 'F': F, 'pc': D4['pc'][:3], 'h': D4['h'][:3], 'cR': D4['cR'], 'cI': D4['cI'], 'V': [row[:3] for row in D4['V']], 'rR': D4['rR'], 'rI': D4['rI'], 'Y': D4['Y'], 'Y1': D4['Y1'][:3]}
    slopes = [[KC.GA.slope3(D3['F'][i], 3 + j, 3 + n) for j in range(n)] for i in range(n)]
    _, Mm = KC.T2.parts(D3, slopes)
    rq = KC.rowq(D3, Mm, True, rows_canon=False)
    ell = [KC.cdiv(x, KC.SC) for x in rq]
    r = list(D4['rR']) + list(D4['rI'])
    return (ell, all((ell[a] < r[a] for a in range(2 * n))), max((ell[a] / max(r[a], 1) for a in range(2 * n))))

def envX(D):
    k, n = (D['k'], D['n'])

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
    if not all((x >= 0 for x in h)):
        return (False, None)
    re_, _ = val4(D, e)
    d = dev(re_, h)
    return (d < re_[0], (re_[0] - d) / max(abs(re_[0]), 1))

def nzT4(D, e):
    h = list(D['h'])
    if not all((x >= 0 for x in h)):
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

def boxes(w0, w1, q0, q1, t0, t1):

    def fl(x):
        return Fr(math.floor(x * D2), D2)

    def ce(x):
        return Fr(math.ceil(x * D2), D2)

    def iv(lo, hi):
        return '%s:%s' % (fl(lo), ce(hi))
    A = ','.join([iv(w0 ** 6, w1 ** 6), iv(q0 ** 6, q1 ** 6), iv(t0, t1)])
    B = ','.join([iv(w0 ** 2, w1 ** 2), iv(q0 ** 2, q1 ** 2), iv(t0, t1)])
    return (A, B)

def rect_of(D, Q, pad=8):
    h = list(D['h'])
    rr = []
    for c in range(7):
        e = ('add', ('var', 4 + c), Q[c])
        re_, im_ = val4(D, e)
        dr, di = (dev(re_, h), dev(im_, h))
        mr, mi = (max(pad, dr // 1000), max(pad, di // 1000))
        rr.append([re_[0] - dr - mr, re_[0] + dr + mr, im_[0] - di - mi, im_[0] + di + mi])
    return rr

def rect_ok(D, Q, rr):
    for c in range(7):
        lo, hi, il, ih = rr[c]
        for e in (eRL(c, lo), eRH(c, hi), eIL(c, il), eIH(c, ih)):
            if not posT4(D, sh_tree(e, Q))[0]:
                return False
    return True

def sepC(RA, RB, c, neg):
    a, b = (RA[c], RB[c])
    if neg:
        return a[1] < -b[1] or -b[0] < a[0] or a[3] < -b[3] or (-b[2] < a[2])
    return a[1] < b[0] or b[1] < a[0] or a[3] < b[2] or (b[3] < a[2])

def maxabs2R(R, c):
    x = R[c]
    return max(x[0] ** 2, x[1] ** 2) + max(x[2] ** 2, x[3] ** 2)

def minabs2R(R, c):
    x = R[c]
    return max(max(x[0], -x[1]), 0) ** 2 + max(max(x[2], -x[3]), 0) ** 2

def magok(RA, RB, c, c2, rev, ln, ld):
    if MAG2:
        if rev:
            return ln * ln * maxabs2R(RB, c2) < ld * ld * minabs2R(RA, c)
        return ln * ln * maxabs2R(RA, c) < ld * ld * minabs2R(RB, c2)
    if rev:
        return ln * maxabsR(RB, c2) < ld * minabsR(RA, c)
    return ln * maxabsR(RA, c) < ld * minabsR(RB, c2)

def maxabsR(R, c):
    x = R[c]
    return max(abs(x[0]), abs(x[1])) + max(abs(x[2]), abs(x[3]))

def minabsR(R, c):
    x = R[c]
    return max(max(max(x[0], -x[1]), 0), max(max(x[2], -x[3]), 0))

def commQ(a, b, c):
    return (a == 2 and b == 3 or (a == 3 and b == 2)) and 3 <= c <= 6
ALL7 = frozenset(range(7))

def pair_alts(RA, RB, a, b, ln, ld, kap):
    same = a == b
    alts = []
    C1 = [c for c in range(7) if (same or commQ(a, b, c)) and sepC(RA, RB, c, False)]
    C2 = [c for c in range(7) if (same or commQ(a, b, c)) and sepC(RA, RB, c, SG[c])]
    for c in C1:
        for c2 in C2:
            m = 1 << c | 1 << c2
            alts.append((m, m))
    t = E3.tieQ(a, b)
    if t is not None:
        c, c2, rev = t
        if 0 <= ln and 0 < ld:
            lnp, ldp = TIE6[TIE6K[a, b]] if TIE6 else (ln, ld)
            if magok(RA, RB, c, c2, rev, lnp, ldp):
                alts.append((1 << c, 1 << c2))
    if (a, b) in ((2, 3), (3, 2)) and maxabsR(RA, 2) + maxabsR(RB, 2) < kap:
        alts.append((1 << 2, 1 << 2))
    return frozenset(alts)

def ilist(xs):
    return '[' + ', '.join(('(%d)' % x for x in xs)) + ']'

def ilist2(xss):
    return '[' + ', '.join((ilist(xs) for xs in xss)) + ']'

def ilist3(xsss):
    return '[' + ', '.join((ilist2(xss) for xss in xsss)) + ']'
K3 = False
MASK = False
KMASK = False
REKILL = False
MAG2 = False
CANONE_CERT = os.environ.get('CANONE_CERT', 'NPTL1.CO43E.certO43E')
CANONE_CERT_MOD = os.environ.get('CANONE_CERT_MOD', 'NPTL1.CertO43EV1')
TIE6 = {}
TIE6K = {(0, 1): 0, (1, 0): 0, (0, 2): 1, (2, 0): 1, (0, 3): 1, (3, 0): 1, (0, 4): 2, (4, 0): 2, (2, 1): 3, (1, 2): 3, (3, 1): 3, (1, 3): 3, (4, 1): 4, (1, 4): 4, (4, 2): 5, (2, 4): 5, (4, 3): 5, (3, 4): 5}
