import os as os_
ROOT_ = os_.path.abspath(__file__)
for _ in range(3):
    ROOT_ = os_.path.dirname(ROOT_)
import os
import sys
import json
import math
import time
import cmath
from fractions import Fraction as Fr
sys.dont_write_bytecode = True
sys.setrecursionlimit(1000000)
sys.path.insert(0, ROOT_ + '/program/double')
import npmp_ce_v1 as M
import npmp_core_v1 as C4
sys.path.insert(0, ROOT_ + '/program/packed')
import kt4_ct4p_v1 as CT
sys.path.insert(0, ROOT_ + '/program/order')
import kt43c_twin_v2 as KC
SC = 2 ** 80
TM = CT.T2
D2 = 2 ** 20
MENU8 = ['T2p', 'T2m', 'T3rep', 'T3rem', 'T3ab', 'S', 'TKp', 'TKm']
KORDER = ['T3rep', 'T3rem', 'T2p', 'T2m', 'TKp', 'TKm', 'T3ab', 'S']
SGC = [False, False, False, False, True, True, True]

def to_list(e):
    if e[0] in ('cst', 'var'):
        return list(e)
    return [e[0]] + [to_list(x) for x in e[1:]]

def to_tuple(e):
    if e[0] in ('cst', 'var'):
        return tuple(e)
    return (e[0],) + tuple((to_tuple(x) for x in e[1:]))

def box3_of(cell):
    w0, w1, q0, q1, t0, t1 = [Fr(x) for x in cell]

    def fl(x):
        return Fr(math.floor(x * D2), D2)

    def ce(x):
        return Fr(math.ceil(x * D2), D2)
    return ','.join(['%s:%s' % (fl(w0 ** 6), ce(w1 ** 6)), '%s:%s' % (fl(q0 ** 3), ce(q1 ** 3)), '%s:%s' % (fl(t0), ce(t1))])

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
    re_, im_ = val4(D, e)
    return dev(re_, h) < abs(re_[0]) or dev(im_, h) < abs(im_[0])

def sh4(n, Q):

    def sig(v):
        if v < 3:
            return ('var', v)
        if v < 3 + n:
            return ('add', ('var', v + 1), Q[v - 3])
        return M.Z0
    return sig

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

def member_tube(D4, rho_s):
    n = D4['n']
    E = dict(D4)
    E['n'] = n + 1
    E['cR'] = list(D4['cR']) + [0]
    E['cI'] = list(D4['cI']) + [0]
    E['rR'] = list(D4['rR']) + [rho_s]
    E['rI'] = list(D4['rI']) + [rho_s]
    k = len(D4['V'][0])
    E['V'] = [list(D4['V'][j]) for j in range(n)] + [[0] * k] + [list(D4['V'][n + j]) for j in range(n)] + [[0] * k]
    return E

def rect_member(Dm, Qm, pad=8):
    h = list(Dm['h'])
    sig = sh4(13, Qm)
    rr, ok = ([], True)
    for c in range(7):
        e = M.csubst(sig, M.zT(c))
        re_, im_ = val4(Dm, e)
        dr, di = (dev(re_, h), dev(im_, h))
        mr, mi = (max(pad, dr // 1000), max(pad, di // 1000))
        r = [re_[0] - dr - mr, re_[0] + dr + mr, im_[0] - di - mi, im_[0] + di + mi]
        for tr in (M.mRL(c, r[0]), M.mRH(c, r[1]), M.mIL(c, r[2]), M.mIH(c, r[3])):
            if not posT4(Dm, M.csubst(sig, tr))[0]:
                ok = False
        rr.append(r)
    return (rr, ok)

def sepC(RA, RB, c, neg):
    a, b = (RA[c], RB[c])
    if neg:
        return a[1] < -b[1] or -b[0] < a[0] or a[3] < -b[3] or (-b[2] < a[2])
    return a[1] < b[0] or b[1] < a[0] or a[3] < b[2] or (b[3] < a[2])

def self_sep(RP, RM):

    def anyc(RA, RB):
        return any((sepC(RA, RB, c, SGC[c]) for c in range(7)))
    return anyc(RP, RP) and anyc(RP, RM) and anyc(RM, RP) and anyc(RM, RM)

def eta_row():
    Dt = ('sub', ('mul', M.CQUARTER, ('mul', ('var', 14), ('var', 14))), ('var', 9))
    return ('sub', ('mul', ('var', 15), ('var', 15)), Dt)
sys.path.insert(0, ROOT_ + '/program/text')
import npa_tm2_gen_v1 as G
sys.path.insert(0, ROOT_ + '/program/tree')
import npa_tp_taylor_v1 as TT

def np_array(x):
    import numpy as np
    return np.array([float(v) for v in x])

def np_carray(x):
    import numpy as np
    return np.array([complex(v) for v in x])
