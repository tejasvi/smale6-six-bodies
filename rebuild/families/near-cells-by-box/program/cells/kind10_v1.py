import os as os_
ROOT_ = os_.path.abspath(__file__)
for _ in range(3):
    ROOT_ = os_.path.dirname(ROOT_)
import sys, json
import numpy as np
H = ROOT_ + '/program/cells/'
sys.path.insert(0, H)
import plan_v2 as PL
import seeds120_v1 as SD
P9, ME, KEYS9, SC = (PL.P9, PL.ME, PL.KEYS9, PL.SC)
B5 = ME.B5
if len(KEYS9) == 10:
    KEYS9.append('PNa_B3')
if len(B5) == 10:
    B5.append(0)
assert KEYS9[10] == 'PNa_B3' and len(KEYS9) == 11 and (len(B5) == 11) and (B5[10] == 0)
BT = json.load(open(ROOT_ + '/data/charts/BLOW_PNa_v4.json'))['kinds']['PNa']
S10 = (BT['rows'], BT['ex'], BT['ey'], BT['eL'], list(BT['kills']), [BT['kills'][n] for n in BT['kills']])
if not getattr(ME, 'has10', False):
    _old = ME.specs

    def specs():
        S = _old()
        S[10] = S10
        return S
    ME.specs = specs
    ME.has10 = True
    _kd = ME.kd
    ME.kd = lambda a: 'NPAMC1D.PB4.kfPNaB4' if a == 10 else _kd(a)
K10 = SD.B.G.Kind({'rows': S10[0], 'kills': {}, 'ex': ['var', 3], 'ey': ['var', 4]}, 3, 7, {})
_ch = PL.chart_of

def chart_of(a, r, x):
    if a != 10:
        return _ch(a, r, x)
    w, q, t = x
    W, Q = (w ** 6, q ** 6)
    e = (t ** 3 - 1j) / (t ** 3 + 1j)
    u2, u3, X, Y, c12, c13, c23 = r
    f = Q ** 4 * W ** 7 / e ** 2
    return np.array([u2 / W, u3, 1 / (X * f), X / Y, c12 / W, c13, X * W / c23])
PL.chart_of = chart_of

def to_plain(v):
    return np.array([v[0], v[1], 1 / v[2], 1 / (v[2] * v[3]), v[4], v[5], 1 / (v[2] * v[6])])

def common10(v, x):
    return SD.common('PNa', 0, to_plain(v), x)

def mn2(R, c):
    rl, rh, il, ih = R[c]
    return (0 if rl <= 0 <= rh else min(rl * rl, rh * rh)) + (0 if il <= 0 <= ih else min(il * il, ih * ih))

def mx2(R, c):
    rl, rh, il, ih = R[c]
    return max(rl * rl, rh * rh) + max(il * il, ih * ih)
TK = {1: 0, 2: 1, 3: 1, 4: 2}

def prod_b(RA, RB, b):
    k = TK[b]
    T1, T2 = (P9.E5._TC, P9.E5._TC2)
    ln, ld = (T1[0][k], T1[1][k])
    if not mn2(RA, 6) > 0:
        return None
    if 0 <= ln and 0 < ld and (ln * ln * (mx2(RA, 2) * mx2(RA, 6) * mx2(RB, 6)) < ld * ld * SC ** 6):
        return 'prod1'
    ln, ld = (T2[0][k], T2[1][k])
    if 0 <= ln and 0 < ld and (ln * ln * SC ** 6 < ld * ld * (mn2(RA, 2) * mn2(RA, 6) * mn2(RB, 6))):
        return 'prod2'
    return None

def ck10(g, A, B):
    if A[0] != 10:
        A, B = (B, A)
    b = 7 if B[0] == 9 else B[0]
    RA, RB = (A[1], B[1])
    if b == 10:
        return P9.check_pair(g, RA, RB, 0, 0)
    if 1 <= b <= 4:
        return prod_b(RA, RB, b)
    if b >= 7:
        if any((P9.rat_ok(RB, RA, t) for t in P9.rat_table(g, b, 0))):
            return 'ratio'
        hn, hd = (g['hn1'], g['hd1']) if b == 7 else (1, 1)
        return 'prod4U' if P9.B.prod4U_ok(RB, RA, hn, hd) else None
    return None
