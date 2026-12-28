import os as os_
ROOT_ = os_.path.abspath(__file__)
for _ in range(3):
    ROOT_ = os_.path.dirname(ROOT_)
import sys
import numpy as np
H = ROOT_ + '/program/cells/'
sys.path.insert(0, H)
import kind10_v1 as K10
import macm1_trees_v1 as MM
PL, SD, P9, ME, KEYS9, SC, B5 = (K10.PL, K10.SD, K10.P9, K10.ME, K10.KEYS9, K10.SC, K10.B5)
if len(KEYS9) == 11:
    KEYS9.append('PNeM_B2M')
if len(B5) == 11:
    B5.append(3)
assert KEYS9[11] == 'PNeM_B2M' and len(B5) == 12 and (B5[11] == 3)

def flip_one(t):
    if isinstance(t, list):
        return ['cst', SC, 0] if t[0] == 'cst' and t[1] == -SC and (t[2] == 0) else [flip_one(x) for x in t]
    return t
if not getattr(ME, 'has11', False):
    _old = ME.specs

    def specs():
        S = _old()
        m = MM.tl_menu()
        S[11] = (MM.rows(), S[9][1], flip_one(S[9][2]), S[9][3], list(m), list(m.values()))
        return S
    ME.specs = specs
    ME.has11 = True
    _kd = ME.kd
    ME.kd = lambda a: 'MACW1.KMN.kfMN' if a == 11 else _kd(a)
K11 = SD.B.G.Kind({'rows': MM.rows(), 'kills': {}, 'ex': ['var', 3], 'ey': ['var', 4]}, 3, 7, {})
_ch = PL.chart_of

def chart_of(a, r, x):
    if a != 11:
        return _ch(a, r, x)
    w, q, t = x
    W = w ** 6
    u2, u3, X, Y, c12, c13, c23 = r
    z2, z3, z4, z5, z6 = ((-X / u2 - 1) / W ** 2, Y / u3, c12, c13, c23 / W)
    r2 = z4 ** 2
    return np.array([u2 / W, u3, z2 * r2, (z3 - 1) * r2, 1 / r2, z5 / z4, z6 / z4])
PL.chart_of = chart_of
_flip = PL.flip
PL.flip = lambda a, z: z if a == 11 else _flip(a, z)

def common11(v, x):
    q = np.sqrt(1 / v[4])
    return SD.common('PNeM', 0, np.array([v[0], v[1], v[4] * v[2], 1 + v[4] * v[3], q, q * v[5], q * v[6]]), x)

def ckx(g, A, B):
    if 11 not in (A[0], B[0]):
        return K10.ck10(g, A, B) if 10 in (A[0], B[0]) else P9.check_pair(g, A[1], B[1], A[0], B[0]) if A[0] <= B[0] else P9.check_pair(g, B[1], A[1], B[0], A[0])
    if A[0] != 11:
        A, B = (B, A)
    RA, RB, b = (A[1], B[1], B[0])
    if b == 11:
        return 'rect' if any((P9.EM.sepC(RA, RB, c, False) for c in range(7))) else None
    if b in (7, 8, 9):
        return None
    b = 0 if b == 10 else b
    if any((P9.rat_ok(RA, RB, t) for t in P9.rat_table(g, 7, b))):
        return 'ratio'
    hn, hd = (1, 1) if b in (2, 3) else (g['hn1'], g['hd1'])
    return 'prod4U' if P9.B.prod4U_ok(RA, RB, hn, hd) else None
