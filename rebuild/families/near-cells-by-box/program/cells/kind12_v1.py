import os as os_
ROOT_ = os_.path.abspath(__file__)
for _ in range(3):
    ROOT_ = os_.path.dirname(ROOT_)
import sys
H = ROOT_ + '/program/cells/'
sys.path.insert(0, H)
import kind10_v1 as K10
import kind11_v1 as K11
PL, SD, P9, ME, KEYS9, SC, B5 = (K10.PL, K10.SD, K10.P9, K10.ME, K10.KEYS9, K10.SC, K10.B5)
if len(KEYS9) == 12:
    KEYS9.append('PNa_B3E')
if len(B5) == 12:
    B5.append(0)
assert KEYS9[12] == 'PNa_B3E' and len(B5) == 13 and (B5[12] == 0)
S12 = K10.S10[:3] + (['mul', ['var', 6], ['var', 9]],) + K10.S10[4:]
if not getattr(ME, 'has12', False):
    _old = ME.specs

    def specs():
        S = _old()
        S[12] = S12
        return S
    ME.specs = specs
    ME.has12 = True
    _kd = ME.kd
    ME.kd = lambda a: 'MACW1.PO.kfE' if a == 12 else _kd(a)
_ch = PL.chart_of
PL.chart_of = lambda a, r, x: _ch(10 if a == 12 else a, r, x)

def ckoo(RA, RB):
    return 'rect' if any((P9.EM.sepC(RA, RB, c, False) for c in range(7))) and any((P9.EM.sepC(RA, RB, c, c in (4, 5, 6)) for c in range(7))) else None

def cky(g, A, B):
    if 12 not in (A[0], B[0]):
        return K11.ckx(g, A, B)
    if A[0] == B[0]:
        return ckoo(A[1], B[1])
    A, B = [(10,) + tuple(z[1:]) if z[0] == 12 else z for z in (A, B)]
    return K11.ckx(g, A, B)
