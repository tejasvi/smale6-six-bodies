import os as os_
ROOT_ = os_.path.abspath(__file__)
for _ in range(3):
    ROOT_ = os_.path.dirname(ROOT_)
import sys
import numpy as np
from fractions import Fraction as Fr
H = ROOT_ + '/program/cells/'
sys.path.insert(0, H)
import kind10_v1 as K10
import root_v2 as R2
import subplan_v1 as SP
PL, SD, P9, KEYS9, KEYS, size, UK = (R2.PL, R2.SD, R2.P9, R2.KEYS9, R2.KEYS, R2.size, R2.UK)
_common = R2.common_any
R2.common_any = lambda a, z, x: K10.common10(z, x) if a == 10 else _common(a, z, x)

class JobB(R2.Job2):

    @staticmethod
    def ck(g, a, b):
        return K10.ck10(g, a, b) if 10 in (a[0], b[0]) else SP.Root.ck(g, a, b)

    def charts(self, c):
        return [10] if c[0] == 'PNa' else R2.Job2.charts(self, c)

    def cand(self, c, V, x):
        return ([10] if size(PL.chart_of(10, V[c], x)) < 60 else []) if c[0] == 'PNa' else R2.Job2.cand(self, c, V, x)

    def zero(self, a, c, x1, start):
        if a != 10:
            return R2.Job2.zero(self, a, c, x1, start)
        x, V = start
        z = PL.chart_of(10, V[c], x)
        z, _ = SD.newt(K10.K10, 'PNa', x, z, 12)
        return None if z is None else SD.follow(K10.K10, 'PNa', x, x1, z, 0.001)[0]
if __name__ == '__main__':
    if sys.argv[8] != 'N1':
        P9.B.WALL.clear()
        PL.PARTNER.clear()
        assert not SD.WALL
    JobB(sys.argv[1], [Fr(v) for v in sys.argv[2:8]], sys.argv[8], sys.argv[9], int(sys.argv[10]) if len(sys.argv) > 10 else 6).run()
