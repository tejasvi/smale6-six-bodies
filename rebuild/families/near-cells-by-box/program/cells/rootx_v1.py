import os as os_
ROOT_ = os_.path.abspath(__file__)
for _ in range(3):
    ROOT_ = os_.path.dirname(ROOT_)
import sys, os, pickle, time
import numpy as np
from fractions import Fraction as Fr
H = ROOT_ + '/program/cells/'
sys.path.insert(0, H)
import kind10_v1 as K10
import kind11_v1 as K11
import rootb_v1 as RB
import root_v2 as R2
import w2_root_v2 as W2
PL, SD, P9, KEYS, size, UK = (R2.PL, R2.SD, R2.P9, R2.KEYS, R2.size, R2.UK)
_common = R2.common_any
R2.common_any = lambda a, z, x: K11.common11(z, x) if a == 11 else _common(a, z, x)
NEAR = set((x for x in os.environ.get('NEAR', '').split(',') if x))

class JobX(RB.JobB, W2.JobW):
    slot = 'N1'

    @staticmethod
    def ck(g, a, b):
        return K11.ckx(g, a, b)

    def cert(self, c, a):
        return None if '%s_%d' % c in NEAR else RB.JobB.cert(self, c, a)

    def order(self, c, V, x, lim):
        own = KEYS.index(c[0])
        ks = (1, 2, 3, 4, UK) if self.slot == 'N1' else (1, 2, 3, 4, 11)
        sz = sorted(((size(PL.chart_of(a, V[c], x)), a) for a in ks))
        return (own, [a for s, a in sz if s < lim])

    def charts(self, c):
        if c[0] == 'PNa':
            return [10]
        if self.slot == 'N1':
            return RB.JobB.charts(self, c)
        own, by = self.order(c, self.V, self.x0, 40)
        so = size(PL.chart_of(own, self.V[c], self.x0))
        return list(dict.fromkeys(([own] if so < 6 else [11] if 11 in by else []) + ([11] if 11 in by else []) + ([own] if so < 40 else []) + by))[:5]

    def cand(self, c, V, x):
        if c[0] == 'PNa' or self.slot == 'N1':
            return RB.JobB.cand(self, c, V, x)
        own, by = self.order(c, V, x, 60)
        return list(dict.fromkeys(([11] if 11 in by else []) + by))

    def zero(self, a, c, x1, start):
        if a != 11:
            return RB.JobB.zero(self, a, c, x1, start)
        x, V = start
        z = PL.chart_of(11, V[c], x)
        z, _ = SD.newt(K11.K11, 'PNeM', x, z, 12)
        return None if z is None else SD.follow(K11.K11, 'PNeM', x, x1, z, 0.001)[0]
if __name__ == '__main__':
    slot = sys.argv[8]
    JobX.slot = slot
    md = int(sys.argv[10]) if len(sys.argv) > 10 else 0
    w2 = len(sys.argv) > 11 and sys.argv[11] == '1'
    t0 = time.time()
    if slot != 'N1':
        P9.B.WALL.clear()
        PL.PARTNER.clear()
        assert not SD.WALL
    J = JobX(sys.argv[1], [Fr(v) for v in sys.argv[2:8]], slot, sys.argv[9], 0 if w2 else md)
    J.run()
    d = pickle.load(open(J.root + '/job.pkl', 'rb'))
    w, why = ([], []) if d['job']['ok'] else J.weight2() if w2 else ([], ['boxes left %d' % len(J.left)])
    ok = d['job']['ok'] or (w2 and (not why) and (not J.badbase) and (len(J.base) + 2 * len(w) == 120))
    if d['job']['ok']:
        w = []
    d['w2'] = w
    d['w2ok'] = ok
    pickle.dump(d, open(J.root + '/job.pkl', 'wb'))
    K = {}
    [K.__setitem__(P9.KEYS9[e[0]], K.get(P9.KEYS9[e[0]], 0) + 1) for e in J.base.values()]
    print('XJOB', J.name, 'OK' if ok else 'OPEN', 'classes', len(J.base), K, 'boxes', len(d['boxes']) if d['job']['ok'] else 0, 'pairs2', [(p['cls'], len(p['T']['tubes'])) for p in w], 'near', J.near, 'why', why[:4], sorted(set((q[:60] for _, q in J.left)))[:3], 'badbase', J.badbase[:3], 'secs', round(time.time() - t0))
