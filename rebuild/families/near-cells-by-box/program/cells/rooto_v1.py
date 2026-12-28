import os as os_
ROOT_ = os_.path.abspath(__file__)
for _ in range(3):
    ROOT_ = os_.path.dirname(ROOT_)
import sys, os, pickle, time
from fractions import Fraction as Fr
H = ROOT_ + '/program/cells/'
sys.path.insert(0, H)
import kind10_v1 as K10
import kind11_v1 as K11
import kind12_v1 as K12
import rootx_v1 as RX
PL, SD, P9, R2, size = (RX.PL, RX.SD, RX.P9, RX.R2, RX.size)
_common = R2.common_any
R2.common_any = lambda a, z, x: _common(10 if a == 12 else a, z, x)

class JobO(RX.JobX):

    @staticmethod
    def ck(g, a, b):
        return K12.cky(g, a, b)

    def charts(self, c):
        return [10, 12] if c[0] == 'PNa' else RX.JobX.charts(self, c)

    def cand(self, c, V, x):
        k = RX.JobX.cand(self, c, V, x)
        return k + [12] if c[0] == 'PNa' and k == [10] else k

    def zero(self, a, c, x1, start):
        return RX.JobX.zero(self, 10 if a == 12 else a, c, x1, start)
if __name__ == '__main__':
    slot = sys.argv[8]
    JobO.slot = slot
    md = int(sys.argv[10]) if len(sys.argv) > 10 else 0
    w2 = len(sys.argv) > 11 and sys.argv[11] == '1'
    t0 = time.time()
    if slot != 'N1':
        P9.B.WALL.clear()
        PL.PARTNER.clear()
        assert not SD.WALL
    J = JobO(sys.argv[1], [Fr(v) for v in sys.argv[2:8]], slot, sys.argv[9], 0 if w2 else md)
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
    print('XJOB', J.name, 'OK' if ok else 'OPEN', 'classes', len(J.base), K, 'boxes', len(d['boxes']) if d['job']['ok'] else 0, 'pairs2', [(p['cls'], len(p['T']['tubes'])) for p in w], 'near', J.near, 'why', why[:4], sorted(set((q[:60] for _, q in J.left)))[:3], 'escape', [c for c, e in sorted(J.base.items()) if e[0] == 12], 'secs', round(time.time() - t0))
