import os as os_
ROOT_ = os_.path.abspath(__file__)
for _ in range(3):
    ROOT_ = os_.path.dirname(ROOT_)
import sys, pickle, json, time
import numpy as np
from fractions import Fraction as Fr
H = ROOT_ + '/program/cells/'
sys.path.insert(0, H)
import root_v2 as R2
import tubes_v1 as TB
PL, PK, P9, SC, size = (R2.PL, R2.PK, R2.P9, R2.SC, R2.size)

class JobW(R2.Job2):

    def weight2(self):
        g, box, S, x = (self.g0, list(self.box), self.S, self.x0)
        todo, prs, out, why = (list(self.near), [], [], [])
        while todo:
            c = todo[0]
            d = PL.PARTNER.get(c)
            d = d if d in todo else None
            if d is None and len(todo) > 1:
                d = min(((PL.dist(self.V[c], self.V[y]), y) for y in todo if y != c))[1]
            prs.append(tuple(sorted((c, d))) if d else (c, None))
            todo = [y for y in todo if y not in (c, d)]
        p0, Hh = PK.box_grid([box[0] ** 6, box[2] ** 6, box[4]], [box[1] ** 6, box[3] ** 6, box[5]])
        for c, d in prs:
            if d is None:
                why.append('no partner %s%d' % c)
                continue
            zc, zd = (PL.chart_of(1, self.V[c], x), PL.chart_of(1, self.V[d], x))
            zd = min((zd, PL.flip(1, zd)), key=lambda u: np.max(np.abs(u - zc)))
            got = None
            tr = []
            for degs in PL.DEGS:
                K = PK.Kit(S[1][0], dict(zip(S[1][4], S[1][5])), self.root + '/kit', degs)
                t0 = time.time()
                try:
                    C, i1 = K.cert(p0, Hh, K.start(zc, zd))
                except Exception as ex:
                    tr.append((degs, 'exception ' + str(ex)[:80]))
                    continue
                if C is None:
                    tr.append((degs, i1.get('rc'), i1.get('worst')))
                    continue
                T, bad = TB.tubes(C, K.KL)
                tr.append((degs, 'zero' if i1.get('zero') else 'dmin %.1e' % (i1.get('dmin') or 9), bad or '%d tubes %d parts' % (len(T['tubes']), sum((t['parts'] for t in T['tubes']))), round(time.time() - t0)))
                if T is not None:
                    got = dict(cls=(c, d), C=C, T=T, degs=degs, info=i1)
                    break
            print('PAIR', c, d, 'chart sizes %.2f %.2f' % (size(zc), size(zd)), tr, flush=True)
            if got is None:
                why.append('pair %s%d' % c)
                continue
            miss = [(y, i) for y, e in self.base.items() for i, t in enumerate(got['T']['tubes']) if self.ck(g, e, (1, t['rect'], {})) is None]
            if miss:
                why.append('pair test %s%d: %d, %s' % (c + (len(miss), sorted(set((y for y, _ in miss)))[:6])))
                print('  failing pair tests', len(miss), miss[:12], flush=True)
            out.append(got)
        for i, a in enumerate(out):
            for b in out[i + 1:]:
                m = sum((self.ck(g, (1, s['rect'], {}), (1, t['rect'], {})) is None for s in a['T']['tubes'] for t in b['T']['tubes']))
                if m:
                    why.append('pairs against each other: %d' % m)
        return (out, why)
if __name__ == '__main__':
    if sys.argv[8] != 'N1':
        P9.B.WALL.clear()
        PL.PARTNER.clear()
        assert not R2.SD.WALL
    J = JobW(sys.argv[1], [Fr(v) for v in sys.argv[2:8]], sys.argv[8], sys.argv[9], 0)
    J.run()
    d = pickle.load(open(J.root + '/job.pkl', 'rb'))
    w, why = J.weight2()
    ok = not why and (not J.badbase) and (len(J.base) + 2 * len(w) == 120)
    d['w2'] = w
    d['w2ok'] = ok
    pickle.dump(d, open(J.root + '/job.pkl', 'wb'))
    print('W2JOB', J.name, 'OK' if ok else 'OPEN', 'classes', len(J.base), 'pairs', [(p['cls'], len(p['T']['tubes']), sum((t['parts'] for t in p['T']['tubes']))) for p in w], 'why', why, 'badbase', J.badbase[:3], 'secs', round(time.time() - J.t0))
