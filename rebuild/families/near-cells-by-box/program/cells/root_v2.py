import os as os_
ROOT_ = os_.path.abspath(__file__)
for _ in range(3):
    ROOT_ = os_.path.dirname(ROOT_)
import sys, os
import numpy as np
from fractions import Fraction as Fr
H = ROOT_ + '/program/cells/'
sys.path.insert(0, H)
import root_v1 as R1
import subplan_v1 as SP
PL, SD, P9, PK, KEYS9, SC, UK, KEYS, size = (R1.PL, R1.SD, R1.P9, R1.PK, R1.KEYS9, R1.SC, R1.UK, R1.KEYS, R1.size)
inv0 = lambda z: np.concatenate([z[:2], 1 / z[2:4], z[4:]])

def common_any(a, z, x):
    if a == 0:
        return SD.common('PNa', 0, inv0(z), x)
    if a in (3, 4):
        return SD.common(KEYS[a], 0, z, x)
    return SP.common_of(a, z, x)

class Job2(R1.Job):

    def cand(self, c, V, x):
        own = KEYS.index(c[0])
        sz = sorted(((size(PL.chart_of(a, V[c], x)), a) for a in dict.fromkeys((1, 2, UK, own))))
        return [a for s, a in sz if s < 60]

    def zero(self, a, c, x1, start):
        x, V = start
        key = KEYS9[a].split('_')[0]
        z = PL.chart_of(a, V[c], x)
        if z is None or size(z) > 1000.0:
            return None
        if a not in self.KP:
            self.KP[a] = SD.KU[key] if a in (7, 8, 9) else SD.KP[key]
        if a == 0:
            z = inv0(z)
        z, _ = SD.newt(self.KP[a], key, x, z, 12)
        if z is None:
            return None
        z, n, sm = SD.follow(self.KP[a], key, x, x1, z, 0.001)
        return z if z is None or a else inv0(z)

    def solve(self, b, depth, start):
        x1 = SP.centre(b)
        g = P9.setup(*b)
        got, pairs = ({}, [])
        self.n += 1
        V1 = dict(start[1])
        for c in self.near:
            z = None
            for a in self.cand(c, start[1], start[0]):
                z = self.zero(a, c, x1, start)
                if z is not None:
                    V1[c] = common_any(a, z, x1)
                    break
            if z is None:
                return self.split(b, depth, start, 'lost %s%d' % c)
        for c, d in self.prs:
            cl = [y for y in (c, d) if y]
            ent = {}
            for y in cl:
                for a in self.cand(y, V1, x1):
                    e, tr = PL.single(a, PL.chart_of(a, V1[y], x1), list(b), self.root, 'S%d_%d_%s_%d' % (self.n, a, y[0], y[1]), self.S)
                    if e and all((self.ck(g, e, self.base[q]) is not None for q in self.base)):
                        ent[y] = e
                        break
                    self.log.setdefault('%s_%d' % y, []).append(('box %d' % self.n, a, tr[-1][1:] if tr else None, 'pair test' if e else ''))
                if y not in ent:
                    break
            if len(ent) == len(cl) and (d is None or self.ck(g, ent[c], ent[d]) is not None):
                got.update(ent)
                continue
            if d is None:
                return self.split(b, depth, (x1, V1), 'no record %s%d' % c)
            r = self.pair(b, c, d, V1, x1, g)
            if not r:
                return self.split(b, depth, (x1, V1), 'pair %s%d' % c)
            e, p, zero = r
            k = len(pairs)
            pairs.append(p)
            [e[y][2].update(pair=k) for y in e]
            got.update(e)
        N = sorted(got)
        bad = [(p, q) for p in N for q in self.base if self.ck(g, got[p], self.base[q]) is None] + [(p, q) for i, p in enumerate(N) for q in N[i + 1:] if self.ck(g, got[p], got[q]) is None]
        if bad:
            return self.split(b, depth, (x1, V1), 'pair test %s' % str(bad[:2]))
        self.boxes.append(dict(box=b, near=[(c, got[c][0], got[c][2]) for c in N], pairs=pairs, depth=depth))

    def split(self, b, depth, start, why):
        if depth >= self.maxd:
            self.left.append((b, why))
            return
        best = None
        for d in (2, 0, 1):
            s = 0.0
            for c in self.near:
                k = self.cand(c, start[1], start[0])
                if not k:
                    continue
                for u in SP.cut(b, d):
                    z = self.zero(k[0], c, SP.centre(u), start)
                    if z is not None:
                        s = max(s, float(np.max(np.abs(z - PL.chart_of(k[0], start[1][c], start[0])))))
            if best is None or s > best[0] * 1.15:
                best = (s, d)
        for u in SP.cut(b, best[1]):
            self.solve(u, depth + 1, start)
if __name__ == '__main__':
    Job2(sys.argv[1], [Fr(v) for v in sys.argv[2:8]], sys.argv[8], sys.argv[9], int(sys.argv[10]) if len(sys.argv) > 10 else 5).run()
