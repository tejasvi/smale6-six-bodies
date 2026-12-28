import os as os_
ROOT_ = os_.path.abspath(__file__)
for _ in range(3):
    ROOT_ = os_.path.dirname(ROOT_)
import sys, os, json, pickle, time
import numpy as np
from fractions import Fraction as Fr
H = ROOT_ + '/program/cells/'
sys.path.insert(0, H)
import plan_v2 as PL
P9, ME, SD, PK, KEYS9, SC = (PL.P9, PL.ME, PL.SD, PL.PK, PL.KEYS9, PL.SC)
LOOK, FIRST, OWN = (os.environ.get('SUB_LOOK') == '1', os.environ.get('SUB_FIRST') == '1', os.environ.get('SUB_OWN', ''))
UKS = (1, 2, 7)

def centre(b):
    return [float((b[2 * i] + b[2 * i + 1]) / 2) for i in range(3)]

def cut(b, d):
    m = (b[2 * d] + b[2 * d + 1]) / 2
    x, y = (list(b), list(b))
    x[2 * d + 1] = m
    y[2 * d] = m
    return (tuple(x), tuple(y))

class Root:

    def __init__(self, root, box, maxd):
        self.root, self.box, self.maxd = (root, tuple(box), maxd)
        self.S = ME.specs()
        pl = pickle.load(open(root + '/plan.pkl', 'rb'))
        self.pl = pl
        sd = json.load(open(root + '/seeds120.json'))
        x = sd['point']
        self.x0 = x
        Z = {(k, int(i)): np.array([complex(float(a), float(b)) for a, b in v]) for k, d in sd['zeros'].items() for i, v in d.items()}
        self.V = {c: SD.common(c[0], c[1], v, x) for c, v in Z.items()}
        near = set((tuple(c) for c in pl['plan']['left']))
        for f in pl['plan']['fail']:
            a, b = (tuple(f[0]), tuple(f[2]))
            q = [y for y in (a, b) if y in PL.PARTNER]
            near |= set(q) if q else {a, b}
        near |= {PL.PARTNER[c] for c in near if c in PL.PARTNER}
        self.near = sorted(near)
        self.base = {}
        for c, a, d in pl['entries']:
            if c in near:
                continue
            if 'pair' in d:
                R = pl['pairs'][d['pair']]['R']['mem'][d['s']]['rect']
            else:
                f = d.get('file') or '%s/wbc/cert/%s_%d_%s.json' % (root, KEYS9[a], c[1], 'W0' if d['result'] == 'whole_8585' else 'W1')
                d['file'] = f
                R = ME.PR.rects(ME.PR.cert_record(json.load(open(f)))[0])
            self.base[c] = (a, R, d)
        self.g0 = P9.setup(*self.box)
        B = sorted(self.base)
        self.badbase = [(a, b) for i, a in enumerate(B) for b in B[i + 1:] if self.ck(self.g0, self.base[a], self.base[b]) is None]
        prs, todo = ([], list(self.near))
        while todo:
            c = todo[0]
            d = PL.PARTNER.get(c)
            d = d if d in todo else None
            prs.append((c, d))
            todo = [y for y in todo if y not in (c, d)]
        self.prs = prs
        self.kits = {}
        self.boxes, self.left, self.n = ([], [], 0)
        self.KP = {}

    @staticmethod
    def ck(g, a, b):
        return P9.check_pair(g, a[1], b[1], a[0], b[0]) if a[0] <= b[0] else P9.check_pair(g, b[1], a[1], b[0], a[0])

    def zero(self, a, c, x1, start):
        x, V = start
        key = KEYS9[a].split('_')[0]
        z = PL.chart_of(a, V[c], x)
        if a not in self.KP:
            self.KP[a] = SD.KU[key] if a in (7, 8, 9) else SD.KP[key]
        z, _ = SD.newt(self.KP[a], key, x, z, 12)
        if z is None:
            return None
        z, n, sm = SD.follow(self.KP[a], key, x, x1, z, 0.001)
        return z

    def solve(self, b, depth, start, test=False):
        x1 = centre(b)
        g = P9.setup(*b)
        got, pairs, why = ({}, [], [])
        self.n += 1
        V1 = dict(start[1])
        for c in self.near:
            sz = sorted(((float(np.max(np.abs(PL.chart_of(a, start[1][c], start[0])))), a) for a in UKS))
            z = None
            for _, a in sz:
                z = self.zero(a, c, x1, start)
                if z is not None:
                    V1[c] = common_of(a, z, x1)
                    break
            if z is None:
                return False if test else self.split(b, depth, start, 'lost %s%d' % c)
        for c, d in self.prs:
            cl = [y for y in (c, d) if y]
            ent = {}
            for y in cl:
                for _, a in sorted(((float(np.max(np.abs(PL.chart_of(a, V1[y], x1)))), a) for a in UKS)):
                    if y[0] == 'PNb' and str(a) in OWN:
                        continue
                    e, tr = PL.single(a, PL.chart_of(a, V1[y], x1), list(b), self.root, 'S%d_%d_%s_%d' % (self.n, a, y[0], y[1]), self.S)
                    if e and all((self.ck(g, e, self.base[q]) is not None for q in self.base)):
                        ent[y] = e
                        break
                    if e and FIRST:
                        break
                if y not in ent:
                    break
            if len(ent) == len(cl) and (d is None or self.ck(g, ent[c], ent[d]) is not None):
                got.update(ent)
                continue
            if test:
                return False
            if d is None:
                return self.split(b, depth, (x1, V1), 'no record %s%d' % c)
            if LOOK and depth < self.maxd and all((self.solve(u, depth + 1, (x1, V1), True) for u in cut(b, self.direction(b, (x1, V1))))):
                return self.split(b, depth, (x1, V1), 'both halves without a pair')
            ok, zero = (False, False)
            for degs, a in [(dg, a) for dg in PL.DEGS for _, a in sorted(((max((float(np.max(np.abs(PL.chart_of(a, V1[y], x1)))) for y in cl)), a) for a in UKS))]:
                if (a, degs) not in self.kits:
                    self.kits[a, degs] = PK.Kit(self.S[a][0], dict(zip(self.S[a][4], self.S[a][5])), self.root + '/kit', degs)
                K = self.kits[a, degs]
                e = 6
                p0, Hh = PK.box_grid([b[0] ** e, b[2] ** e, b[4]], [b[1] ** e, b[3] ** e, b[5]])
                zc, zd = (PL.chart_of(a, V1[c], x1), PL.chart_of(a, V1[d], x1))
                zd = min((zd, PL.flip(a, zd)), key=lambda u: np.max(np.abs(u - zc)))
                try:
                    CC, i1 = K.cert(p0, Hh, K.start(zc, zd))
                    R = K.records(CC) if CC is not None and (not i1.get('zero')) else None
                except Exception:
                    CC = R = None
                    i1 = {}
                zero = zero or bool(i1.get('zero')) or (CC is not None and R is None and ((i1.get('dmin') or 9) < 0.001))
                if R is None:
                    continue
                m1 = np.array([complex(R['mem'][1]['DC']['cR'][j], R['mem'][1]['DC']['cI'][j]) / SC for j in range(7)])
                nr = lambda u: min(np.max(np.abs(u - m1)), np.max(np.abs(PL.flip(a, u) - m1)))
                s = 1 if nr(zc) <= nr(zd) else -1
                k = len(pairs)
                ent = {y: (a, R['mem'][q]['rect'], {'result': 'pair', 'kill': 'whole' if R['mem'][q]['parts'] == 1 else 'parts_%d' % R['mem'][q]['parts'], 'pair': k, 's': q}) for y, q in ((c, s), (d, -s))}
                if self.ck(g, ent[c], ent[d]) is None:
                    continue
                pairs.append(dict(a=a, C=CC, R=R, cls=(c, d)))
                got.update(ent)
                ok = True
                break
            if not ok:
                return self.split(b, depth, (x1, V1), 'pair %s%d' % c + (' D=0' if zero else ''))
        N = sorted(got)
        bad = [(p, q) for p in N for q in self.base if self.ck(g, got[p], self.base[q]) is None] + [(p, q) for i, p in enumerate(N) for q in N[i + 1:] if self.ck(g, got[p], got[q]) is None]
        if test:
            return not bad
        if bad:
            return self.split(b, depth, (x1, V1), 'pair test %s' % str(bad[:2]))
        self.boxes.append(dict(box=b, near=[(c, got[c][0], got[c][2]) for c in N], pairs=pairs, depth=depth))

    def split(self, b, depth, start, why):
        if depth >= self.maxd:
            self.left.append((b, why))
            return
        for u in cut(b, self.direction(b, start)):
            self.solve(u, depth + 1, start)

    def direction(self, b, start):
        best = None
        for d in (2, 0, 1):
            s = 0.0
            for c in self.near:
                for u in cut(b, d):
                    z = self.zero(7 if np.max(np.abs(start[1][c])) > 4 else 2, c, centre(u), start)
                    if z is not None:
                        s = max(s, float(np.max(np.abs(z - PL.chart_of(7 if np.max(np.abs(start[1][c])) > 4 else 2, start[1][c], start[0])))))
            if best is None or s > best[0] * 1.15:
                best = (s, d)
        return best[1]

def common_of(a, z, x):
    return SD.common('PNb', 0, z, x) if a == 1 else SD.common('PNeP', 0, z, x) if a == 2 else SD.common('PNeP', 0, SD.to_pl('PNeP', z), x)

def main():
    root = sys.argv[1]
    box = [Fr(v) for v in sys.argv[2:8]]
    t0 = time.time()
    R = Root(root, box, int(sys.argv[8]) if len(sys.argv) > 8 else 5)
    if not R.badbase:
        R.solve(R.box, 0, (R.x0, R.V))
    ok = not R.left and (not R.badbase)
    J = dict(root=os.path.basename(root), ok=ok, near=R.near, badbase=R.badbase, boxes=len(R.boxes), depths=sorted(set((b['depth'] for b in R.boxes))), pairs=sum((len(b['pairs']) for b in R.boxes)), left=[([str(v) for v in b], w) for b, w in R.left], tried=R.n, secs=round(time.time() - t0))
    json.dump(J, open(root + '/sub.json', 'w'), default=str)
    pickle.dump(dict(sub=J, base=[(c, a, d) for c, (a, _, d) in sorted(R.base.items())], basepairs=R.pl['pairs'], boxes=R.boxes), open(root + '/sub.pkl', 'wb'))
    print('SUB', J['root'], 'OK' if ok else 'OPEN', 'near', len(R.near), 'boxes', J['boxes'], 'depths', J['depths'], 'pairs', J['pairs'], 'left', len(R.left), sorted(set((w[:60] for _, w in R.left)))[:4], 'badbase', R.badbase[:3], 'tried', R.n, 'secs', J['secs'])
if __name__ == '__main__':
    main()
