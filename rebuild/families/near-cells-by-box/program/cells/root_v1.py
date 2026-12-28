import os as os_
ROOT_ = os_.path.abspath(__file__)
for _ in range(3):
    ROOT_ = os_.path.dirname(ROOT_)
import sys, os, json, pickle, time
import numpy as np
from fractions import Fraction as Fr
H = ROOT_ + '/program/cells/'
sys.path.insert(0, H)
import subplan_v1 as SP
PL = SP.PL
P9, ME, SD, PK, KEYS9, SC = (PL.P9, PL.ME, PL.SD, PL.PK, PL.KEYS9, PL.SC)
M = ROOT_ + '/data/start/'
KEYS = ['PNa', 'PNb', 'PNeP', 'PNeM', 'PNf']
UK = 9
SP.UKS = (1, 2, UK)

def size(z):
    return float(np.max(np.abs(z))) if z is not None and np.all(np.isfinite(z)) else 1000000000.0

class Job(SP.Root):

    def __init__(self, name, box, slot, work, maxd):
        self.root = os.path.join(work, name)
        os.makedirs(self.root + '/wbc/cert', exist_ok=True)
        os.makedirs(self.root + '/kit', exist_ok=True)
        self.name, self.box, self.maxd, self.S = (name, tuple(box), maxd, ME.specs())
        x1 = [float((box[2 * i] + box[2 * i + 1]) / 2) for i in range(3)]
        self.x0 = x1
        self.t0 = time.time()
        f = self.root + '/seeds120.json'
        if not os.path.exists(f):
            sys.argv = ['seeds120', M + 'bulk/seeds/conv_%s_M.json' % slot] + [repr(v) for v in x1] + [f]
            SD.main()
        sd = json.load(open(f))
        assert sd['complete'], ('seeds', sd['left'])
        Z = {(k, int(i)): np.array([complex(float(a), float(b)) for a, b in v]) for k, d in sd['zeros'].items() for i, v in d.items()}
        self.V = {c: SD.common(c[0], c[1], v, x1) for c, v in Z.items()}
        assert len(self.V) == 120
        self.g0 = P9.setup(*self.box)
        self.kits, self.KP, self.boxes, self.left, self.n, self.log, self.E = ({}, {}, [], [], 0, {}, {})

    def charts(self, c):
        own = KEYS.index(c[0])
        wall = c[0] in P9.B.WALL and c[1] in P9.B.WALL[c[0]]
        sz = sorted(((size(PL.chart_of(a, self.V[c], self.x0)), a) for a in (1, 2, 3, 4, UK)))
        by = [a for s, a in sz if s < 40]
        return list(dict.fromkeys(([UK, own] if wall else [own]) + by))[:4]

    def cert(self, c, a):
        if (c, a) not in self.E:
            z = PL.chart_of(a, self.V[c], self.x0)
            e, tr = PL.single(a, z, list(self.box), self.root, '%s_%d_k%d' % (c[0], c[1], a), self.S) if size(z) < 100 else (None, ['size'])
            self.E[c, a] = e
            self.log.setdefault('%s_%d' % c, []).extend(tr)
        return self.E[c, a]

    def run(self):
        C, need = ({}, [])
        for c in sorted(self.V):
            for a in self.charts(c):
                e = self.cert(c, a)
                if e:
                    C[c] = e
                    break
            if c not in C:
                need.append(c)
        prs = []
        self.pairdata = []
        todo = list(need)
        near = set()
        while todo:
            c = todo[0]
            d = PL.PARTNER.get(c) if PL.PARTNER.get(c) in todo else None
            if d is None:
                o = sorted(((PL.dist(self.V[c], self.V[y]), y) for y in todo if y != c))
                d = o[0][1] if o and o[0][0] < 0.5 else PL.PARTNER.get(c) or min(((PL.dist(self.V[c], self.V[y]), y) for y in self.V if y != c))[1]
            todo = [y for y in todo if y not in (c, d)]
            r = self.pair(self.box, c, d, self.V, self.x0, self.g0)
            if r:
                e, p, zero = r
                k = len(self.pairdata)
                self.pairdata.append(p)
                [e[y][2].update(pair=k) for y in e]
                C.update(e)
            else:
                near |= {c, d}
                C.pop(c, None)
                C.pop(d, None)
        for rd in range(6):
            L = sorted(C)
            bad = [(a, b) for i, a in enumerate(L) for b in L[i + 1:] if self.ck(self.g0, C[a], C[b]) is None]
            if not bad:
                break
            cnt = {}
            [cnt.__setitem__(y, cnt.get(y, 0) + 1) for p in bad for y in p]
            done = False
            for c in sorted(cnt, key=lambda y: -cnt[y]):
                if 'pair' in C[c][2]:
                    continue
                nb = cnt[c]
                for a in self.charts(c):
                    if a == C[c][0]:
                        continue
                    e = self.cert(c, a)
                    if e and sum((self.ck(self.g0, e, C[q]) is None for q in C if q != c)) < nb:
                        C[c] = e
                        done = True
                        break
                if done:
                    break
            if not done:
                break
        L = sorted(C)
        bad = [(a, b) for i, a in enumerate(L) for b in L[i + 1:] if self.ck(self.g0, C[a], C[b]) is None]
        for a, b in bad:
            q = [y for y in (a, b) if y in PL.PARTNER or 'pair' in C[y][2]]
            near |= set(q) if q else {a, b}
        near |= {PL.PARTNER[c] for c in near if c in PL.PARTNER}
        for k, p in enumerate(self.pairdata):
            if set(p['cls']) & near:
                near |= set(p['cls'])
        self.near = sorted(near)
        self.base = {c: e for c, e in C.items() if c not in near}
        B = sorted(self.base)
        self.badbase = [(a, b) for i, a in enumerate(B) for b in B[i + 1:] if self.ck(self.g0, self.base[a], self.base[b]) is None]
        if self.near and (not self.badbase):
            prs, todo = ([], list(self.near))
            while todo:
                c = todo[0]
                d = PL.PARTNER.get(c)
                d = d if d in todo else None
                prs.append((c, d))
                todo = [y for y in todo if y not in (c, d)]
            self.prs = prs
            self.solve(self.box, 0, (self.x0, dict(self.V)))
        elif not self.near:
            self.boxes = [dict(box=self.box, near=[], pairs=[], depth=0)]
        ok = not self.left and (not self.badbase)
        J = dict(root=self.name, ok=ok, whole=not self.near, near=self.near, badbase=self.badbase, boxes=len(self.boxes), left=[([str(v) for v in b], w) for b, w in self.left], pairs=len([p for p in self.pairdata if not set(p['cls']) & near]), boxpairs=sum((len(b['pairs']) for b in self.boxes)), kinds={KEYS9[a]: sum((1 for e in self.base.values() if e[0] == a)) for a in sorted({e[0] for e in self.base.values()})}, parts={'%s_%d' % c: e[2]['kill'] for c, e in self.base.items() if e[2]['kill'] != 'whole'}, other=self.log if not ok else {}, tried=self.n, secs=round(time.time() - self.t0))
        json.dump(J, open(self.root + '/job.json', 'w'), default=str)
        pickle.dump(dict(job=J, box=self.box, base=[(c, e[0], e[2]) for c, e in sorted(self.base.items())], basepairs=self.pairdata, boxes=self.boxes), open(self.root + '/job.pkl', 'wb'))
        print('JOB', self.name, 'OK' if ok else 'OPEN', 'whole' if J['whole'] else 'boxes %d left %d' % (len(self.boxes), len(self.left)), 'kinds', J['kinds'], 'pairs', J['pairs'], J['boxpairs'], 'parts', J['parts'], 'near', self.near, 'badbase', self.badbase[:3], 'why', sorted(set((w[:50] for _, w in self.left)))[:3], 'secs', J['secs'])

    def pair(self, b, c, d, V, x, g):
        for degs, a in [(dg, a) for dg in PL.DEGS for _, a in sorted(((max((size(PL.chart_of(a, V[y], x)) for y in (c, d))), a) for a in (1, 2, UK)))]:
            if (a, degs) not in self.kits:
                self.kits[a, degs] = PK.Kit(self.S[a][0], dict(zip(self.S[a][4], self.S[a][5])), self.root + '/kit', degs)
            K = self.kits[a, degs]
            p0, Hh = PK.box_grid([b[0] ** 6, b[2] ** 6, b[4]], [b[1] ** 6, b[3] ** 6, b[5]])
            zc, zd = (PL.chart_of(a, V[c], x), PL.chart_of(a, V[d], x))
            zd = min((zd, PL.flip(a, zd)), key=lambda u: np.max(np.abs(u - zc)))
            try:
                CC, i1 = K.cert(p0, Hh, K.start(zc, zd))
                R = K.records(CC) if CC is not None and (not i1.get('zero')) else None
            except Exception:
                CC = R = None
                i1 = {}
            if i1.get('zero'):
                return None
            if R is None:
                continue
            m1 = np.array([complex(R['mem'][1]['DC']['cR'][j], R['mem'][1]['DC']['cI'][j]) / SC for j in range(7)])
            nr = lambda u: min(np.max(np.abs(u - m1)), np.max(np.abs(PL.flip(a, u) - m1)))
            s = 1 if nr(zc) <= nr(zd) else -1
            ent = {y: (a, R['mem'][q]['rect'], {'result': 'pair', 'kill': 'whole' if R['mem'][q]['parts'] == 1 else 'parts_%d' % R['mem'][q]['parts'], 'pair': 0, 's': q}) for y, q in ((c, s), (d, -s))}
            if self.ck(g, ent[c], ent[d]) is None:
                continue
            return (ent, dict(a=a, C=CC, R=R, cls=(c, d)), False)
        return None
if __name__ == '__main__':
    Job(sys.argv[1], [Fr(v) for v in sys.argv[2:8]], sys.argv[8], sys.argv[9], int(sys.argv[10]) if len(sys.argv) > 10 else 5).run()
