import sys
from bisect import bisect_left, bisect_right
sys.setrecursionlimit(100000)

NINE = [(512, 512), (256, 256), (768, 768), (256, 768), (768, 256), (512, 128), (512, 896), (128, 512), (896, 512)]
G1 = (512, 320, 704, 256, 768, 128, 896, 64, 960, 32, 992, 16, 1008, 4, 1020, 1, 1023)
DENSE = [(x, y) for x in G1 for y in G1]

def pts(r, ts, k, m, fr):

    seen = set()
    for f in fr:
        X = [0, 0, 0]
        X[k] = m
        for j, (x, y), g in zip(ts, r, f):
            X[j] = min(y - 1, max(x + 1, x + (y - x) * g // 1024)) if y - x > 1 else x
        X = tuple(X)
        if X not in seen:
            seen.add(X)
            yield X

def sub(t, k, v):
    return t[:k] + (v,) + t[k + 1:]

class Glue:
    def __init__(s, boxes, test, out=None, point=None, btmax=60, btry=6, good=0.9):
        s.B = [(tuple(a), tuple(b)) for a, b in boxes]
        s.test, s.out = test, out or (lambda lo, hi: False)
        s.point = point or (lambda X: min(X) >= 1)
        s.btmax, s.btry, s.good = btmax, btry, good
        s.bridges, s.open, s.holes, s.memo, s.tc = {}, [], [], {}, {}

    def _t(s, a, c, X):
        if (a, c, X) not in s.tc:
            s.tc[a, c, X] = s.test(a, c, X)
        return s.tc[a, c, X]

    def _face(s, t, lo, hi, k, m, up, res):

        if t[0] == 'out' or (hi[k] != m if up else lo[k] != m):
            return
        if t[0] == 'leaf':
            res.append((t[1], lo, hi))
            return
        if t[0] == 'hole':
            return
        j, p = t[1], t[2]
        s._face(t[-2], lo, sub(hi, j, p), k, m, up, res)
        s._face(t[-1], sub(lo, j, p), hi, k, m, up, res)

    def wall(s, k, m, L, R, lo, hi):

        u, v = [], []
        s._face(L, lo, sub(hi, k, m), k, m, True, u)
        s._face(R, sub(lo, k, m), hi, k, m, False, v)
        ts = [j for j in range(3) if j != k]
        cand = []
        for a, l1, h1 in u:
            for c, l2, h2 in v:
                r = [(max(l1[j], l2[j]), min(h1[j], h2[j])) for j in ts]
                if all(x < y for x, y in r):
                    cand.append((a != c, -min(y - x for x, y in r), a, c, r))
        cand.sort(key=lambda q: q[:4])
        best = None
        for fr in (NINE, DENSE):
            for _, _, a, c, r in cand:
                for X in pts(r, ts, k, m, fr):
                    if not s.point(X):
                        continue
                    for d, (p, q) in ((True, (a, c)), (False, (c, a))):
                        ok, mg = s._t(p, q, X)
                        if ok and (best is None or mg < best[4]):
                            best = (X, d, a, c, mg)
                    if best is not None and (best[4] <= s.good or a == c):
                        return best
            if best is not None:
                return best
        for X, e in s.bridges.items():
            if X[k] == m and all(x <= y <= z for x, y, z in zip(sub(lo, k, m), X, sub(hi, k, m))) and s.point(X):
                a, c = s.find(L, X), s.find(R, X)
                if a is not None and c is not None and s._t(e, a, X)[0] and s._t(e, c, X)[0]:
                    return (X, None, e, None, max(s._t(e, a, X)[1], s._t(e, c, X)[1]))
        return None

    def join(s, k, m, L, R, lo, hi):

        if s.out(sub(lo, k, m), sub(hi, k, m)):
            return 0, ('sep', k, m, L, R)
        p = s.wall(k, m, L, R, lo, hi)
        if p is None:
            return 1, ('nopt', k, m, lo, hi, L, R)
        if p[1] is None:
            return 0, ('brg', k, m, p[2], p[0], L, R)
        return 0, ('cut', k, m, p[1], p[0], L, R)

    def _planes(s, lo, hi, S):

        r = []
        for k in range(3):
            iv = [(s.B[i][0][k], s.B[i][1][k], (s.B[i][1][k] - s.B[i][0][k]) // 16) for i in S]
            A = [sorted(v) for v in ([x + d for x, y, d in iv], [y - d for x, y, d in iv], [y for x, y, d in iv], [y + d for x, y, d in iv],
                                     [x - d for x, y, d in iv], [x for x, y, d in iv])]
            mid = sorted(x + y for x, y, d in iv)
            e = (hi[k] - lo[k]) // 64
            for m in {v for x, y, d in iv for v in (x, y) if lo[k] < v < hi[k]}:
                c = bisect_left(A[0], m) - bisect_right(A[1], m) + bisect_left(A[2], m) - bisect_right(A[3], m) + bisect_left(A[4], m) - bisect_right(A[5], m)
                c += 1 if m - lo[k] < e or hi[k] - m < e else 0
                nl = bisect_left(mid, 2 * m)
                r.append((c, max(nl, len(S) - nl), k, m))
        r.sort()
        return r

    def _build(s, lo, hi, S, dep):
        S = [i for i in S if all(a < y and x < b for a, b, x, y in zip(s.B[i][0], s.B[i][1], lo, hi))]
        if s.out(lo, hi):
            return 0, ('out',)
        for i in S:
            if all(a <= x and y <= b for a, b, x, y in zip(s.B[i][0], s.B[i][1], lo, hi)):
                return 0, ('leaf', i)
        if (lo, hi) in s.memo:
            return s.memo[lo, hi]

        P = [i for i in S if all(min(b, y) - max(a, x) >= min(y - x, (b - a) // 16) for a, b, x, y in zip(s.B[i][0], s.B[i][1], lo, hi))]
        ps = (s._planes(lo, hi, P) or s._planes(lo, hi, S)) if S else []
        if not S or not ps:
            k = max(range(3), key=lambda j: hi[j] - lo[j])
            if dep >= 1000 + 6 or hi[k] - lo[k] < 2:
                return 1, ('hole', lo, hi)
            ps, dep = [(0, 0, k, (lo[k] + hi[k]) // 2)], max(dep, 1000)
        best = None
        for _, _, k, m in (ps[:s.btry] if len(P) <= s.btmax else ps[:1]):
            nL, L = s._build(lo, sub(hi, k, m), S, dep + 1 if dep >= 1000 else dep)
            nR, R = s._build(sub(lo, k, m), hi, S, dep + 1 if dep >= 1000 else dep)
            n, t = s.join(k, m, L, R, lo, hi)
            n += nL + nR
            if best is None or n < best[0]:
                best = (n, t)
            if n == 0:
                break
        s.memo[lo, hi] = best
        return best

    def build(s, LO, HI):
        s.memo, s.open, s.holes = {}, [], []
        n, t = s._build(tuple(LO), tuple(HI), list(range(len(s.B))), 0)
        s._collect(t)
        return t

    def _collect(s, t):
        if t[0] == 'hole':
            s.holes.append(t[1:])
        elif t[0] == 'nopt':
            k, m, lo, hi = t[1:5]
            u, v = [], []
            s._face(t[-2], lo, sub(hi, k, m), k, m, True, u)
            s._face(t[-1], sub(lo, k, m), hi, k, m, False, v)
            cd = []
            ts = [j for j in range(3) if j != k]
            for a, l1, h1 in u:
                for c, l2, h2 in v:
                    r = [(max(l1[j], l2[j]), min(h1[j], h2[j])) for j in ts]
                    if all(x < y for x, y in r):
                        X = next((X for X in pts(r, ts, k, m, DENSE) if s.point(X)), None)
                        if X is not None:
                            cd.append((X, a, c))
            s.open.append((k, m, lo, hi, cd[:4]))
        if t[0] in ('cut', 'brg', 'sep', 'nopt'):
            s._collect(t[-2])
            s._collect(t[-1])

    def find(s, t, X):
        while t[0] in ('cut', 'brg', 'sep', 'nopt'):
            t = t[-2] if X[t[1]] <= t[2] else t[-1]
        return t[1] if t[0] == 'leaf' else None

    def check(s, t, lo, hi):
        lo, hi = tuple(lo), tuple(hi)
        if t[0] == 'leaf':
            return all(a <= x and y <= b for a, b, x, y in zip(s.B[t[1]][0], s.B[t[1]][1], lo, hi))
        if t[0] == 'out':
            return s.out(lo, hi)
        if t[0] not in ('cut', 'brg', 'sep'):
            return False
        k, m, L, R = t[1], t[2], t[-2], t[-1]
        if not lo[k] <= m <= hi[k]:
            return False
        if t[0] == 'sep':
            ok = s.out(sub(lo, k, m), sub(hi, k, m))
        else:
            X = t[4]
            a, c = s.find(L, X), s.find(R, X)
            ok = X[k] == m and all(x <= y <= z for x, y, z in zip(sub(lo, k, m), X, sub(hi, k, m))) and s.point(X) and a is not None and c is not None
            if ok and t[0] == 'cut':
                ok = (s._t(a, c, X) if t[3] else s._t(c, a, X))[0]
            elif ok:
                e = t[3]
                ok = all(x <= y <= z for x, y, z in zip(s.B[e][0], X, s.B[e][1])) and s._t(e, a, X)[0] and s._t(e, c, X)[0]
        return bool(ok) and s.check(L, lo, sub(hi, k, m)) and s.check(R, sub(lo, k, m), hi)

    def report(s, t):
        n = {}

        def go(t):
            n[t[0]] = n.get(t[0], 0) + 1
            if t[0] in ('cut', 'brg', 'sep', 'nopt'):
                go(t[-2])
                go(t[-1])
        go(t)
        print('tree %s; holes %d, open walls %d' % (n, len(s.holes), len(s.open)))
        for lo, hi in s.holes[:10]:
            print('  HOLE', lo, hi)
        for k, m, lo, hi, cd in s.open[:10]:
            print('  OPEN axis %d at %d, box' % (k, m), lo, hi, 'bridge candidates (X, leaf below, leaf above):', cd[:2])

    def lean(s, t, name):

        if t[0] == 'leaf':
            return '(.leaf %s)' % name(t[1])
        if t[0] == 'out':
            return '.out'
        a, b = s.lean(t[-2], name), s.lean(t[-1], name)
        if t[0] == 'sep':
            return '(.sep %d %d %s %s)' % (t[1], t[2], a, b)
        if t[0] == 'brg':
            return '(.brg %d %d %s (%d, %d, %d) %s %s)' % ((t[1], t[2], name(t[3])) + tuple(t[4]) + (a, b))
        return '(.cut %d %d %s (%d, %d, %d) %s %s)' % ((t[1], t[2], 'true' if t[3] else 'false') + tuple(t[4]) + (a, b))

    def lean_ok(s, t, ok):

        if t[0] == 'leaf':
            return ok(t[1])
        if t[0] == 'out':
            return 'True.intro'
        a, b = s.lean_ok(t[-2], ok), s.lean_ok(t[-1], ok)
        return '(And.intro %s (And.intro %s %s))' % (ok(t[3]), a, b) if t[0] == 'brg' else '(And.intro %s %s)' % (a, b)

def selftest():
    import random
    rnd = random.Random(7)
    U = 2 ** 20

    def cut(lo, hi, d):
        if d == 0 or rnd.random() < .12:
            return [(lo, hi)]
        k = max(range(3), key=lambda j: (hi[j] - lo[j]) * rnd.random())
        m = (lo[k] + hi[k]) // 2
        return cut(lo, sub(hi, k, m), d - 1) + cut(sub(lo, k, m), hi, d - 1)
    bad = 0
    for run in range(6):
        bx = cut((0, 0, 0), (U, U, U), 8)
        if run % 2:
            bx = [(tuple(max(0, x - rnd.randrange(0, 900)) for x in lo), tuple(min(U, y + rnd.randrange(0, 900)) for y in hi)) for lo, hi in bx]

        fail = {}

        def test(a, c, X):
            if a == c:
                return True, .5
            v = fail.setdefault((min(a, c), max(a, c)), rnd.random() < .06)
            return (not v), (2. if v else .7)
        out = (lambda lo, hi: lo[0] * lo[1] * 10 > 8 * U * U) if run >= 2 else None
        point = (lambda X: min(X) >= 1 and X[0] * X[1] * 10 <= 8 * U * U) if run >= 2 else None
        G = Glue(bx, test, out, point)
        t = G.build((0, 0, 0), (U, U, U))
        ok = G.check(t, (0, 0, 0), (U, U, U))
        print('run %d: %d leaves, jitter %s, region %s' % (run, len(bx), bool(run % 2), run >= 2), end=': ')
        G.report(t)
        if ok != (not G.open and not G.holes):
            bad += 1
            print('  MISMATCH: check', ok)

        h = U // 2
        t1, t2 = G.build((0, 0, 0), (h, U, U)), G.build((h, 0, 0), (U, U, U))
        n, tj = G.join(0, h, t1, t2, (0, 0, 0), (U, U, U))
        print('  joined halves: open %d, check %s' % (n, G.check(tj, (0, 0, 0), (U, U, U))))
    print('SELFTEST', 'FAILED' if bad else 'OK')

if __name__ == '__main__':
    if '--selftest' in sys.argv:
        selftest()
    else:
        print(__doc__)
