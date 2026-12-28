#!/usr/bin/env python3
"""emit_lwfast_v1.py PROG ARGS.. : runs PROG (emit_lwpart_v1.py | emit_lwedge_v1.py | emit_lwedge_v2.py, same arguments) with another tree builder: guillotine cuts along the cells, every wall gets its point (or its bridge cell) at once;
faces outside the region that the exact test proves only in pieces are halved.  Result in the same form (nodes of fgrrb1_tree_glue), checked at the end by Glue.check."""
import os, sys
PROG = sys.argv[1]; HP0 = os.path.dirname(os.path.abspath(__file__)); sys.argv = [HP0 + '/' + PROG] + sys.argv[2:]; __file__ = HP0 + '/' + PROG; T_ = open(__file__).read()
FAST = '''
NINE = [(512, 512), (256, 256), (768, 768), (256, 768), (768, 256), (512, 128), (512, 896), (128, 512), (896, 512)]; G1_ = (512, 320, 704, 256, 768, 128, 896, 64, 960, 32, 992, 16, 1008, 4, 1020, 1, 1023); DENSE = [(x, y) for x in G1_ for y in G1_]; EDGE = [(x, y) for x in (0, 1024) for y in (0, 1024)] + [(x, y) for x in (0, 1024) for y in G1_] + [(y, x) for x in (0, 1024) for y in G1_]
def find_(t, X):
    while t[0] not in ('leaf', 'out'): t = t[-2] if X[t[1]] <= t[2] else t[-1]
    return t[1] if t[0] == 'leaf' else None
OLDER = os.environ.get('EDITION') == 'older'      # the older edition of this search made four of the largest boxes: points of a wall from the front of the list, a wall is looked at in nine points only
def tree(S, lo, hi):
    n0 = len(S.C); nb = [0]
    class G_: open, holes, bridges = [], [], {}
    sub = lambda t, k, v: t[:k] + (v,) + t[k + 1:]
    def leaves(t, lo, hi, k, m, up, res):
        if t[0] == 'out' or (hi[k] != m if up else lo[k] != m): return
        if t[0] == 'leaf': res.append((t[1], lo, hi)); return
        j, p = t[1], t[2]; leaves(t[-2], lo, sub(hi, j, p), k, m, up, res); leaves(t[-1], sub(lo, j, p), hi, k, m, up, res)
    def bridge(X, a, c):
        for sh in (4, 6, 8, 11, 14, 17, 20, 24):
            h = [max(1, min(S.C[a]['h0'][k], S.C[c]['h0'][k]) >> sh) for k in range(3)]; h = [2 ** (v.bit_length() - 1) for v in h]
            if any(X[k] - h[k] < 1 for k in range(3)): continue
            v = S.evf(a, X) / 2.0 ** 64; q = [[Q(int(w), E) for w in X], [Q(int(w), E) for w in h], [complex(w[0], w[1]) for w in v], 0, list(S.C[a]['key'])]; F.Kernel.fl = 0.
            try: r = cert(q)
            except AssertionError: continue
            finally: F.Kernel.fl = FL
            S.add(r); i = len(S.C) - 1
            ok = lambda z_: max((abs(x_ - y_) + r['radN'][10 * w + j]) / Q(S.C[z_]['radN'][10 * w + j]) for j in range(10) for w, (x_, y_) in enumerate(zip(S.ev(z_, X)[j], S.ev(i, X)[j]))) <= 1
            if ok(a) and ok(c): nb[0] += 1; return i
            S.pop()
        return None
    def join(k, m, l, r, lo, hi):
        if out(sub(lo, k, m), sub(hi, k, m)): return ('sep', k, m, l, r)
        u, v = [], []; leaves(l, lo, sub(hi, k, m), k, m, True, u); leaves(r, sub(lo, k, m), hi, k, m, False, v); ts = [j for j in range(3) if j != k]; cand = []
        for a, l1, h1 in u:
            for c, l2, h2 in v:
                z = [(max(l1[j], l2[j]), min(h1[j], h2[j])) for j in ts]
                if all(x < y for x, y in z): cand.append((-min(y - x for x, y in z), a, c, z))
        cand.sort(key=lambda q: q[:3]); best = None; pt = []
        for fr in (NINE, DENSE, EDGE):
            for _, a, c, z in cand:
                for f in fr:
                    X = [0, 0, 0]; X[k] = m
                    for j, (x, y), w in zip(ts, z, f): X[j] = (min(y - 1, max(x + 1, x + (y - x) * w // 1024)) if y - x > 1 else x) if fr is not EDGE else x + (y - x) * w // 1024
                    X = tuple(X)
                    if not point(X): continue
                    if fr is EDGE:      # a point on the rim of the face: the leaves are the ones the tree finds there
                        a, c = find_(l, X), find_(r, X)
                        if a is None or c is None: continue
                    if len(pt) < 40: pt.append((X, a, c))
                    for d, (p, q) in ((True, (a, c)), (False, (c, a))):
                        ok, mg = S.test(p, q, X) if a != c else (True, 0)
                        if ok and (best is None or mg < best[0]): best = (mg, X, d)
                    if best and best[0] <= .9: break
                if best and best[0] <= .9: break
            if best: return ('cut', k, m, best[2], best[1], l, r)
            if fr is not DENSE and pt:
                for X, a, c in (pt[:12] if OLDER else pt[-12:]):
                    e = bridge(X, a, c)
                    if e is not None: G_.bridges[X] = e; return ('brg', k, m, e, X, l, r)
        G_.open.append((k, m, lo, hi)); return ('open', k, m, l, r)
    bad = lambda t: t[0] in ('open', 'hole') or (t[0] not in ('leaf', 'out') and (bad(t[-2]) or bad(t[-1])))
    fs = {}
    def face(k, m, lo, hi):
        """'sep' = the face is proved outside the region, 'pt' = it holds a point of the region, None = neither"""
        w = (sub(lo, k, m), sub(hi, k, m))
        if w in fs: return fs[w]
        r = 'sep' if out(*w) else None
        if r is None:
            ts = [j for j in range(3) if j != k]
            for f in NINE + (EDGE + DENSE if not OLDER else []):
                X = [0, 0, 0]; X[k] = m
                for j, g in zip(ts, f): X[j] = lo[j] + (hi[j] - lo[j]) * g // 1024
                if point(tuple(X)): r = 'pt'; break
        fs[w] = r; return r
    def build(lo, hi, A, d=0):
        if out(lo, hi): return ('out',)
        A = [i for i in A if all(a < y and x < b for a, b, x, y in zip(S.B[i][0], S.B[i][1], lo, hi))]
        for i in A:
            if all(a <= x and y <= b for a, b, x, y in zip(S.B[i][0], S.B[i][1], lo, hi)): return ('leaf', i)
        P = []
        for k in range(3):
            for m in {v for i in A for v in (S.B[i][0][k], S.B[i][1][k]) if lo[k] < v < hi[k]}:
                c = sum(1 for i in A if S.B[i][0][k] < m < S.B[i][1][k]); a = sum(1 for i in A if S.B[i][1][k] <= m); P.append((c, abs(len(A) - 2 * a), k, m))
        P.sort(); best = None; tried = 0
        if d < 40:
            H = [(99, 0, k, (lo[k] + hi[k]) // 2) for k in sorted(range(3), key=lambda j: -(hi[j] - lo[j]) / RT0[j]) if hi[k] - lo[k] > 1]
            for c, _, k, m in P + H:      # the wall is looked at before anything below it is built
                if tried >= 3: break
                if face(k, m, lo, hi) is None: continue
                tried += 1; l = build(lo, sub(hi, k, m), A, d + (1 if c < 99 else 3)); r = ('hole', lo, hi) if bad(l) else build(sub(lo, k, m), hi, A, d + (1 if c < 99 else 3)); t = ('hole', lo, hi) if bad(l) or bad(r) else join(k, m, l, r, lo, hi)
                if not bad(t): return t
                best = best or t
        G_.holes.append((lo, hi)); return best or ('hole', lo, hi)
    RT0 = [b - a for a, b in zip(lo, hi)]; t = build(tuple(lo), tuple(hi), list(range(n0)))
    if bad(t): return None, G_, nb[0]
    G_.holes = []
    G0_ = GL.Glue(S.B, S.test, out, point); G0_.bridges = dict(G_.bridges); assert G0_.check(t, tuple(lo), tuple(hi)); return t, G_, nb[0]
'''
i = T_.index("nt = 0"); exec(compile(T_[:i] + FAST + T_[i:], PROG, 'exec'))
