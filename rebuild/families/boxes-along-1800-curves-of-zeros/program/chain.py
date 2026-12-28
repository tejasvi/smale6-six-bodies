"""A chain of boxes along a curve of zeros.

A polynomial system F(x; c) = 0 has as many equations as complex unknowns x; c is a real parameter. On an interval [c0 - h, c0 + h] the zero is a polynomial of degree M in
c - c0 with an error radius r; the box is good when the image radius K of the Krawczyk step stays below r in every real coordinate. K is computed with whole numbers in units
of 2^-128 (taylor_test.py), exactly as the Lean test computes it. The boxes of a chain follow each other: each has one end in common with the next, and the zero of
one box lies in the region of the other there."""
import os, sys, importlib.util
from fractions import Fraction as Fr
from flint import acb, arb, fmpq, ctx, acb_mat
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.setrecursionlimit(200000)
import straight_line, taylor_test as T
S = 1 << 128
NS = 8                                              # a box is described by its hull on eight parts of the interval


# ---- the system as a list of real operations --------------------------------------------------------------------------
def lean_operations(nodes, outs):
    """steps with absolute numbers -> steps that count backwards, as the Lean definitions want them"""
    ab = []; at = {}
    for k, n in enumerate(nodes):
        t = n[0]
        if t == 'var': ab.append(n)
        elif t == 'cst': ab.append(('cst', n[1] * S))
        elif t in ('add', 'sub', 'mul'): ab.append((t, at[n[1]], at[n[2]]))
        elif t == 'neg': ab.append(('neg', at[n[1]]))
        else:
            ab.append(('smul', abs(n[1]), at[n[2]]))
            if n[1] < 0: ab.append(('neg', len(ab) - 1))
        at[k] = len(ab) - 1
    ops = [o if o[0] in ('var', 'cst') else (o[0], k - 1 - o[1], k - 1 - o[2]) if o[0] in ('add', 'sub', 'mul') else ('neg', k - 1 - o[1]) if o[0] == 'neg'
           else ('smul', o[1], k - 1 - o[2]) for k, o in enumerate(ab)]
    return ops, [len(ops) - 1 - at[o] for o in outs]


def real_form(path, nx):
    """real and imaginary parts of the system: unknowns 0 .. nx-1 are real parts, nx .. 2nx-1 imaginary parts, 2nx is the parameter"""
    n = 2 * nx; nodes, outs, _ = straight_line.parse_F(path); R = []; memo = {}
    def add(d):
        if d not in memo: R.append(d); memo[d] = len(R) - 1
        return memo[d]
    def plus(x, y): return y if x is None else x if y is None else add(('add', x, y))
    def minus(x, y): return x if y is None else add(('neg', y)) if x is None else add(('sub', x, y))
    def times(x, y): return None if x is None or y is None else add(('mul', x, y) if x <= y else ('mul', y, x))
    p = {}
    for k, d in enumerate(nodes):
        t = d[0]
        if t == 'var': p[k] = (add(('var', d[1])), add(('var', nx + d[1]))) if d[1] < nx else (add(('var', n)), None)
        elif t == 'cst': p[k] = (add(('cst', d[1])), None)
        elif t in ('add', 'sub'):
            (a, b), (u, v) = p[d[1]], p[d[2]]; f = plus if t == 'add' else minus; p[k] = (f(a, u), f(b, v))
        elif t == 'neg': a, b = p[d[1]]; p[k] = (add(('neg', a)), None if b is None else add(('neg', b)))
        elif t == 'smul': a, b = p[d[2]]; p[k] = (add(('smul', d[1], a)), None if b is None else add(('smul', d[1], b)))
        else:
            (a, b), (u, v) = p[d[1]], p[d[2]]; p[k] = (minus(times(a, u), times(b, v)), plus(times(a, v), times(b, u)))
    z = add(('cst', 0))
    return lean_operations(R, [p[o][0] for o in outs] + [z if p[o][1] is None else p[o][1] for o in outs])


# ---- power series in c - c0 -------------------------------------------------------------------------------------------
class Series:
    N = 0
    def __init__(self, c): c = list(c)[:Series.N + 1]; self.c = c + [acb(0)] * (Series.N + 1 - len(c))
    @staticmethod
    def of(v): return v if isinstance(v, Series) else Series([acb(v)])
    def __add__(self, o): o = Series.of(o); return Series([a + b for a, b in zip(self.c, o.c)])
    __radd__ = __add__
    def __sub__(self, o): o = Series.of(o); return Series([a - b for a, b in zip(self.c, o.c)])
    def __rsub__(self, o): return Series.of(o) - self
    def __neg__(self): return Series([-a for a in self.c])
    def __mul__(self, o):
        if not isinstance(o, Series): return Series([a * o for a in self.c])
        r = [acb(0)] * (Series.N + 1)
        for i, a in enumerate(self.c):
            if a == 0: continue
            for j in range(Series.N + 1 - i): r[i + j] += a * o.c[j]
        return Series(r)
    __rmul__ = __mul__
    def __pow__(self, e):
        r = Series.of(1)
        for _ in range(e): r = r * self
        return r


def number(q): return arb(fmpq(q.numerator, q.denominator))
def exact(a): return Fr(a.mid().str(110, radius=False))
def on_grid(row, d):
    r = Fr(0)
    for c in reversed(row): r = r * d + c
    return r


class Chain:
    """settings: chart, m, q, zero (real and imaginary parts), c0, c1, a0 (first half width relative to c), slope_limit, floor and floor_all (smallest radius), round (equal radii for
    real and imaginary part), wider (one per cent more where a radius has to be widened to hold the zero of the last box), before (a box that the chain continues)"""
    def __init__(self, chart, m, q, zero, c0, c1, a0, slope_limit=False, floor=0.0, floor_all=0.0, round_=False, wider=False, before=None):
        s = importlib.util.spec_from_file_location('chart_' + chart, os.path.join(HERE, 'charts', chart + '.py')); self.M = importlib.util.module_from_spec(s); s.loader.exec_module(self.M)
        ctx.prec = 256; self.nx = nx = self.M.NV; self.n = 2 * nx; self.m, self.q = m, q; self.ops, self.outs = real_form(s.origin, nx)
        self.zero, self.c0, self.c1, self.a0 = zero, Fr(c0), Fr(c1), float(a0); self.slope_limit = slope_limit; self.floor = int(floor * S); self.floor_all = int(floor_all * S); self.round = round_; self.wider = wider; self.before = before

    # -- approximate zeros
    def mid_matrix(self, A): return acb_mat([[A[j, l].mid() for l in range(self.nx)] for j in range(self.nx)])
    def slope(self, x, c): n = self.nx; v = self.M.J(*(x + [c])); return acb_mat([[v[j * n + l] for l in range(n)] for j in range(n)])
    def inverse(self, A): return self.mid_matrix(self.mid_matrix(A).inv())
    def newton(self, x, c):
        n = self.nx; seen = []
        for _ in range(50):
            Y = self.inverse(self.slope(x, c)); d = Y * acb_mat([[v] for v in self.M.F(*(x + [c]))]); y = [(x[i] - d[i, 0]).mid() for i in range(n)]
            big = max(float(abs(y[i]).upper()) for i in range(n)); rel = max(float(abs(d[i, 0]).upper()) / max(float(abs(y[i]).upper()), 1e-12 * big, 1e-300) for i in range(n)); x = y; seen.append(rel)
            if rel < 2.0 ** -80 or (rel < 1e-18 and len(seen) >= 3 and seen[-1] > 0.25 * seen[-2]): return x
        raise ArithmeticError
    def follow(self, x, a, b):
        """from the zero at c = a to the zero at c = b in small steps"""
        n = self.nx; lo = max(min(a, b), Fr(1, 4096)); k = max(1, int(abs(b - a) / (lo * Fr(1, 200))) + 1)
        for s in range(1, k + 1):
            c = number(a + (b - a) * (s - 1) / k); Y = self.inverse(self.slope(x, c)); V = Y * acb_mat([[v] for v in self.M.Fc(*(x + [c]))])
            x = self.newton([(x[i] + (-V[i, 0]).mid() * acb(number((b - a) / k))).mid() for i in range(n)], number(a + (b - a) * s / k))
        return x

    # -- one box
    def series_at(self, x, c):
        """the zero as a series in c, and the inverse of the slope matrix as a series"""
        n = self.nx; N = Series.N = max(self.m, self.q); C = number(c); Y0 = self.inverse(self.slope(x, C)); P = [[x[i]] + [acb(0)] * N for i in range(n)]; t = Series([acb(C), acb(1)])
        for k in range(1, N + 1):
            f = self.M.F(*([Series(P[i]) for i in range(n)] + [t])); p = -(Y0 * acb_mat([[f[j].c[k]] for j in range(n)]))
            for i in range(n): P[i][k] = p[i, 0].mid()
        g = self.M.J(*([Series(P[i]) for i in range(n)] + [t]))
        J = [acb_mat([[g[j * n + l].c[k] if isinstance(g[j * n + l], Series) else (g[j * n + l] if k == 0 else acb(0)) for l in range(n)] for j in range(n)]) for k in range(self.q + 1)]; Y = [Y0]
        for k in range(1, self.q + 1):
            a = acb_mat(n, n)
            for j in range(1, k + 1): a = a + J[j] * Y[k - j]
            Y.append(self.mid_matrix(-(Y0 * a)))
        return [[P[i][k] for k in range(self.m + 1)] for i in range(n)], Y
    def grid_matrix(self, A):
        n = self.nx; r = [[0] * (2 * n) for _ in range(2 * n)]
        for j in range(n):
            for k in range(n): u, v = exact(A[j, k].real), exact(A[j, k].imag); r[j][k] = r[n + j][n + k] = round(u * S); r[j][n + k] = round(-v * S); r[n + j][k] = round(v * S)
        return r
    def box(self, x, cg, hN):
        x = self.newton(x, number(Fr(cg, S))); P, Y = self.series_at(x, Fr(cg, S)); k = range(self.m + 1)
        return self.radii(dict(cg=cg, hN=hN, x=x, Pg=[[round(exact(p[i].real) * S) for i in k] for p in P] + [[round(exact(p[i].imag) * S) for i in k] for p in P], Yg=[self.grid_matrix(A) for A in Y]), [self.floor] * self.n)
    def even(self, r):
        r = [max(v, self.floor_all) for v in r]
        if self.round:
            for i in range(self.nx): r[i] = r[self.nx + i] = max(r[i], r[self.nx + i])
        return r
    def radii(self, b, least):
        n = self.n; P = [[T.B + v for v in row] for row in b['Pg']]; Y = [[[T.B + b['Yg'][k][i][j] for k in range(self.q + 1)] for j in range(n)] for i in range(n)]
        if self.slope_limit and max(T.maxAbsL(y) for ys in Y for y in ys) > T.AMAX: return None
        r = self.even([max(1, v) for v in least])
        for it in range(48):
            K, ok = T.kRad(n, self.m, self.q, self.ops, self.outs, P, r, T.B + b['cg'], b['hN'], Y)
            if not ok: return None
            if all(k < v for k, v in zip(K, r)): return dict(b, r=r, K=K, ratio=max(k / v for k, v in zip(K, r)))
            r = self.even([max(2 * r[i], 2 * K[i], least[i]) for i in range(n)] if it < 8 else [max(r[i], K[i], least[i]) * 21 // 20 + 1 for i in range(n)])
            if max(r) > S // 1000: return None
        return None

    # -- the chain
    def boxes(self, wanted):
        """gives the boxes one after the other, in the order in which they are made"""
        n = self.n; up = self.c1 > self.c0; z = [arb(v) for v in self.zero]; x = self.newton([acb(z[2 * i], z[2 * i + 1]) for i in range(self.nx)], number(self.c0)); a = self.a0; last = self.before; c = self.c0
        e = round(self.c0 * S / 16) * 16; end = round(self.c1 * S / 16) * 16; marks = [round(Fr(v) * S / 16) * 16 for v in (('10', '100', '1000') if up else ('1', '1/10', '1/100', '1/1000', '1/10000'))]
        def distance(p, b, i):
            """how far the zeros of two boxes lie apart at their common end"""
            u, v = (Fr(p['hN'], S), Fr(-b['hN'], S)) if up else (Fr(-p['hN'], S), Fr(b['hN'], S)); return abs(on_grid(p['Pg'][i], u) - on_grid(b['Pg'][i], v))
        while wanted > 0 and (e < end if up else e > end):
            f = float(Fr(e, S)); hN = int(0.0009765625 * S) if e == 0 and up else int(a * f / (1 + a) * S) if not up else int(a * f / (1 - a) * S) if a < 0.9 else int(a * f * S)
            while True:
                if up:
                    t = min([v for v in marks if v > e] + [end])
                    if e + 2 * hN >= t: hN = (t - e) // 2
                else:
                    t = max([v for v in marks if v < e] + [end])
                    if e - 2 * hN <= t: hN = (e - t) // 2
                hN = hN // 8 * 8 if hN >= 8 else 8; cg = e + hN if up else e - hN
                try: b = self.box(self.follow(x, c, Fr(cg, S)), cg, hN)
                except ArithmeticError: b = None
                if b is not None and last is not None:
                    d = [distance(last, b, i) for i in range(n)]
                    if not all(int((d[i] + b['K'][i]) * Fr(5, 4)) + 2 < last['r'][i] for i in range(n)):
                        need = [int((d[i] + last['K'][i]) * Fr(5, 4)) + 2 for i in range(n)]
                        if any(need[i] >= b['r'][i] for i in range(n)): b = self.radii(b, [max(need[i] * 101 // 100 + 4 if self.wider else need[i], b['r'][i]) for i in range(n)])
                if b is not None: break
                hN = int(hN * 0.8)
                if hN < f * 1e-7 * S: return
            x = b.pop('x'); c = Fr(cg, S); last = b; e = cg + hN if up else cg - hN; a = min(1.15 * hN / cg, 0.5) if b['ratio'] < 0.9 else hN / cg; wanted -= 1
            yield dict(b, H=self.hulls(b))
    def hulls(self, b):
        """centre and radius of every coordinate on each of the eight parts"""
        def times(x, y): p = (x[0] * y[0], x[0] * y[1], x[1] * y[0], x[1] * y[1]); return min(p) >> 128, -((-max(p)) >> 128)
        h = b['hN']; w = 2 * h // NS; assert w * NS == 2 * h; H = []
        for s in range(NS):
            D = (s * w - h, (s + 1) * w - h); row = []
            for l in range(self.n):
                a = (0, 0)
                for c in reversed(b['Pg'][l]): t = times(D, a); a = (c + t[0], c + t[1])
                lo, hi = a[0] - b['K'][l], a[1] + b['K'][l]; m = (lo + hi) // 2; row.append([m, max(m - lo, hi - m) + 2])
            H.append(row)
        return H
