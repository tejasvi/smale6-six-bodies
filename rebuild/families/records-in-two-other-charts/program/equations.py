"""The equations as graphs without repeated nodes, with all derivatives.

Parameters: s, A, Tau. Masses m1 = s^2, h = m1 A, m2 = (1 - m1)(1 + h)/2, m3 = (1 - m1)(1 - h)/2; T = 1 - m1 Tau. Two equations for (u2, u3) (ROOT).
Over a root (u2, u3), five equations for five unknowns, written in three charts:
  h   (x, y, h12, h13, h23)
  x   (X, K, C12, C13, G)   X = u2 x, K = y/x, C12 = h12 x / u2, C13 = h13 y / u2, G = h23 y
  v   (V, K, C12, C13, G)   V = 1/(u2 x), the others as in x
In every chart unknown j is 2^c[j] times the scaled one and equation i is multiplied by 2^r[i]. The order in which the nodes arise is part of the
program: products of double numbers are taken in this order, and the exact test rounds in this order."""
import numpy as np

ONE = 1 << 60


class Graph:
    def __init__(self):
        self.nodes, self.at, self.der = [], {}, {}

    def put(self, *t):
        if t not in self.at:
            self.at[t] = len(self.nodes)
            self.nodes.append(t)
        return self.at[t]

    def cst(self, re, im=0):
        return self.put('cst', re, im)

    def two(self, e):
        return self.cst(ONE << e if e >= 0 else ONE >> -e)

    def add(self, x, y):
        return y if x is None else x if y is None else self.put('add', min(x, y), max(x, y))

    def sub(self, x, y):
        return x if y is None else self.neg(y) if x is None else self.put('sub', x, y)

    def neg(self, x):
        return None if x is None else self.put('neg', x)

    def mul(self, x, y):
        if x is None or y is None:
            return None
        one = self.at.get(('cst', ONE, 0))
        return y if x == one else x if y == one else self.put('mul', min(x, y), max(x, y))

    def smul(self, k, x):
        return None if x is None else x if k == 1 else self.neg(x) if k == -1 else self.put('smul', k, x)

    def pow(self, x, k):
        r = x
        for _ in range(k - 1):
            r = self.mul(r, x)
        return r

    def d(self, x, j):
        """derivative of node x by unknown j, None = zero"""
        if (x, j) not in self.der:
            t = self.nodes[x]
            if t[0] == 'fv':
                r = self.cst(ONE) if t[1] == j else None
            elif t[0] in ('pv', 'cst'):
                r = None
            elif t[0] == 'mul':
                r = self.add(self.mul(self.d(t[1], j), t[2]), self.mul(t[1], self.d(t[2], j)))
            elif t[0] == 'smul':
                r = self.smul(t[1], self.d(t[2], j))
            elif t[0] == 'neg':
                r = self.neg(self.d(t[1], j))
            else:
                r = (self.add if t[0] == 'add' else self.sub)(self.d(t[1], j), self.d(t[2], j))
            self.der[x, j] = r
        return self.der[x, j]


class E:
    """a node with the signs + - * **, whole numbers as factors"""

    def __init__(self, g, n):
        self.g, self.n = g, n

    def __add__(self, o):
        return E(self.g, self.g.add(self.n, o.n))

    def __sub__(self, o):
        return E(self.g, self.g.sub(self.n, o.n))

    def __neg__(self):
        return E(self.g, self.g.neg(self.n))

    def __mul__(self, o):
        if isinstance(o, int):
            return E(self.g, self.g.neg(self.g.smul(-o, self.n)) if o < 0 else self.g.smul(o, self.n))
        return E(self.g, self.g.mul(self.n, o.n))

    __rmul__ = __mul__

    def __pow__(self, k):
        return E(self.g, self.g.pow(self.n, k))


# ---- the two equations for (u2, u3); a number k behind an operation points k nodes back ----
H60 = ONE // 2
ROOT = ([('fv', 0), ('fv', 1), ('pv', 0), ('pv', 1), ('pv', 2), ('cst', ONE, 0), ('cst', H60, 0), ('mul', 5, 5), ('sub', 3, 1), ('mul', 6, 2),
           ('mul', 6, 3), ('sub', 6, 1), ('add', 7, 3), ('mul', 5, 1), ('mul', 8, 1), ('sub', 10, 6), ('mul', 8, 1), ('mul', 11, 1), ('cst', 0, ONE),
           ('add', 8, 1), ('sub', 9, 2), ('mul', 21, 21), ('mul', 21, 21), ('mul', 16, 4), ('mul', 10, 5), ('mul', 25, 1), ('add', 3, 1),
           ('mul', 10, 7), ('mul', 27, 1), ('add', 3, 1), ('mul', 23, 9), ('mul', 9, 1), ('mul', 18, 10), ('add', 2, 1), ('mul', 17, 13),
           ('add', 2, 1)], [29, 35])


def root(prog):
    def rows(g):
        v = []
        for t in prog[0]:
            if t[0] in ('fv', 'pv', 'cst'):
                v.append(g.put(*t))
            elif t[0] == 'smul':
                v.append(g.smul(t[1], v[-t[2]]))
            else:
                v.append(getattr(g, t[0])(v[-t[1]], v[-t[2]]))
        return [v[k] for k in prog[1]]
    return rows


# ---- the five equations ----
def masses(g):
    s, A, Tau = (g.put('pv', k) for k in range(3))
    half, one, mul, add, sub = g.cst(H60), g.cst(ONE), g.mul, g.add, g.sub
    m1 = mul(s, s)
    h = mul(m1, A)
    T = sub(one, mul(m1, Tau))
    om = sub(one, m1)
    m2 = mul(mul(om, add(one, h)), half)
    m3 = mul(mul(om, sub(one, h)), half)
    add(T, g.cst(0, ONE))
    sub(T, g.cst(0, ONE))
    return m1, m2, m3


def unknowns(g, c):
    return [g.mul(g.two(c[j]), g.put('fv', j)) for j in range(5)]


def chart_h(g, r, c):
    m1, m2, m3 = masses(g)
    one, mul, add, sub = g.cst(ONE), g.mul, g.add, g.sub
    u2, u3 = g.put('pv', 3), g.put('pv', 4)
    x, y, h12, h13, h23 = unknowns(g, c)

    def sq(e):
        return mul(e, e)

    def cube(e):
        return mul(sq(e), e)
    a, b = sq(u2), sq(u3)
    x2, y2 = sq(x), sq(y)
    G = add(mul(b, add(mul(m1, a), mul(m2, cube(x)))), mul(mul(m3, cube(y)), a))
    F2 = sub(mul(mul(sq(h12), sub(a, one)), sub(x2, a)), a)
    F3 = sub(mul(mul(sq(h13), sub(b, one)), sub(y2, b)), b)
    F4 = sub(mul(mul(sq(h23), sub(b, a)), sub(mul(a, y2), mul(b, x2))), mul(a, b))
    a2, b2 = sq(a), sq(b)
    F5 = sub(sub(mul(mul(cube(h12), x), sub(a2, x2)), mul(mul(cube(h13), y), sub(b2, y2))),
             mul(mul(mul(cube(h23), x), y), sub(mul(a2, y2), mul(b2, x2))))
    return [mul(g.two(r[i]), f) for i, f in enumerate([G, F2, F3, F4, F5])]


def nodes_of(g, r, rows):
    return [g.mul(g.two(r[i]), q.n) for i, q in enumerate(rows)]


def chart_x(g, r, c):
    m1, m2, m3 = (E(g, v) for v in masses(g))
    u2, u3 = E(g, g.put('pv', 3)), E(g, g.put('pv', 4))
    X, K, C12, C13, G = (E(g, v) for v in unknowns(g, c))
    one = E(g, g.cst(ONE))
    a, b = u2 * u2, u3 * u3
    F1 = X ** 3 * (m2 * b + m3 * a * K ** 3) + m1 * u2 ** 5 * b
    F2 = C12 ** 2 * (a - one) * (X ** 2 - a * a) - X ** 2
    F3 = a * C13 ** 2 * (b - one) * (K ** 2 * X ** 2 - a * b) - b * K ** 2 * X ** 2
    F4 = G ** 2 * (b - a) * (a * K ** 2 - b) - a * b * K ** 2
    F5 = (a * a * C12 ** 3 * K ** 2 * (u2 ** 6 - X ** 2) - a * a * C13 ** 3 * (a * b * b - K ** 2 * X ** 2)
          - G ** 3 * X ** 3 * (a * a * K ** 2 - b * b))
    return nodes_of(g, r, [F1, F2, F3, F4, F5])


def chart_v(g, r, c):
    m1, m2, m3 = (E(g, v) for v in masses(g))
    u2, u3 = E(g, g.put('pv', 3)), E(g, g.put('pv', 4))
    V, K, C12, C13, G = (E(g, v) for v in unknowns(g, c))
    one = E(g, g.cst(ONE))
    a, b = u2 * u2, u3 * u3
    F1 = (m2 * b + m3 * a * K ** 3) + m1 * u2 ** 5 * b * V ** 3
    F2 = C12 ** 2 * (a - one) * (one - a * a * V ** 2) - one
    F3 = a * C13 ** 2 * (b - one) * (K ** 2 - a * b * V ** 2) - b * K ** 2
    F4 = G ** 2 * (b - a) * (a * K ** 2 - b) - a * b * K ** 2
    F5 = (a * a * C12 ** 3 * K ** 2 * (u2 ** 6 * V ** 3 - V) - a * a * C13 ** 3 * (a * b * b * V ** 3 - K ** 2 * V)
          - G ** 3 * (a * a * K ** 2 - b * b))
    return nodes_of(g, r, [F1, F2, F3, F4, F5])


CHARTS = dict(h=chart_h, x=chart_x, v=chart_v)
OPS = dict(fv=0, pv=1, cst=2, add=3, sub=4, neg=5, mul=6, smul=7)


class System:
    """n equations with all derivatives: Newton steps (compiled) and the matrix of derivatives (numpy)"""

    def __init__(self, n, rows, *arg):
        self.n, self.g = n, Graph()
        self.F = rows(self.g, *arg)
        zero = self.g.cst(0)
        self.J = [zero if d is None else d for d in (self.g.d(f, j) for f in self.F for j in range(n))]
        order = self.needed(self.F + self.J)
        pos = {v: i for i, v in enumerate(order)}
        op, a1, a2, cr, ci = (np.zeros(len(order), t) for t in (np.int32, np.int32, np.int32, float, float))
        for i, v in enumerate(order):
            t = self.g.nodes[v]
            op[i] = OPS[t[0]]
            if t[0] == 'cst':
                cr[i], ci[i] = t[1] / ONE, t[2] / ONE
            elif t[0] == 'smul':
                cr[i], a1[i] = t[1], pos[t[2]]
            elif t[0] in ('fv', 'pv'):
                a1[i] = t[1]
            else:
                a1[i], a2[i] = pos[t[1]], pos[t[-1]]
        self.arrays = (op, a1, a2, cr, ci, np.array([pos[f] for f in self.F], np.int32), np.array([pos[f] for f in self.J], np.int32))

    def needed(self, outs):
        need, stack = set(), list(outs)
        while stack:
            v = stack.pop()
            if v not in need:
                need.add(v)
                t = self.g.nodes[v]
                stack += t[1:] if t[0] in ('add', 'sub', 'mul', 'neg') else t[2:] if t[0] == 'smul' else []
        return sorted(need)

    def matrix(self, z, pv):
        """the matrix of derivatives at many points"""
        val = {}
        for v in self.needed(self.J):
            t = self.g.nodes[v]
            if t[0] == 'fv':
                r = z[t[1]]
            elif t[0] == 'pv':
                r = pv[t[1]]
            elif t[0] == 'cst':
                r = complex(t[1] / ONE, t[2] / ONE)
            elif t[0] == 'add':
                r = val[t[1]] + val[t[2]]
            elif t[0] == 'sub':
                r = val[t[1]] - val[t[2]]
            elif t[0] == 'neg':
                r = -val[t[1]]
            elif t[0] == 'smul':
                r = t[1] * val[t[2]]
            else:
                r = val[t[1]] * val[t[2]]
            val[v] = r
        return [[val[self.J[i * self.n + j]] for j in range(self.n)] for i in range(self.n)]


def balance(J):
    """powers of two for the rows and columns that bring the largest entries near 1"""
    A = np.abs(J)
    r, c = np.zeros(5), np.zeros(5)
    for _ in range(8):
        B = A * np.exp2(r)[:, None] * np.exp2(c)[None, :]
        r -= np.log2(np.maximum(B.max(axis=1), 1e-300))
        B = A * np.exp2(r)[:, None] * np.exp2(c)[None, :]
        c -= np.log2(np.maximum(B.max(axis=0), 1e-300))
    return tuple(int(round(v)) for v in r), tuple(int(round(v)) for v in c)


def program(rows, r=None, c=None):
    """the equations as a list of operations, operands counted backwards, for the exact test (exact.py). The powers of two are filled in at the end: a
    factor 1 stays a multiplication there, with its rounding"""
    g = Graph()
    F = rows(g) if r is None else rows(g, range(1001, 1006), range(2001, 2006))
    fill = {} if r is None else {ONE << k + i: e for k, v in ((1001, r), (2001, c)) for i, e in enumerate(v)}
    need, stack = set(), list(F)
    while stack:
        v = stack.pop()
        if v not in need:
            need.add(v)
            t = g.nodes[v]
            stack += t[1:] if t[0] in ('add', 'sub', 'mul', 'neg') else t[2:] if t[0] == 'smul' else []
    order = sorted(need)
    pos, prog = {v: i for i, v in enumerate(order)}, []
    for i, v in enumerate(order):
        t = g.nodes[v]
        if t[0] == 'cst' and t[1] in fill:
            t = ('cst', ONE << fill[t[1]] if fill[t[1]] >= 0 else ONE >> -fill[t[1]], 0)
        elif t[0] in ('add', 'sub', 'mul', 'neg'):
            t = (t[0],) + tuple(i - pos[x] for x in t[1:])
        elif t[0] == 'smul':
            t = ('times', t[1], i - pos[t[2]])
        prog.append(t)
    return prog, [pos[f] for f in F]
