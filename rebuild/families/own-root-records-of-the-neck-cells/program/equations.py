"""The equations, for double numbers and as programs for the exact test (exact.py): two for the root (u2, u3), and over it five for (x, y, h12, h13, h23)."""
import ctypes

import numpy as np

import exact
from exact import ONE

H60, NEWTON = ONE // 2, []


def load(path):
    f = ctypes.CDLL(path).newton_steps
    vp, ci = ctypes.c_void_p, ctypes.c_int
    f.argtypes = [ci, vp, vp, vp, vp, vp, ci, vp, vp, ci, vp, vp, ci, vp, vp]
    NEWTON[:] = [f]


ROOT = ([('cst', ONE, 0), ('cst', ONE // 2, 0), ('cst', ONE // 4, 0), ('cst', 0, 0), ('cst', 0, ONE), ('pv', 0), ('pv', 1), ('pv', 2),
         ('mul', 3, 3), ('sub', 9, 1), ('mul', 4, 2), ('add', 11, 1), ('mul', 3, 1), ('sub', 13, 3), ('mul', 5, 1), ('mul', 8, 7),
         ('sub', 16, 1), ('mul', 16, 5), ('mul', 17, 4), ('add', 15, 3), ('sub', 4, 16), ('fv', 0), ('fv', 1), ('mul', 4, 4), ('mul', 15, 15),
         ('mul', 16, 1), ('mul', 25, 1), ('mul', 20, 12), ('times', 2, 21), ('sub', 2, 1), ('times', 2, 30), ('times', 6, 23), ('mul', 24, 1),
         ('mul', 27, 1), ('mul', 28, 1), ('add', 5, 1), ('mul', 7, 1), ('times', 4, 33), ('mul', 22, 1), ('mul', 33, 1), ('times', 3, 40),
         ('mul', 33, 33), ('mul', 36, 1), ('mul', 37, 1), ('add', 4, 1), ('mul', 6, 1), ('add', 10, 1), ('mul', 21, 1), ('mul', 36, 25),
         ('mul', 37, 1), ('mul', 29, 29), ('mul', 1, 1), ('mul', 3, 1), ('times', 4, 30), ('mul', 46, 1), ('mul', 43, 1), ('mul', 35, 6),
         ('mul', 2, 1), ('add', 6, 1), ('mul', 51, 5), ('add', 13, 1), ('mul', 11, 1), ('add', 4, 1), ('times', 2, 40), ('mul', 52, 1),
         ('mul', 53, 1), ('mul', 45, 1), ('add', 5, 1), ('mul', 60, 5), ('mul', 57, 1), ('add', 3, 1), ('times', 2, 63), ('mul', 53, 1),
         ('mul', 61, 54), ('mul', 53, 1), ('add', 3, 1), ('mul', 62, 56), ('mul', 55, 1), ('add', 3, 1)], [70, 78])
FIVE = ([('pv', 0), ('pv', 1), ('cst', H60, 0), ('cst', ONE, 0), ('mul', 4, 4), ('mul', 4, 1), ('sub', 3, 2), ('add', 4, 2), ('mul', 2, 1),
         ('mul', 7, 1), ('sub', 7, 5), ('mul', 5, 1), ('mul', 10, 1), ('pv', 3), ('pv', 4), ('c', 0), ('fv', 0), ('mul', 2, 1), ('c', 1),
         ('fv', 1), ('mul', 2, 1), ('c', 2), ('fv', 2), ('mul', 2, 1), ('c', 3), ('fv', 3), ('mul', 2, 1), ('c', 4), ('fv', 4), ('mul', 2, 1),
         ('mul', 17, 17), ('mul', 17, 17), ('mul', 15, 15), ('mul', 13, 13), ('mul', 30, 4), ('mul', 18, 3), ('mul', 27, 1), ('add', 3, 1),
         ('mul', 7, 1), ('mul', 19, 6), ('mul', 28, 1), ('mul', 11, 1), ('add', 4, 1), ('mul', 20, 20), ('sub', 14, 41), ('mul', 2, 1),
         ('sub', 14, 16), ('mul', 2, 1), ('sub', 1, 18), ('mul', 23, 23), ('sub', 19, 47), ('mul', 2, 1), ('sub', 19, 21), ('mul', 2, 1),
         ('sub', 1, 23), ('mul', 26, 26), ('sub', 25, 26), ('mul', 2, 1), ('mul', 28, 25), ('mul', 28, 27), ('sub', 2, 1), ('mul', 4, 1),
         ('mul', 32, 31), ('sub', 2, 1), ('mul', 34, 34), ('mul', 34, 34), ('mul', 43, 23), ('mul', 50, 1), ('sub', 4, 36), ('mul', 2, 1),
         ('mul', 44, 21), ('mul', 51, 1), ('sub', 7, 39), ('mul', 2, 1), ('sub', 5, 1), ('mul', 46, 20), ('mul', 59, 1), ('mul', 57, 1),
         ('mul', 45, 14), ('mul', 47, 14), ('sub', 2, 1), ('mul', 4, 1), ('sub', 8, 1), ('r', 0), ('mul', 42, 1), ('r', 1), ('mul', 38, 1),
         ('r', 2), ('mul', 34, 1), ('r', 3), ('mul', 27, 1), ('r', 4), ('mul', 10, 1)], [84, 86, 88, 90, 92])


class Graph:
    """nodes without repetition, None = zero"""

    def __init__(self):
        self.nodes, self.at, self.der = [], {}, {}

    def put(self, *t):
        if t not in self.at:
            self.at[t] = len(self.nodes)
            self.nodes.append(t)
        return self.at[t]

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

    def times(self, k, x):
        return None if x is None else self.put('times', k, x)

    def d(self, x, j):
        if (x, j) not in self.der:
            t = self.nodes[x]
            if t[0] == 'fv':
                r = self.put('cst', ONE, 0) if t[1] == j else None
            elif t[0] in ('pv', 'cst'):
                r = None
            elif t[0] == 'times':
                r = self.times(t[1], self.d(t[2], j))
            elif t[0] == 'mul':
                r = self.add(self.mul(self.d(t[1], j), t[2]), self.mul(t[1], self.d(t[2], j)))
            else:
                r = (self.add if t[0] == 'add' else self.sub)(self.d(t[1], j), self.d(t[2], j))
            self.der[x, j] = r
        return self.der[x, j]


def root_rows(g):
    v = []
    for t in ROOT[0]:
        v.append(g.put(*t) if t[0] in ('fv', 'pv', 'cst') else g.times(t[1], v[-t[2]]) if t[0] == 'times' else getattr(g, t[0])(v[-t[1]], v[-t[2]]))
    return [v[k] for k in ROOT[1]]


def scale(e):
    return ('cst', ONE << e if e >= 0 else ONE >> -e, 0)


def five_rows(g, rexp=None, cexp=None):
    """G = U3 (m1 U2 + m2 x^3) + m3 y^3 U2 and four more equations; unknown j is 2^cexp[j] times the scaled one, row i is multiplied by 2^rexp[i]"""
    s, A, Tau = (g.put('pv', k) for k in range(3))
    half, one, mul, add, sub = g.put('cst', H60, 0), g.put('cst', ONE, 0), g.mul, g.add, g.sub
    m1 = mul(s, s)
    h = mul(m1, A)
    T = sub(one, mul(m1, Tau))
    om = sub(one, m1)
    m2 = mul(mul(om, add(one, h)), half)
    m3 = mul(mul(om, sub(one, h)), half)
    add(T, g.put('cst', 0, ONE))
    sub(T, g.put('cst', 0, ONE))
    u2, u3 = g.put('pv', 3), g.put('pv', 4)
    if cexp is None:
        x, y, h12, h13, h23 = (g.put('fv', j) for j in range(5))
    else:
        x, y, h12, h13, h23 = [mul(g.put(*scale(cexp[j])), g.put('fv', j)) for j in range(5)]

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
    rows = [G, F2, F3, F4, F5]
    return rows if rexp is None else [mul(g.put(*scale(rexp[i])), f) for i, f in enumerate(rows)]


class System:
    """n equations as a graph with all derivatives, for double numbers"""

    def __init__(self, n, rows, *arg):
        self.n, self.g = n, Graph()
        self.F = rows(self.g, *arg)
        zero = self.g.put('cst', 0, 0)
        self.J = []
        for f in self.F:
            for j in range(n):
                d = self.g.d(f, j)
                self.J.append(zero if d is None else d)
        order = self.needed(self.F + self.J)
        pos = {v: i for i, v in enumerate(order)}
        op, a1, a2, cr, ci = (np.zeros(len(order), t) for t in (np.int32, np.int32, np.int32, float, float))
        for i, v in enumerate(order):
            t = self.g.nodes[v]
            op[i] = exact.OPS[t[0]]
            if t[0] == 'cst':
                cr[i], ci[i] = t[1] / ONE, t[2] / ONE
            elif t[0] in ('fv', 'pv'):
                a1[i] = t[1]
            elif t[0] == 'times':
                cr[i], a1[i] = t[1], pos[t[2]]
            else:
                a1[i], a2[i] = pos[t[1]], pos[t[-1]]
        self.arrays = (op, a1, a2, cr, ci, np.array([pos[f] for f in self.F], np.int32), np.array([pos[f] for f in self.J], np.int32),
                       np.empty(64 * len(order), complex))

    def needed(self, outs):
        need, stack = set(), list(outs)
        while stack:
            v = stack.pop()
            if v not in need:
                need.add(v)
                t = self.g.nodes[v]
                stack += t[1:] if t[0] in ('add', 'sub', 'mul', 'neg') else t[2:] if t[0] == 'times' else []
        return sorted(need)

    def newton(self, z, pv, steps):
        shape = np.broadcast(*z, *pv).shape
        Z, PV = (np.empty((len(v), int(np.prod(shape))), complex) for v in (z, pv))
        for A, v in ((Z, z), (PV, pv)):
            for k, x in enumerate(v):
                A[k] = x
        op, a1, a2, cr, ci, fo, jo, work = (a.ctypes.data_as(ctypes.c_void_p) for a in self.arrays)
        err = np.zeros(1)
        if NEWTON[0](len(self.arrays[0]), op, a1, a2, cr, ci, self.n, fo, jo, Z.shape[1], PV.ctypes.data_as(ctypes.c_void_p), Z.ctypes.data_as(ctypes.c_void_p),
                  steps, err.ctypes.data_as(ctypes.c_void_p), work):
            raise np.linalg.LinAlgError('zero pivot')
        return [Z[k] for k in range(self.n)], float(err[0])

    def matrix(self, z, pv):
        """the matrix of derivatives by numpy"""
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
            elif t[0] == 'times':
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
