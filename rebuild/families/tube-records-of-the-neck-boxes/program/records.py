#!/usr/bin/env python3
"""records.py LIBRARIES OUT MODULE [MODULE ..]: the Lean text of each MODULE, written to OUT/<its path>.lean; LIBRARIES = folder with newton.so and exact.so

A record belongs to a box of three parameters (s, A, Tau) and to one of the four roots (u2, u3) of two equations. It holds a tube around this
root over the whole box and, above it, a tube around each solution (x, y, h12, h13, h23) of five more equations: centres (polynomials of
degree 6 in the parameters), radii, an approximate inverse of the matrix of derivatives, and for each two tubes a number that says why they
are disjoint. All of it is computed from the box. The centres and inverses are found with double numbers: Newton steps from the middle of the box
out to the 16 x 16 x 16 points with |z| = 1, then a discrete Fourier transform. The radii and all tests are exact (exact.py)."""
import ctypes
import math
import os
import re
import sys
from fractions import Fraction as Fr

import numpy as np

import exact
from exact import K, ONE
from start_values import start_values

HERE, N = os.path.dirname(os.path.abspath(__file__)), 16
sys.set_int_max_str_digits(0)

# ---- the equations: once as graphs for double numbers, once as programs for the exact test ----
H60 = ONE // 2
ROOT = ([('fv', 0), ('fv', 1), ('pv', 0), ('pv', 1), ('pv', 2), ('cst', ONE, 0), ('cst', H60, 0), ('mul', 5, 5), ('sub', 3, 1), ('mul', 6, 2),
         ('mul', 6, 3), ('sub', 6, 1), ('add', 7, 3), ('mul', 5, 1), ('mul', 8, 1), ('sub', 10, 6), ('mul', 8, 1), ('mul', 11, 1), ('cst', 0, ONE),
         ('add', 8, 1), ('sub', 9, 2), ('mul', 21, 21), ('mul', 21, 21), ('mul', 16, 4), ('mul', 10, 5), ('mul', 25, 1), ('add', 3, 1),
         ('mul', 10, 7), ('mul', 27, 1), ('add', 3, 1), ('mul', 23, 9), ('mul', 9, 1), ('mul', 18, 10), ('add', 2, 1), ('mul', 17, 13),
         ('add', 2, 1)], [29, 35])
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

    def d(self, x, j):
        if (x, j) not in self.der:
            t = self.nodes[x]
            if t[0] == 'fv':
                r = self.put('cst', ONE, 0) if t[1] == j else None
            elif t[0] in ('pv', 'cst'):
                r = None
            elif t[0] == 'mul':
                r = self.add(self.mul(self.d(t[1], j), t[2]), self.mul(t[1], self.d(t[2], j)))
            else:
                r = (self.add if t[0] == 'add' else self.sub)(self.d(t[1], j), self.d(t[2], j))
            self.der[x, j] = r
        return self.der[x, j]


def root_rows(g):
    v = []
    for t in ROOT[0]:
        v.append(g.put(*t) if t[0] in ('fv', 'pv', 'cst') else getattr(g, t[0])(v[-t[1]], v[-t[2]]))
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
                stack += t[1:] if t[0] in ('add', 'sub', 'mul', 'neg') else []
        return sorted(need)

    def newton(self, z, pv, steps):
        shape = np.broadcast(*z, *pv).shape
        Z, PV = (np.empty((len(v), int(np.prod(shape))), complex) for v in (z, pv))
        for A, v in ((Z, z), (PV, pv)):
            for k, x in enumerate(v):
                A[k] = x
        op, a1, a2, cr, ci, fo, jo, work = (a.ctypes.data_as(ctypes.c_void_p) for a in self.arrays)
        err = np.zeros(1)
        if NEWTON(len(self.arrays[0]), op, a1, a2, cr, ci, self.n, fo, jo, Z.shape[1], PV.ctypes.data_as(ctypes.c_void_p), Z.ctypes.data_as(ctypes.c_void_p),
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
            else:
                r = val[t[1]] * val[t[2]]
            val[v] = r
        return [[val[self.J[i * self.n + j]] for j in range(self.n)] for i in range(self.n)]


# ---- centres and inverses over a box ----
W = np.array([complex(*map(float.fromhex, w.split(","))) for w in """                 the points exp(2 pi i k / 16), bit by bit
    0x1.0000000000000p+0,0x0.0p+0 0x1.d906bcf328d46p-1,0x1.87de2a6aea963p-2 0x1.6a09e667f3bcdp-1,0x1.6a09e667f3bccp-1
    0x1.87de2a6aea964p-2,0x1.d906bcf328d46p-1 0x1.1a62633145c07p-54,0x1.0000000000000p+0 -0x1.87de2a6aea962p-2,0x1.d906bcf328d46p-1
    -0x1.6a09e667f3bccp-1,0x1.6a09e667f3bcdp-1 -0x1.d906bcf328d46p-1,0x1.87de2a6aea965p-2 -0x1.0000000000000p+0,0x1.1a62633145c07p-53
    -0x1.d906bcf328d47p-1,-0x1.87de2a6aea961p-2 -0x1.6a09e667f3bcep-1,-0x1.6a09e667f3bccp-1 -0x1.87de2a6aea96dp-2,-0x1.d906bcf328d44p-1
    -0x1.a79394c9e8a0ap-53,-0x1.0000000000000p+0 0x1.87de2a6aea967p-2,-0x1.d906bcf328d45p-1 0x1.6a09e667f3bcbp-1,-0x1.6a09e667f3bcep-1
    0x1.d906bcf328d44p-1,-0x1.87de2a6aea96ep-2""".split("\n", 1)[1].split()])
TORUS = [t.ravel() for t in np.meshgrid(W, W, W, indexing='ij')]
POWERS = [[t ** k for k in range(7)] for t in TORUS]
STEPS = np.linspace(0, 1, 33)


class Box:
    def __init__(self, sc, rs, A0, A1, U0, U1):
        self.par = (sc, rs), ((A0 + A1) / 2, (A1 - A0) / 2), ((U0 + U1) / 2, (U1 - U0) / 2)
        self.centre = tuple(float(c) for c, _ in self.par)
        self.pins = []
        for i, (c, r) in enumerate(self.par):
            co = [0] * len(K)
            co[0], co[K.index(tuple(int(j == i) for j in range(3)))] = int(c * ONE), int(r * ONE)
            self.pins.append(exact.model((co, [0] * len(K))))

    def pv(self, sv):
        return [np.asarray(float(c) + float(r) * (sv * t), dtype=complex) for (c, r), t in zip(self.par, TORUS)]


def track(system, z0, pv):
    """from the middle of the box to the points |z| = 1 in 33 steps; the points of every step"""
    z, path = [np.full(N ** 3, v, dtype=complex) for v in z0], []
    for i, sv in enumerate(STEPS):
        z = [v.copy() for v in system.newton(z, pv(i, sv), 4)[0]]
        path.append(z)
    return path


def coefficients(vals, deg):
    C = np.fft.fftn(np.asarray(vals).reshape(N, N, N), axes=(-3, -2, -1)) / N ** 3
    return {(i, j, k): C[i, j, k] for i in range(deg + 1) for j in range(deg + 1 - i) for k in range(deg + 1 - i - j)}


def whole(co):
    return tuple([int(round(float(part(co[a])) * ONE)) if a in co else 0 for a in K] for part in (np.real, np.imag))


def tube(system, test, z, pv, pins, dy):
    """centres, radii and inverse of the matrix of derivatives (polynomials of degree dy) from the values z on the torus, or None"""
    cos = [coefficients(v, 6) for v in z]
    cen = [whole(co) for co in cos]
    p0, p1, p2 = POWERS
    c = [sum(v * p0[i] * p1[j] * p2[k] for (i, j, k), v in co.items()) for co in cos]
    n, J = system.n, system.matrix(c, pv)
    J = np.stack([np.stack([np.broadcast_to(np.asarray(J[i][j], dtype=complex), N ** 3) for j in range(n)], -1) for i in range(n)], -2)
    Yv = np.linalg.inv(J)
    Y = [[whole(coefficients(Yv[..., i, j], dy)) for j in range(n)] for i in range(n)]
    rad = test.radii(cen, Y, pins)
    return rad and (cen, rad, Y)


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


SYSTEMS = {}


def equations():
    """the two equations of the root with their test, and the five others at one point"""
    if not SYSTEMS:
        SYSTEMS['root'], SYSTEMS['plain'] = (System(2, root_rows), exact.Test(2, *ROOT)), System(5, five_rows)
    return SYSTEMS['root'] + (SYSTEMS['plain'],)


def carried(first, box, number):
    """start values found at the centre of another box and carried here in 24 steps; found anew here if two of them come close or a step is bad"""
    u2, u3, start = start_values(*first.centre, number)
    rsys, _, plain = equations()
    s, A, Tau = first.centre
    e = s * s
    T = 1 - Tau * e
    t = T ** (1 / 3) if T > 0 else -((-T) ** (1 / 3))
    p = math.sqrt(e), A * e / e, (1 - t ** 3) / e
    zr, zs, worst = [np.array([u2]), np.array([u3])], [np.array(v) for v in zip(*start)], 0.0
    for k in range(1, 25):
        q = [a + (b - a) * (k / 24) for a, b in zip(p, box.centre)]
        zr, er = rsys.newton(zr, [np.array([complex(v)]) for v in q], 5)
        zs, es = plain.newton(zs, [np.full(len(start), complex(v)) for v in q + [zr[0][0], zr[1][0]]], 5)
        worst = max(worst, er, es)
    Z = np.stack(zs, -1)
    gap = float((np.abs(Z[:, None, :] - Z[None, :, :]).max(-1) + np.eye(len(Z)) * 9).min())
    if gap < 1e-6 or not math.isfinite(worst) or worst > 1e-8:
        return start_values(*box.centre, number)
    return complex(zr[0][0]), complex(zr[1][0]), [tuple(complex(v) for v in z) for z in Z]


def five(rexp, cexp):
    if (rexp, cexp) not in SYSTEMS:
        prog = [scale({'c': cexp, 'r': rexp}[t[0]][t[1]]) if t[0] in ('c', 'r') else t for t in FIVE[0]]
        SYSTEMS[rexp, cexp] = System(5, five_rows, rexp, cexp), exact.Test(5, prog, FIVE[1])
    return SYSTEMS[rexp, cexp]


def record(box, u2, u3, start):
    """the root tube and the list of the tubes above it: (index, rexp, cexp, centres, radii, inverse)"""
    rsys, rtest, plain = equations()
    path = track(rsys, (u2, u3), lambda i, sv: box.pv(sv))
    root = tube(rsys, rtest, path[-1], box.pv(1.0), box.pins, 2)
    if not root or not all(exact.away_from_zero(c, r) for c, r in zip(root[0], root[1])):
        raise SystemExit('no tube around the root')
    pins = box.pins + [exact.model(c, r) for c, r in zip(root[0], root[1])]
    point = [np.array([complex(v)]) for v in box.centre + (u2, u3)]
    out = []
    for idx, z in enumerate(start):
        J = plain.matrix([np.array([v]) for v in z], point)
        rexp, cexp = balance(np.array([[complex(np.ravel(J[i][j])[0]) for j in range(5)] for i in range(5)]))
        try:
            system, test = five(rexp, cexp)
            zt = track(system, [z[j] / 2.0 ** cexp[j] for j in range(5)], lambda i, sv: box.pv(sv) + path[i])[-1]
            pv = box.pv(1.0) + path[-1]
            t = tube(system, test, zt, pv, pins, 2) or tube(system, test, zt, pv, pins, 6)
        except (np.linalg.LinAlgError, ValueError, FloatingPointError, OverflowError):
            continue
        if t and all(exact.away_from_zero(t[0][j], t[1][j]) for j in range(2)):
            out.append((idx, rexp, cexp) + t)
    return root, out


def disjoint(tubes):
    """for each two tubes: j if their discs in unknown j are apart, 5 + j if the difference of the centres shows it, -1 if nothing does"""
    kmax = max([0] + [-min(t[2]) for t in tubes])
    U = [[([v << t[2][j] + kmax for v in t[3][j][0]], [v << t[2][j] + kmax for v in t[3][j][1]], t[4][j] << t[2][j] + kmax) for j in range(5)] for t in tubes]
    discs = [[exact.disc(u[:2], u[2]) for u in row] for row in U]
    wit = []
    for i in range(len(U)):
        for k in range(i + 1, len(U)):
            w = next((j for j, (a, b) in enumerate(zip(discs[i], discs[k])) if (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2 > (a[2] + b[2]) ** 2), -1)
            if w < 0:
                for j in range(5):
                    (ra, ia, qa), (rb, ib, qb) = U[i][j], U[k][j]
                    rest = sum(abs(p - q) for p, q in zip(ra[1:], rb[1:])) + sum(abs(p - q) for p, q in zip(ia[1:], ib[1:]))
                    if max(abs(ra[0] - rb[0]), abs(ia[0] - ib[0])) - rest > qa + qb:
                        w = 5 + j
                        break
            wit.append((i, k, w))
    return wit


# ---- the text ----
ORDER = [0, 1, 13, 169, 2, 14, 26, 170, 182, 338, 3, 15, 27, 39, 171, 183, 195, 339, 351, 507, 4, 16, 28, 40, 52, 172, 184, 196, 208, 340, 352, 364, 508,
         520, 676, 5, 17, 29, 41, 53, 65, 173, 185, 197, 209, 221, 341, 353, 365, 377, 509, 521, 533, 677, 689, 845, 6, 18, 30, 42, 54, 66, 78, 174, 186,
         198, 210, 222, 234, 342, 354, 366, 378, 390, 510, 522, 534, 546, 678, 690, 702, 846, 858, 1014]
PLACE = [[a[0] + 13 * a[1] + 169 * a[2] for a in K].index(p) for p in ORDER]


def packed(coefs):
    """one number: power of two (8 bits), width (8), count (10), then sign and size of each coefficient"""
    v = [coefs[p] for p in PLACE]
    while v and v[-1] == 0:
        v.pop()
    e = min([min((x & -x).bit_length() - 1 for x in v if x)] + [255]) if v else 0
    w = max([(abs(x) >> e).bit_length() for x in v] + [0]) + 1
    return e | w << 8 | len(v) << 16 | sum((abs(x) >> e << 1 | (x < 0)) << w * k for k, x in enumerate(v)) << 26


def text(module, box, root, tubes, wit, number, word):
    """word: '' or 'noncomputable ' before the numbers"""
    tag, n = module.split('.')[-1], len(tubes)
    flat = [packed(p) for c in root[0] for p in c] + root[1] + [packed(p) for row in root[2] for c in row for p in c]
    L = ['import D3PTMN3BRec_v1', 'import N3BComposeV1', '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', '',
         '/-! %s (generated by pmReplay2 py/n3b_emit_v2.py; do not edit): NECK3 bulk record %s, root %s, %d classes, split checks. -/'
         % (module, tag, number, n), '', 'namespace %s' % module, '', 'open D3PTM.N3B', '',
         word + 'def bx : List Int := [%s]' % ', '.join(str(int(v * ONE)) for p in box.par for v in p), '',
         word + 'def rl : List Nat := [%s]' % ', '.join('0x%x' % v for v in flat), '', '']
    for i, (_, rexp, cexp, cen, rad, Y) in enumerate(tubes):
        v = [e + 60 for e in rexp + cexp] + [packed(p) for c in cen for p in c] + rad + [packed(p) for row in Y for c in row for p in c]
        for c, r in zip(cen, rad):
            a, b, q = exact.disc(c, r)
            v += [2 * a if a >= 0 else -2 * a - 1, 2 * b if b >= 0 else -2 * b - 1, q]
        L.append(word + 'def c%d : List Nat := [%s]' % (i, ', '.join('0x%x' % x for x in v)))
    rows = [[] for _ in range(max(n - 1, 0))]
    for i, _, w in wit:
        rows[i].append(w)
    L += [word + 'def w%d : List Nat := [%s]' % (i, ', '.join(map(str, r))) for i, r in enumerate(rows)]
    L += ['', 'theorem root_ok : rootOK bx (decR rl) = true := by decide +kernel', '']
    L += ['theorem cls_%d : classOK (cpins bx (decR rl)) (decC c%d) = true := by decide +kernel' % (i, i) for i in range(n)] + ['']

    def tail(i):
        return ', '.join('decC c%d' % j for j in range(i, n))

    def nest(i):
        return ''.join('(w%d ++ ' % j for j in range(i, n - 1)) + '[]' + ')' * max(n - 1 - i, 0)
    L += ['theorem row_%d : (pairsFrom (decC c%d) [%s] w%d).1 = true := by decide +kernel' % (i, i, tail(i + 1), i) for i in range(n - 1)]
    L += ['', 'noncomputable def cs : List CRec := [%s]' % tail(0), '', '/-- the record check, composed from the split checks -/',
          'theorem rec_ok : recOK bx (decR rl) cs %s = true :=' % nest(0), '  Compose.recOK_of_parts root_ok']
    if n:
        L.append('    (by simp only [cs, List.all_cons, List.all_nil, %s, Bool.and_true, Bool.true_and])' % ', '.join('cls_%d' % i for i in range(n)))
    else:
        L.append('    rfl')
    L += ['    rfl', '    (by', '      simp only [cs]']
    L += ['      rw [Compose.disjOK_cons_append (decC c%d) [%s] w%d %s rfl, row_%d, Bool.true_and]' % (i, tail(i + 1), i, nest(i + 1), i) for i in range(n - 1)]
    return '\n'.join(L + ['      rfl)', '', 'end %s' % module, '', '#print axioms %s.rec_ok' % module]) + '\n'


# ---- one module ----
def word(module):
    """the first records were printed with def, all later ones with noncomputable def; two early ones were printed again later"""
    m = re.match(r'N3BRecs\.N3B_s17o128_r0_00([01])\..*_b(\d+)$', module)
    early = '.N3_' in module and not re.search(r's129o512_r3_b0041[78]$', module)
    return '' if early or m and int(m[2]) <= 43083 and int(m[2]) not in (43078, 43079) else 'noncomputable '


def place(module):
    """the box of a module, the index of its root and the start values. Slab k/128, box number b >= 40000: a grid of 1/8 by 1/4 for A and Tau.
    The early records (slab k/128 or k/512, names N3_..) have their boxes in data/early_boxes.tsv, with the first box of each list"""
    m = re.fullmatch(r'N3BRecs\.(N3B?_(s(\d+)o(128|512)_r([0-3]))_\d+)\.(\2_b(\d{5}))', module)
    if not m:
        raise SystemExit('no such record: ' + module)
    k, den, number, b = int(m[3]), int(m[4]), int(m[5]), int(m[7])
    slab = Fr(k, den), Fr(1, 128) if den == 128 else Fr(5, 512)
    if m[1].startswith('N3B_') and den == 128 and b >= 40000:
        i, j = divmod(b - 40000, 64)
        box = Box(*slab, Fr(i, 8) - 8, Fr(i + 1, 8) - 8, Fr(j, 4), Fr(j + 1, 4))
        return box, number, start_values(*box.centre, number)
    with open(os.path.join(HERE, '..', 'data', 'early_boxes.tsv')) as f:
        rows = dict(line.rstrip('\n').split('\t', 1) for line in f if line[0] != '#')
    first, box = (Box(*slab, *map(Fr, rows[w].split('\t'))) for w in (m[1], m[6]))
    return box, number, carried(first, box, number)


def main():
    global NEWTON
    if os.environ.get('OPENBLAS_CORETYPE') != 'Haswell' or 'X86_V4' not in os.environ.get('NPY_DISABLE_CPU_FEATURES', ''):
        print('the settings of make.sh are missing: the last digits of the inverses can differ from the published files', file=sys.stderr)
    exact.load(os.path.join(os.path.abspath(sys.argv[1]), 'exact.so'))
    NEWTON = ctypes.CDLL(os.path.join(os.path.abspath(sys.argv[1]), 'newton.so')).newton_steps
    vp, ci = ctypes.c_void_p, ctypes.c_int
    NEWTON.argtypes = [ci, vp, vp, vp, vp, vp, ci, vp, vp, ci, vp, vp, ci, vp, vp]
    for module in sys.argv[3:]:
        box, number, start = place(module)
        root, tubes = record(box, *start)
        wit = disjoint(tubes)
        drop = {t for i, k, w in wit if w < 0 for t in (i, k)}
        if drop:                                             # tubes that could not be told apart are left out
            tubes = [t for i, t in enumerate(tubes) if i not in drop]
            wit = disjoint(tubes)
        path = os.path.join(sys.argv[2], *module.split('.')) + '.lean'
        os.makedirs(os.path.dirname(path), exist_ok=True)
        part = os.path.join(os.path.dirname(path), '.%s.part%d' % (os.path.basename(path), os.getpid()))
        with open(part, 'w') as f:
            f.write(text(module, box, root, tubes, wit, number, word(module)))
        os.replace(part, path)                               # a file is there whole or not at all
        print(module, len(tubes), 'tubes', flush=True)


if __name__ == '__main__':
    main()
