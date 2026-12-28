"""exact.py: the test of a certificate in whole numbers, step by step as the reader in Lean does it, and the radii that pass it.

A number is a polynomial of degree two in the three deviations of the parameters with whole coefficients at the scale 2^80 and one rest e.  The coefficients
do not depend on the radii of the unknowns, only the rests do.  So every value is computed once, the rests are kept as a list of steps, and the search for
the radii only repeats these steps."""
import numpy as np
from equations import SC

S = 80
PAIRS = [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]


def up(a, b):
    """a / b rounded up"""
    return -((-a) // b)


class Test:
    def __init__(self, D, F):
        """D: the certificate (pc, h, cR, cI, V, Y, Y1), F: the ten trees with the quadratic parts already put in (vars 3 .. 12 are the unknowns)"""
        h = self.h = D['h']
        self.hh = [h[s] * h[t] for s, t in PAIRS]
        self.K = 1 + sum(up(x, SC) + 1 for x in h) + sum(up(x, SC * SC) + 1 for x in self.hh)
        self.steps = []                       # how the rests follow from each other
        self.size = 0
        self.zero = self.new(('r', None))
        self.radius = [self.new(('r', a)) for a in range(20)]
        self.D = D
        self.memo, self.slopes = {}, {}
        rows = [self.value(f) for f in F]
        d = [[self.slope(f, j) for j in range(10)] for f in F]
        self.last = len(self.steps)
        self.prepare(rows, d)

    # ---- a number: [c, l0, l1, l2, q00, q01, q02, q11, q12, q22, place of the rest, size of the linear part, of the quadratic part]
    def new(self, step):
        self.steps.append(step)
        self.size += 1
        return self.size - 1

    def const(self, x):
        return [x, 0, 0, 0, 0, 0, 0, 0, 0, 0, self.zero, 0, 0]

    def sizes(self, a):
        if a[11] is None:
            h, q = self.h, self.hh
            a[11] = up(abs(a[1]) * h[0] + abs(a[2]) * h[1] + abs(a[3]) * h[2], SC)
            a[12] = up(abs(a[4]) * q[0] + abs(a[5]) * q[1] + abs(a[6]) * q[2] + abs(a[7]) * q[3] + abs(a[8]) * q[4] + abs(a[9]) * q[5], SC * SC)
        return a[11], a[12]

    def plus(self, a, b, s=1):
        v = [x + s * y for x, y in zip(a[:10], b[:10])]
        i, j = a[10], b[10]
        e = i if j == self.zero else j if i == self.zero else self.new(('+', i, j))
        return v + [e, None, None]

    def times(self, a, b):
        c, u, v, w, uu, uv, uw, vv, vw, ww = a[:10]
        C, U, V, W, UU, UV, UW, VV, VW, WW = b[:10]
        la, qa = self.sizes(a)
        lb, qb = self.sizes(b)
        e = self.new(('*', a[10], b[10], abs(c), abs(C), la + qa, lb + qb, la * lb))
        return [c * C >> S, c * U + C * u >> S, c * V + C * v >> S, c * W + C * w >> S,
                c * UU + C * uu + u * U >> S, c * UV + C * uv + u * V + v * U >> S, c * UW + C * uw + u * W + w * U >> S,
                c * VV + C * vv + v * V >> S, c * VW + C * vw + v * W + w * V >> S, c * WW + C * ww + w * W >> S, e, None, None]

    # ---- complex numbers and trees
    def cplus(self, a, b, s=1):
        return self.plus(a[0], b[0], s), self.plus(a[1], b[1], s)

    def ctimes(self, a, b):
        return self.plus(self.times(a[0], b[0]), self.times(a[1], b[1]), -1), self.plus(self.times(a[0], b[1]), self.times(a[1], b[0]))

    def leaf(self, i):
        D = self.D
        if i < 3:
            return [D['pc'][i]] + [SC if t == i else 0 for t in range(3)] + [0] * 6 + [self.zero, None, None], self.const(0)
        j = i - 3
        return ([D['cR'][j]] + D['V'][j] + [0] * 6 + [self.radius[j], None, None],
                [D['cI'][j]] + D['V'][10 + j] + [0] * 6 + [self.radius[10 + j], None, None])

    def value(self, e):
        k = id(e)
        if k not in self.memo:
            t = e[0]
            if t == 'cst':
                r = self.const(e[1]), self.const(e[2])
            elif t == 'var':
                r = self.leaf(e[1])
            elif t == 'neg':
                a = self.value(e[1])
                r = tuple([-x for x in y[:10]] + y[10:] for y in a)
            else:
                a, b = self.value(e[1]), self.value(e[2])
                r = self.ctimes(a, b) if t == 'mul' else self.cplus(a, b, 1 if t == 'add' else -1)
            self.memo[k] = (r, e)
        return self.memo[k][0]

    def slope(self, e, j):
        """the difference quotient in unknown j over two points of the tube; None where the unknown does not occur"""
        k = (id(e), j)
        if k not in self.slopes:
            t = e[0]
            if t == 'cst':
                r = None
            elif t == 'var':
                r = (self.const(SC), self.const(0)) if e[1] == 3 + j else None
            elif t == 'neg':
                a = self.slope(e[1], j)
                r = a and tuple([-x for x in y[:10]] + y[10:] for y in a)
            else:
                a, b = self.slope(e[1], j), self.slope(e[2], j)
                if t == 'mul':
                    p = a and self.ctimes(a, self.value(e[2]))
                    q = b and self.ctimes(self.value(e[1]), b)
                    r = self.cplus(p, q) if p and q else p or q
                elif a is None and b is None:
                    r = None
                else:
                    z = self.const(0), self.const(0)
                    r = self.cplus(a or z, b or z, 1 if t == 'add' else -1)
            self.slopes[k] = r
        return self.slopes[k]

    # ---- the test: with M = I - Y (slopes) and v = Y (values) every row a needs |v_a| + sum |M_ab| r_b < r_a
    def prepare(self, rows, d):
        D, h, q = self.D, self.h, self.hh
        ob = lambda x: np.array(x, dtype=object)
        z = [0] * 10 + [self.zero, 0, 0]
        J = [[None] * 20 for _ in range(20)]
        for a in range(10):
            for b in range(10):
                re, im = d[a][b] or (z, z)
                for x in (re, im):
                    self.sizes(x)
                J[a][b], J[10 + a][b], J[10 + a][10 + b] = re, im, re
                J[a][10 + b] = [-x for x in im[:10]] + im[10:]
        G = ob(J)                             # 20 x 20 x 13
        Fr = [x[0] for x in rows] + [x[1] for x in rows]
        for x in Fr:
            self.sizes(x)
        Fr = ob(Fr)[:, None, :]               # 20 x 1 x 13
        Y, Y1 = ob(D['Y'])[:, :, None], [ob(m)[:, :, None] for m in D['Y1']]
        ly = -((-(abs(Y1[0]) * h[0] + abs(Y1[1]) * h[1] + abs(Y1[2]) * h[2])) // SC)

        def product(B):                       # Y(q) times the matrix B of numbers: size of every entry but its rest
            B = B[None, :, :, :]
            c = (Y * B[..., 0] >> S).sum(axis=1)
            l = [(Y * B[..., 1 + t] + Y1[t] * B[..., 0] >> S).sum(axis=1) for t in range(3)]
            u = []
            for k, (s, t) in enumerate(PAIRS):
                w = Y * B[..., 4 + k] + Y1[s] * B[..., 1 + t]
                if s != t:
                    w = w + Y1[t] * B[..., 1 + s]
                u.append((w >> S).sum(axis=1))
            return c, l, u

        def length(c, l, u):
            return (abs(c) - ((-sum(abs(x) * y for x, y in zip(l, h))) // SC) - ((-sum(abs(x) * y for x, y in zip(u, q))) // (SC * SC)))
        c, l, u = product(Fr)
        self.v = length(c, l, u)[:, 0]
        c, l, u = product(G)
        self.M = length(ob([[SC if a == b else 0 for b in range(20)] for a in range(20)]) - c, l, u)
        self.aY, self.ly = abs(Y), ly
        self.quad, self.quadF = G[..., 12], Fr[..., 12]
        self.at, self.atF = G[..., 10].astype(int), Fr[..., 10].astype(int)
        self.size_v = self.v + self.rests(np.array(self.run([0] * 20), dtype=object)[self.atF], self.quadF)[:, 0]

    def run(self, r):
        e, K = [], self.K
        for s in self.steps:
            if s[0] == '*':
                _, i, j, A, B, La, Lb, ll = s
                x, y = e[i], e[j]
                e.append((A * y + B * x + (La + x) * (Lb + y) - ll + SC - 1 >> S) + K)
            elif s[0] == '+':
                e.append(e[s[1]] + e[s[2]])
            else:
                e.append(0 if s[1] is None else r[s[1]])
        return e

    def rests(self, e, quad):
        return ((self.aY * e[None] + self.ly * (quad + e)[None] + SC - 1 >> S) + self.K).sum(axis=1)

    def need(self, r):
        """what every row needs, at the scale 2^160"""
        e = np.array(self.run(r), dtype=object)[self.at]
        M = self.M + self.rests(e, self.quad)
        return [int(x) for x in self.size_v * SC + M.dot(np.array(r, dtype=object))]


def radii(D, F):
    """the smallest radii of the search that pass the test: from 1 upwards, every row gets five quarters of what it needs"""
    T, r = Test(D, F), [1] * 20
    for _ in range(40):
        t = T.need(r)
        if all(x < y * SC for x, y in zip(t, r)):
            return r
        r = [max(y, 1250 * x // (1000 * SC) + 1) for x, y in zip(t, r)]
    return None
