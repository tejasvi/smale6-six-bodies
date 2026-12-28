"""Whole-number arithmetic of polynomials in three variables, truncated at total degree D.

A polynomial with real coefficients is one integer v = sum of a_t 2^(W place(t)) over the monomials t, the a_t whole numbers
with sign at the scale 2^-64; beside it stand an error e (same scale) and a bound b of the sum of the |a_t|. A complex
polynomial is a pair of them. Every operation is the one of the library modules with the same slots, integer for integer,
so the results are the numbers that stand in the Lean texts. Nothing here uses floating point.
"""
import sys

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

try:
    from flint import fmpz          # python-flint, where it is installed: the same whole numbers, five times faster
except ImportError:
    fmpz = None

S = 64
WEIGHTS = {1: (3, 5), 2: (9, 13), 3: (19, 25), 4: (22, 36), 5: (41, 57), 6: (51, 71), 7: (78, 100), 8: (92, 118)}


class Part:
    __slots__ = ("v", "e", "b", "n")

    def __init__(self, v, e, b, n=None):
        self.v, self.e, self.b, self.n = v, e, b, n


ZERO = Part(0, 0, 0)


class Kit:
    def __init__(self, D, W):
        self.D, self.W = D, W
        w2, w3 = WEIGHTS[D]
        self.monos = [(d - i, i - j, j) for d in range(D + 1) for i in range(d + 1) for j in range(i + 1)]
        self.place = {t: W * (t[0] + w2 * t[1] + w3 * t[2]) for t in self.monos}
        n = D * w3 + 1
        self.digit = (1 << W) - 1
        self.half = 1 << (W - 1)
        self.low = ((1 << (W * n)) - 1) // self.digit
        self.off = self.low << (W - 1)
        self.off2 = (((1 << (W * (2 * n - 1))) - 1) // self.digit) << (W - 1)
        by = [sum(1 << self.place[t] for t in self.monos if sum(t) == d) for d in range(D + 1)]
        ones = sum(by)
        self.at = [[self.place[t] // 8 for t in self.monos if sum(t) == d] for d in range(D + 1)]
        self.bytes = n * W // 8 + 1
        self.keep_mask = ones * ((1 << (W - S)) - 1)
        self.keep_off = ones << (W - 1 - S)
        self.count2 = 2 * len(self.monos)

    # sizes: the sum of the |coefficients| of every total degree

    def norms(self, x):
        if x.n is None:
            raw, s, h = max(x.v + self.off, 0).to_bytes(self.bytes, "little"), self.W // 8, self.half
            read = int.from_bytes
            x.n = [sum([abs(read(raw[p:p + s], "little") - h) for p in q]) for q in self.at]
        return x.n

    def size(self, x):
        return sum(self.norms(x)) + x.e

    def fail(self, e):
        return Part(0, e, 0)

    # the operations on real polynomials

    def constant(self, v):
        return Part(v, 0, abs(v)) if abs(v) < self.half else self.fail(abs(v))

    def add(self, x, y):
        if x is ZERO and y.b < self.half:
            return y
        if x.b + y.b < self.half:
            return Part(x.v + y.v, x.e + y.e, x.b + y.b)
        return self.fail(self.size(x) + self.size(y))

    @staticmethod
    def neg(x):
        return Part(-x.v, x.e, x.b, x.n)

    def scale(self, k, x):
        a = abs(k)
        if x.b * a < self.half:
            return Part(x.v * k, x.e * a, x.b * a)
        return self.fail(self.size(x) * a)

    def keep(self, v):
        """the product brought back to the scale 2^-64, the monomials of degree <= D"""
        return ((max(v + self.off2, 0) >> S) & self.keep_mask) - self.keep_off

    def made(self, v, e):
        x = Part(v, e, 0)
        x.b = sum(self.norms(x))
        return x

    def high(self, x, y):
        """bound of the part of the product above degree D"""
        a, b, s, t = self.norms(x), self.norms(y), 0, 0
        for i in range(self.D):
            t += b[self.D - i]
            s += a[i + 1] * t
        return s

    # complex polynomials: pairs (real part, imaginary part)

    def cadd(self, x, y):
        return self.add(x[0], y[0]), self.add(x[1], y[1])

    def cneg(self, x):
        return self.neg(x[0]), self.neg(x[1])

    def cmul(self, x, y):
        a, b = x
        c, d = y
        if 2 * ((a.b + b.b) * (c.b + d.b)) < self.half:
            p, q, r, s = a.v, b.v, c.v, d.v
            if fmpz:
                p, q, r, s = fmpz(p), fmpz(q), fmpz(r), fmpz(s)
            k, u, w = self.keep(int(r * (p + q))), self.keep(int(q * (r + s))), self.keep(int(p * (s - r)))
            na, nb, nc, nd = (sum(self.norms(z)) for z in (a, b, c, d))
            up = (1 << S) - 1
            x = ((na * c.e + nc * a.e + nb * d.e + nd * b.e + a.e * c.e + b.e * d.e + self.high(a, c) + self.high(b, d) + up) >> S) + self.count2
            y = ((na * d.e + nd * a.e + nb * c.e + nc * b.e + a.e * d.e + b.e * c.e + self.high(a, d) + self.high(b, c) + up) >> S) + self.count2
            return self.made(k - u, x), self.made(k + w, y)
        e = ((self.size(a) + self.size(b)) * (self.size(c) + self.size(d)) + (1 << S) - 1) >> S
        return self.fail(e), self.fail(e)

    def ckmul(self, x, kr, ki):
        if ki == 0:
            return self.scale(kr, x[0]), self.scale(kr, x[1])
        if kr == 0:
            return self.neg(self.scale(ki, x[1])), self.scale(ki, x[0])
        return self.add(self.scale(kr, x[0]), self.neg(self.scale(ki, x[1]))), self.add(self.scale(kr, x[1]), self.scale(ki, x[0]))

    def csize(self, z):
        return self.size(z[0]) + self.size(z[1])

    # numbers in and out

    def from_digits(self, a, order):
        return self.made(sum(x << self.place[t] for x, t in zip(a, order) if x), 0)

    def digits(self, x, order):
        z = max(x.v + self.off, 0)
        return [((z >> self.place[t]) & self.digit) - self.half if t in self.place else 0 for t in order]


class Model:
    """c_0 + c_1 z (one or two complex polynomials) with an outer error r; for two of them z^2 is a third polynomial"""
    __slots__ = ("c", "r")

    def __init__(self, c, r):
        self.c, self.r = c, r


class Algebra:
    def __init__(self, kit, square=None):
        self.k, self.square = kit, square

    def add(self, a, b):
        k, n = self.k, min(len(a.c), len(b.c))
        return Model([k.cadd(a.c[i], b.c[i]) for i in range(n)] + a.c[n:] + b.c[n:], a.r + b.r)

    def neg(self, a):
        return Model([self.k.cneg(x) for x in a.c], a.r)

    def size(self, a):
        return sum(self.k.csize(x) for x in a.c)

    def kmul(self, a, kr, ki):
        return Model([self.k.ckmul(x, kr, ki) for x in a.c], a.r * (abs(kr) + abs(ki)))

    def plain(self, a, b, top):
        k, sa, sb = self.k, self.size(a), self.size(b)
        out = []
        for m in range(min(len(a.c) + len(b.c) - 1, top + 1) if a.c and b.c else 0):
            x = (ZERO, ZERO)
            for j in range(m + 1):
                if j < len(a.c) and m - j < len(b.c):
                    x = k.cadd(x, k.cmul(a.c[j], b.c[m - j]))
            out.append(x)
        return Model(out, (a.r * sb + b.r * sa + a.r * b.r + (1 << S) - 1) >> S)

    def mul(self, a, b):
        if self.square is None:
            return self.plain(a, b, 0)
        c = self.plain(a, b, 2)
        if len(c.c) < 3:
            return c
        return self.add(Model(c.c[:2], c.r), self.plain(Model([c.c[2]], 0), self.square, 0))
