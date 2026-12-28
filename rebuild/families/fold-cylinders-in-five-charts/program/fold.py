"""fold.py: all numbers of one fold certificate, out of its box and one zero.

A fold is a place where two zeros of the equations meet. There one of the seven unknowns, number dc, is taken as a third, complex parameter q, one
of the seven equations, number dr, is left out, and the six others are solved for the six other unknowns: that works through the fold.
A certificate belongs to a box in x, s, Re q, Im q. It holds, all scaled by 2^80: centre and half widths of the box; for each of the six unknowns a
polynomial of order 2 in the four variables u, v, a, b of the box; the inverse of the derivative at the centre; two radii, six sizes.

Polynomials are lists of 15 complex coefficients, for 1, u, v, a, b, u^2, u v, u a, u b, v^2, v a, v b, a^2, a b, b^2."""
import steps
from charts import AT_POINT, VALUES

SC = 1 << 80


class Poly:
    __slots__ = ("c",)

    def __init__(self, c):
        self.c = c

    def __add__(self, o):
        if isinstance(o, Poly):
            return Poly([x + y for x, y in zip(self.c, o.c)])
        return Poly([self.c[0] + o] + self.c[1:])
    __radd__ = __add__

    def __neg__(self):
        return Poly([-x for x in self.c])

    def __sub__(self, o):
        if isinstance(o, Poly):
            return Poly([x - y for x, y in zip(self.c, o.c)])
        return Poly([self.c[0] - o] + self.c[1:])

    def __rsub__(self, o):
        return Poly([o - self.c[0]] + [-x for x in self.c[1:]])

    def __mul__(self, o):
        if not isinstance(o, Poly):
            return Poly([x * o for x in self.c])
        a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14 = self.c
        b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14 = o.c
        return Poly([
            a0 * b0,
            a0 * b1 + a1 * b0,
            a0 * b2 + a2 * b0,
            a0 * b3 + a3 * b0,
            a0 * b4 + a4 * b0,
            a0 * b5 + a1 * b1 + a5 * b0,
            a0 * b6 + a1 * b2 + a2 * b1 + a6 * b0,
            a0 * b7 + a1 * b3 + a3 * b1 + a7 * b0,
            a0 * b8 + a1 * b4 + a4 * b1 + a8 * b0,
            a0 * b9 + a2 * b2 + a9 * b0,
            a0 * b10 + a2 * b3 + a3 * b2 + a10 * b0,
            a0 * b11 + a2 * b4 + a4 * b2 + a11 * b0,
            a0 * b12 + a3 * b3 + a12 * b0,
            a0 * b13 + a3 * b4 + a4 * b3 + a13 * b0,
            a0 * b14 + a4 * b4 + a14 * b0])

    def __rmul__(self, o):
        return Poly([x * o for x in self.c])

    def __truediv__(self, o):
        return self * (1.0 / o)


def rounded(x):
    """a double times 2^80 as a whole number"""
    return int(round(x * SC))


def at_point(chart, z, x, s):
    F, J = AT_POINT[chart](z, (x, s), 1j)
    return F, J


def inverse_at(chart, z, dr, dc, x, s, sky):
    J = AT_POINT[chart](z, (x, s), 1j)[1]
    keep = [c for c in range(7) if c != dc]
    return steps.inverse([[complex(J[7 * r + c]) for c in keep] for r in range(7) if r != dr], sky)


MIRROR = [0, 1, 3, 2, 5, 4, 6]                 # the reflection takes unknown i to the conjugate of unknown MIRROR[i]


def predictor(chart, z, dr, dc, box, sky, even=False):
    """six polynomials and the inverse out of the zero z at the centre; box = centre and half width in x, s, Re q, Im q (whole numbers);
    even: the box is its own mirror image, and so the polynomials are made even"""
    x, hx, s, hs, p, hp, q, hq = (v / SC for v in box)
    kr, kc = [r for r in range(7) if r != dr], [c for c in range(7) if c != dc]
    Y = inverse_at(chart, z, dr, dc, x, s, sky)
    O = [0j] * 15
    X, S = Poly([complex(x), complex(hx)] + O[2:]), Poly([complex(s), 0j, complex(hs)] + O[3:])
    Z = [Poly([c] + O[1:]) for c in z]
    Z[dc] = Poly([complex(p, q), 0j, 0j, complex(hp), complex(0.0, hq)] + O[5:])
    for _ in range(2):
        F = VALUES[chart](Z, (X, S), 1j)
        for y, k in zip(Y, kc):
            corr = O
            for a, r in zip(y, kr):
                corr = [t + steps.fused(a, c) for t, c in zip(corr, F[r].c)]
            Z[k] = Poly([a - b for a, b in zip(Z[k].c, corr)])
    if even:
        M = [[-c.conjugate() if i in (4, 8, 11, 13) else c.conjugate() for i, c in enumerate(Z[k].c)] for k in MIRROR]
        Z = [Poly([0.5 * (a + b) for a, b in zip(u.c, v)]) for u, v in zip(Z, M)]
    return [Z[k].c for k in kc], Y


def whole(polys, Y):
    """the 180 numbers of the polynomials and the 72 of the inverse"""
    return [rounded(v) for p in polys for c in p for v in (c.real, c.imag)] + [rounded(v) for r in Y for c in r for v in (c.real, c.imag)]


def newton(chart, start, dr, dc, x, s, q, sky):
    """the zero for the values x, s, q at the centre of a box, by Newton steps from start; it stops as soon as the equations or the step are below 1e-13"""
    kr, kc = [r for r in range(7) if r != dr], [c for c in range(7) if c != dc]
    z = list(start)
    z[dc] = q
    for _ in range(15):
        F, J = AT_POINT[chart](z, (x, s), 1j)
        if max(steps.size(complex(F[r])) for r in kr) < 1e-13:
            break
        d = steps.solution([[complex(J[7 * r + c]) for c in kc] for r in kr], [-F[r] for r in kr], sky)
        for c, t in zip(kc, d):
            z[c] += t
        if max(map(steps.size, d)) < 1e-13:
            break
    return z
