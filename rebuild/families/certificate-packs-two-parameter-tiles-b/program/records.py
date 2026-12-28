"""records.py: one record of a certificate pack: a small tile of the two parameters (rho2, rho3) inside a parent tile, a polynomial centre for the six complex unknowns and the matrices of the Krawczyk test.
Stored: tile, radii. Computed here: the root at the tile's centre (Newton), its Taylor polynomial of degree 2 (72 whole numbers, unit 2^-80) and the 432 matrix entries (double precision, unit 2^-80; in most packs rounded to a multiple of 2^-40).
Root and polynomial are computed in whole numbers with S = 200 binary places, far more than the 80 that are kept."""
import math

import equations as E
from fields import to40
from small_inverse import inverse, product

S = 200
ONE, UP, HALF = 1 << S, S - 80, 1 << (S - 81)
SIGNS = ('a', 'c')


class C:
    """complex numbers (r + i sqrt(-1)) / 2^S"""
    __slots__ = ('r', 'i')

    def __init__(self, r, i=0):
        self.r, self.i = r, i

    def __add__(self, o):
        return C(self.r + (o << S), self.i) if type(o) is int else C(self.r + o.r, self.i + o.i)
    __radd__ = __add__

    def __neg__(self):
        return C(-self.r, -self.i)

    def __sub__(self, o):
        return C(self.r - (o << S), self.i) if type(o) is int else C(self.r - o.r, self.i - o.i)

    def __rsub__(self, o):
        return C((o << S) - self.r, -self.i)

    def __mul__(self, o):
        if type(o) is int:
            return C(self.r * o, self.i * o)
        a, b, c, d = self.r, self.i, o.r, o.i
        return C((a * c - b * d) >> S, (a * d + b * c) >> S)
    __rmul__ = __mul__

    def __pow__(self, n):
        r = self
        for _ in range(n - 1):
            r = r * self
        return r

    def inverse(self):
        d = self.r * self.r + self.i * self.i
        return C((self.r << 2 * S) // d, -(self.i << 2 * S) // d)

    def __complex__(self):
        return complex(self.r / ONE, self.i / ONE)


class Series:
    """polynomials of degree 2 in two variables: twelve whole numbers, real and imaginary parts of the coefficients of 1, x, y, xx, xy, yy"""
    __slots__ = ('c',)

    def __init__(self, c):
        self.c = c

    def __add__(self, o):
        if type(o) is int:
            return Series((self.c[0] + (o << S),) + self.c[1:])
        return Series(tuple([a + b for a, b in zip(self.c, o.c)]))
    __radd__ = __add__

    def __neg__(self):
        return Series(tuple([-a for a in self.c]))

    def __sub__(self, o):
        return self + (-o)

    def __rsub__(self, o):
        return (-self) + o

    def __mul__(self, o):
        if type(o) is int:
            return Series(tuple([a * o for a in self.c]))
        a0, a1, b0, b1, c0, c1, d0, d1, e0, e1, f0, f1 = self.c
        A0, A1, B0, B1, C0, C1, D0, D1, E0, E1, F0, F1 = o.c
        return Series(((a0 * A0 - a1 * A1) >> S, (a0 * A1 + a1 * A0) >> S,
                       (a0 * B0 - a1 * B1 + b0 * A0 - b1 * A1) >> S, (a0 * B1 + a1 * B0 + b0 * A1 + b1 * A0) >> S,
                       (a0 * C0 - a1 * C1 + c0 * A0 - c1 * A1) >> S, (a0 * C1 + a1 * C0 + c0 * A1 + c1 * A0) >> S,
                       (a0 * D0 - a1 * D1 + b0 * B0 - b1 * B1 + d0 * A0 - d1 * A1) >> S, (a0 * D1 + a1 * D0 + b0 * B1 + b1 * B0 + d0 * A1 + d1 * A0) >> S,
                       (a0 * E0 - a1 * E1 + b0 * C0 - b1 * C1 + c0 * B0 - c1 * B1 + e0 * A0 - e1 * A1) >> S, (a0 * E1 + a1 * E0 + b0 * C1 + b1 * C0 + c0 * B1 + c1 * B0 + e0 * A1 + e1 * A0) >> S,
                       (a0 * F0 - a1 * F1 + c0 * C0 - c1 * C1 + f0 * A0 - f1 * A1) >> S, (a0 * F1 + a1 * F0 + c0 * C1 + c1 * C0 + f0 * A1 + f1 * A0) >> S))
    __rmul__ = __mul__
    __pow__ = C.__pow__


MONO = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2), (3, 0), (2, 1), (1, 2), (0, 3)]
PAIRS = [[(i, j) for i, a in enumerate(MONO) for j, b in enumerate(MONO) if (a[0] + b[0], a[1] + b[1]) == m] for m in MONO]


class Cubic(Series):
    """the same of degree 3: twenty whole numbers, further coefficients of xxx, xxy, xyy, yyy"""
    __slots__ = ()

    def __add__(self, o):
        return Cubic((self.c[0] + (o << S),) + self.c[1:]) if type(o) is int else Cubic(tuple([a + b for a, b in zip(self.c, o.c)]))
    __radd__ = __add__

    def __neg__(self):
        return Cubic(tuple([-a for a in self.c]))

    def __mul__(self, o):
        if type(o) is int:
            return Cubic(tuple([a * o for a in self.c]))
        a, b, r = self.c, o.c, []
        for L in PAIRS:
            r += [sum(a[2 * i] * b[2 * j] - a[2 * i + 1] * b[2 * j + 1] for i, j in L) >> S, sum(a[2 * i] * b[2 * j + 1] + a[2 * i + 1] * b[2 * j] for i, j in L) >> S]
        return Cubic(tuple(r))
    __rmul__ = __mul__
    __pow__ = C.__pow__


def solver(J):
    """Gaussian elimination with row exchanges for a 6 x 6 matrix of C (0 = zero entry); returns the function b -> solution"""
    A, steps = [list(row) for row in J], []
    for k in range(6):
        p = max((i for i in range(k, 6) if type(A[i][k]) is not int), key=lambda i: abs(A[i][k].r) + abs(A[i][k].i))
        A[k], A[p] = A[p], A[k]
        q = A[k][k].inverse()
        L = []
        for i in range(k + 1, 6):
            if type(A[i][k]) is int:
                L.append(None)
                continue
            f = A[i][k] * q
            L.append(f)
            for j in range(k + 1, 6):
                if type(A[k][j]) is not int:
                    A[i][j] = A[i][j] - f * A[k][j] if type(A[i][j]) is not int else -(f * A[k][j])
        steps.append((p, q, L))

    def solve(b):
        b = list(b)
        for k, (p, q, L) in enumerate(steps):
            b[k], b[p] = b[p], b[k]
            for i, f in enumerate(L):
                if f is not None:
                    b[k + 1 + i] = b[k + 1 + i] - f * b[k]
        for k in range(5, -1, -1):
            s = b[k]
            for j in range(k + 1, 6):
                if type(A[k][j]) is not int:
                    s = s - A[k][j] * b[j]
            b[k] = s * steps[k][1]
        return b
    return solve


def fixed(z):
    """a double-precision complex number, exactly"""
    return C(int(math.ldexp(z.real, S)), int(math.ldexp(z.imag, S)))


class Rho(C):
    """a parameter for the matrices: a double-precision number. Sums, products and powers of parameters and whole numbers alone are taken in double precision (their last digits stand in the certificates), everything with an unknown in it as C"""
    __slots__ = ('f',)

    def __init__(self, f):
        self.f, self.r, self.i = f, fixed(complex(f)).r, 0

    def __pow__(self, n):
        return Rho(self.f ** n)

    def __neg__(self):
        return Rho(-self.f)

    def __mul__(self, o):
        return Rho(self.f * o) if type(o) is int else Rho(self.f * o.f) if type(o) is Rho else C.__mul__(self, o)
    __rmul__ = __mul__

    def __add__(self, o):
        return Rho(self.f + o) if type(o) is int else Rho(self.f + o.f) if type(o) is Rho else C.__add__(self, o)
    __radd__ = __add__

    def __sub__(self, o):
        return Rho(self.f - o) if type(o) is int else Rho(self.f - o.f) if type(o) is Rho else C.__sub__(self, o)

    def __rsub__(self, o):
        return Rho(o - self.f)


def newton(ch, x, p):
    """root near x at the parameters p: a few steps with whole numbers, the derivative renewed until the steps are small"""
    small = 1 << (S - 60)
    f = None
    for n in range(60):
        if f is None or big > small:
            f = solver(E.JAC[ch](p[0], p[1], *x))
        d = f(E.ROWS[ch](p[0], p[1], *x))
        x = [a - b for a, b in zip(x, d)]
        big = max(abs(b.r) + abs(b.i) for b in d)
        if big < 1 << (S - 150):
            return x
    raise ValueError('Newton does not end')


def taylor(ch, x, p, degree=2):
    """Taylor polynomial of degree 2 (or 3) of the root in the offsets of the two parameters, order by order: a list of six tuples of twelve (twenty) whole numbers"""
    f = solver(E.JAC[ch](p[0], p[1], *x))
    K, n = (Series, 12) if degree == 2 else (Cubic, 20)
    q = K((p[0].r, 0, ONE, 0) + (0,) * (n - 4)), K((p[1].r, 0, 0, 0, ONE, 0) + (0,) * (n - 6))
    X = [(v.r, v.i) + (0,) * (n - 2) for v in x]
    for a, b in ((2, 6), (6, 12), (12, 20))[:degree]:
        R = [r.c for r in E.ROWS[ch](q[0], q[1], *[K(c) for c in X])]
        for m in range(a, b, 2):
            s = f([C(c[m], c[m + 1]) for c in R])
            X = [c[:m] + (c[m] - v.r, c[m + 1] - v.i) + c[m + 2:] for c, v in zip(X, s)]
    return X


def point(pc):
    return C(pc[0] << UP), C(pc[1] << UP)


def parent_root(f):
    """f = the 53 numbers of a parent: chart, centre (2), half widths (2), root (6 real, 6 imaginary parts), slopes (24), radii (12)"""
    p = point(f[1:3])
    return taylor(f[0], newton(f[0], [C(f[5 + j] << UP, f[11 + j] << UP) for j in range(6)], p), p)


def centre(ch, pc0, X0, pc, degree=2):
    """root at the tile's centre pc, started from the parent's polynomial X0 (centre pc0); its 72 coefficients (120 for degree 3) and the request for the matrices"""
    u, v = (pc[0] - pc0[0]) << UP, (pc[1] - pc0[1]) << UP
    uu, uv, vv = u * u >> S, u * v >> S, v * v >> S
    x = [C(*[c[k] + ((c[2 + k] * u + c[4 + k] * v + c[6 + k] * uu + c[8 + k] * uv + c[10 + k] * vv) >> S) for k in (0, 1)]) for c in X0]
    p = point(pc)
    x = newton(ch, x, p)
    X = taylor(ch, x, p, degree)
    P = [(X[a % 6][2 * k + a // 6] + HALF) >> UP for a in range(12) for k in range(6 if degree == 2 else 10)]
    r2, r3 = pc[0] / (1 << 80), pc[1] / (1 << 80)
    q = Rho(r2), Rho(r3)
    w = [float(ch), r2, r3]
    for z in x + [a for row in E.JAC[ch](*q, *x) for a in row] + [a for row in E.JAC_PAR[ch](*q, *x) for a in row]:
        z = complex(z)
        w += [z.real, z.imag]
    return P, w


class D:
    """complex numbers in double precision, every step written out"""
    __slots__ = ('r', 'i')

    def __init__(self, r, i=0.0):
        self.r, self.i = r, i

    def __add__(self, o):
        return D(self.r + o.r, self.i + o.i) if type(o) is D else D(self.r + o, self.i)
    __radd__ = __add__

    def __neg__(self):
        return D(-self.r, -self.i)

    def __sub__(self, o):
        return D(self.r - o.r, self.i - o.i) if type(o) is D else D(self.r - o, self.i)

    def __rsub__(self, o):
        return D(o - self.r, -self.i)

    def __mul__(self, o):
        return D(self.r * o.r - self.i * o.i, self.r * o.i + self.i * o.r) if type(o) is D else D(self.r * o, self.i * o)
    __rmul__ = __mul__

    def __pow__(self, n):
        if n == 4:
            r = self * self
            return r * r
        r = self
        for _ in range(n - 1):
            r = self * r
        return r


def matrices(sign, w, rounded):
    """432 whole numbers, unit 2^-80: Y (12 x 12, real form of a complex 6 x 6 matrix) and its two slopes, from the numbers w of centre(); sign a or c: see small_inverse.py"""
    sky = sign == 'a'
    ch, rho2, rho3 = int(w[0]), w[1], w[2]
    c = [(w[i], w[i + 1]) for i in range(3, 111, 2)]
    xf = c[:6]
    Y0 = inverse([c[6 + 6 * i:12 + 6 * i] for i in range(6)], sky)
    neg = [[(-a, -b) for a, b in row] for row in Y0]
    dx = product(neg, [c[42 + 2 * i:44 + 2 * i] for i in range(6)], sky)
    out = [Y0]
    for t in range(2):
        hh = 1e-6 * (rho2 if t == 0 else rho3)
        J = []
        for s in (1, -1):
            x = [D(a + s * (p * hh), b + s * (q * hh)) for (a, b), (p, q) in zip(xf, [row[t] for row in dx])]
            J.append(E.JAC[ch](rho2 + s * hh if t == 0 else rho2, rho3 + s * hh if t == 1 else rho3, *x))
        k = 1.0 / (2 * hh)
        diff = [[((a.r - b.r) * k, (a.i - b.i) * k) if type(a) is D else (0.0, 0.0) for a, b in zip(u, v)] for u, v in zip(*J)]
        out.append(product(product(neg, diff, sky), Y0, sky))
    a = [int(round(z * float(1 << 80))) for M in out for row in M for p in row for z in p]
    n = [-t for t in a]
    if rounded:
        a, n = [to40(t) for t in a], [to40(t) for t in n]
    out = []
    for k in range(0, 216, 72):
        for i in range(k, k + 72, 12):
            out += a[i:i + 12:2] + n[i + 1:i + 12:2]
        for i in range(k, k + 72, 12):
            out += a[i + 1:i + 12:2] + a[i:i + 12:2]
    return out
