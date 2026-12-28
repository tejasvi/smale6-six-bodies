"""certificates.py: a point certificate (masses, root of ten equations at an exact mass, inverse of the Jacobian) from the mass and a rough root, and the powers of the masses in the charts.
Whole numbers and + - * / on Python's floats, each step in a fixed order: the same numbers on every machine."""
import math
from fractions import Fraction as Fr
SC = 1 << 120
PAIRS = [(0, 1, 4), (0, 2, 5), (0, 3, 6), (1, 2, 7), (1, 3, 8), (2, 3, 9)]


class Steps:
    """a complex number of two floats, every operation made of single steps in a fixed order (Python's own complex numbers are multiplied with fused steps on some machines)"""
    __slots__ = ('real', 'imag')

    def __init__(self, real, imag=0.0):
        self.real, self.imag = real, imag

    def __add__(self, o):
        return Steps(self.real + o.real, self.imag + o.imag)

    def __sub__(self, o):
        return Steps(self.real - o.real, self.imag - o.imag)

    def __rsub__(self, o):
        return Steps(o.real - self.real, o.imag - self.imag)

    def __mul__(self, o):
        if not isinstance(o, Steps):
            return Steps(self.real * o, self.imag * o)
        a, b, c, d = self.real, self.imag, o.real, o.imag; x = a * c; y = b * d; z = a * d; w = b * c
        return Steps(x - y, z + w)

    __radd__, __rmul__ = __add__, __mul__

    def __truediv__(self, o):
        a, b, c, d = float(self.real), float(self.imag), float(o.real), float(o.imag)
        if abs(c) >= abs(d):
            q = d / c; e = d * q; n = c + e; x = b * q; y = a * q; return Steps((a + x) / n, (b - y) / n)
        q = c / d; e = c * q; n = e + d; x = a * q; y = b * q; return Steps((x + b) / n, (y - a) / n)

    def __rtruediv__(self, o):
        return Steps(float(o)) / self

    def __pow__(self, n):
        assert n == 3; return self * (self * self)

    def __abs__(self):
        return math.hypot(self.real, self.imag)


def fixed(BITS):
    """complex numbers with whole numbers at 2^-BITS"""
    class Z:
        __slots__ = ('a', 'b')

        def __init__(self, a, b=0):
            self.a, self.b = a, b

        def __add__(self, o):
            return Z(self.a + o.a, self.b + o.b)

        def __sub__(self, o):
            return Z(self.a - o.a, self.b - o.b)

        def __mul__(self, o):
            return Z((self.a * o.a - self.b * o.b) >> BITS, (self.a * o.b + self.b * o.a) >> BITS)

        def __truediv__(self, o):
            n = o.a * o.a + o.b * o.b
            return Z(((self.a * o.a + self.b * o.b) << BITS) // n, ((self.b * o.a - self.a * o.b) << BITS) // n)

        def __abs__(self):
            return self.a * self.a + self.b * self.b
    return Z


def rows(m, u, one):
    T0 = m[0] * u[1] * u[4] + m[1] * u[2] * u[5] + m[2] * u[3] * u[6]

    def P(a, b, p):
        return u[p] * (u[p] * u[p]) * ((one + u[a] * u[b]) * (one + u[a] * u[b])) - one
    return [u[0] + m[0] * u[1] + m[1] * u[2] + m[2] * u[3]] + [P(*p) for p in PAIRS] + [(u[0] * u[4] + m[1] * u[2] * u[7] + m[2] * u[3] * u[8]) - T0, (u[0] * u[5] + m[0] * u[1] * u[7] + m[2] * u[3] * u[9]) - T0, (u[0] * u[6] + m[0] * u[1] * u[8] + m[1] * u[2] * u[9]) - T0]


def jac(m, u):
    """the Jacobian in floats (the order of the steps decides the last digits)"""
    m0, m1, m2 = m
    J = [[0] * 10 for _ in range(10)]
    J[0][0] = 1; J[0][1] = m0; J[0][2] = m1; J[0][3] = m2
    for k, (a, b, p) in enumerate(PAIRS, start=1):
        Q = 1 + u[a] * u[b]; R = u[p]
        J[k][p] = 3 * R * R * Q * Q; J[k][a] = R ** 3 * 2 * Q * u[b]; J[k][b] = R ** 3 * 2 * Q * u[a]
    d = [0] * 10
    d[1] = m0 * u[4]; d[4] = m0 * u[1]; d[2] = m1 * u[5]; d[5] = m1 * u[2]; d[3] = m2 * u[6]; d[6] = m2 * u[3]

    def row(terms):
        g = [0] * 10
        for c, a, b in terms:
            g[a] += c * u[b]; g[b] += c * u[a]
        return [g[j] - d[j] for j in range(10)]
    J[7] = row([(1, 0, 4), (m1, 2, 7), (m2, 3, 8)]); J[8] = row([(1, 0, 5), (m0, 1, 7), (m2, 3, 9)]); J[9] = row([(1, 0, 6), (m0, 1, 8), (m1, 2, 9)])
    return J


def solve(A, b):
    """elimination with the largest entry of a column as pivot"""
    n = len(b); M = [list(A[i]) + [b[i]] for i in range(n)]
    for c in range(n):
        piv = max(range(c, n), key=lambda r: abs(M[r][c])); M[c], M[piv] = M[piv], M[c]
        for r in range(c + 1, n):
            f = M[r][c] / M[c][c]
            for k in range(c, n + 1):
                M[r][k] = M[r][k] - f * M[c][k]
    x = [0] * n
    for r in range(n - 1, -1, -1):
        s = M[r][n]
        for k in range(r + 1, n):
            s = s - M[r][k] * x[k]
        x[r] = s / M[r][r]
    return x


def zero(X, start, BITS):
    """the zero at the masses X near the twenty rough numbers, with whole numbers at 2^-BITS"""
    Z = fixed(BITS); ONE = 1 << BITS; m = [Z((x.numerator << BITS) // x.denominator) for x in X]; mf = [float(x) for x in X]; one = Z(ONE)
    u = [Z(int(Fr(a) * ONE), int(Fr(b) * ONE)) for a, b in zip(start[:10], start[10:])]
    for it in range(80):                                            # Newton steps: the inverse in floats, the equations with all digits
        F = rows(m, u, one); J = jac(mf, [Steps(z.a / ONE, z.b / ONE) for z in u])
        if not any(f.a or f.b for f in F):
            break
        d = solve(J, [Steps(f.a / ONE, f.b / ONE) for f in F]); step = 0; n = []
        for z, w in zip(u, d):
            a, b = Fr(w.real), Fr(w.imag); a, b = (a.numerator << BITS) // a.denominator, (b.numerator << BITS) // b.denominator; n.append(Z(z.a - a, z.b - b)); step = max(step, abs(a), abs(b))
        u = n
        if step < 1 << 60:
            break
    return u


def near(v, bits):
    """v / 2^bits, to the nearest whole number"""
    return (v + (1 << (bits - 1))) >> bits


def certificate(X, start, radius, exact):
    """X: three exact masses, start: twenty rough numbers, radius 2^(radius - 120) -> mc, me, cr, ci, r, yr, yi
    exact: the inverse of the Jacobian with many digits; else in floats"""
    BITS = 340 if exact else 200; ONE = 1 << BITS; u = zero(X, start, BITS); mc = [round(x * SC) for x in X]; me = [int(x * SC != v) for x, v in zip(X, mc)]
    cr, ci = [near(z.a, BITS - 120) for z in u], [near(z.b, BITS - 120) for z in u]; ten = range(10)
    if exact:                                                       # the zero with 200 bits, Jacobian and inverse with 700
        W = fixed(700); one, none = W(1 << 700), W(0); v = [W(near(z.a, 140) << 500, near(z.b, 140) << 500) for z in u]; J = jac_exact([W((x.numerator << 700) // x.denominator) for x in X], v, W)
        Y = [solve(J, [one if i == k else none for i in ten]) for k in ten]; yr, yi = [[near(Y[k][i].a, 580) for k in ten] for i in ten], [[near(Y[k][i].b, 580) for k in ten] for i in ten]
    else:
        J = jac([float(x) for x in X], [Steps(z.a / ONE, z.b / ONE) for z in u]); Y = [solve(J, [1.0 if i == k else 0.0 for i in ten]) for k in ten]; yr, yi = [[round(Y[k][i].real * SC) for k in ten] for i in ten], [[round(Y[k][i].imag * SC) for k in ten] for i in ten]
    return mc, me, cr, ci, [1 << radius] * 10, yr, yi


def mirror(C):
    """the certificate at the mirror image of the zero (the first four numbers with the other sign), with the same inverse"""
    mc, me, cr, ci, *rest = C
    return (mc, me, [-x for x in cr[:4]] + cr[4:], [-x for x in ci[:4]] + ci[4:], *rest)


def jac_exact(m, u, W):
    """the Jacobian with whole numbers"""
    c = lambda k: W(k << 700); J = [[c(0)] * 10 for _ in range(10)]; J[0][0] = c(1); J[0][1], J[0][2], J[0][3] = m
    for k, (a, b, p) in enumerate(PAIRS, start=1):
        q = c(1) + u[a] * u[b]; r = u[p] * u[p]; s = c(2) * (r * u[p]) * q; J[k][p] = c(3) * r * (q * q); J[k][a] = s * u[b]; J[k][b] = s * u[a]
    for row, own, terms in ((7, 4, ((1, 2, 7), (2, 3, 8))), (8, 5, ((0, 1, 7), (2, 3, 9))), (9, 6, ((0, 1, 8), (1, 2, 9)))):
        g = [c(0)] * 10; g[0] = u[own]; g[own] = u[0]
        for i, a, b in terms:
            g[a] = g[a] + m[i] * u[b]; g[b] = g[b] + m[i] * u[a]
        for i, a, b in ((0, 1, 4), (1, 2, 5), (2, 3, 6)):
            g[a] = g[a] - m[i] * u[b]; g[b] = g[b] - m[i] * u[a]
        J[row] = g
    return J


def root12(n):
    """the twelfth root of a whole number, cut off"""
    a = math.isqrt(math.isqrt(n)); x = 1 << -(-a.bit_length() // 3)
    while True:
        y = (2 * x + a // (x * x)) // 3
        if y >= x:
            return x
        x = y


def power(X, e):
    """2^120 times the product of the powers X_k ^ (e_k / 12), cut off"""
    n = d = 1
    for x, k in zip(X, e):
        a, b = (x.numerator, x.denominator) if k >= 0 else (x.denominator, x.numerator); n *= a ** abs(k); d *= b ** abs(k)
    return root12((n << 12 * 160) // d) >> 40
