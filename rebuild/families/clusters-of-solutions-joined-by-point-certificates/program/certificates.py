"""certificates.py: a point certificate (masses, root of ten equations at an exact mass, inverse of the Jacobian) from the mass and a rough root, and the powers of the masses in the charts.
Whole numbers and + - * / on Python's floats, each step in a fixed order: the same numbers on every machine."""
import math
from fractions import Fraction as Fr
SC = 1 << 120
PAIRS = [(0, 1, 4), (0, 2, 5), (0, 3, 6), (1, 2, 7), (1, 3, 8), (2, 3, 9)]
BITS = 200; ONE = 1 << BITS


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


class Z:
    """complex numbers with whole numbers at 2^-200"""
    __slots__ = ('a', 'b')

    def __init__(self, a, b=0):
        self.a, self.b = a, b

    def __add__(self, o):
        return Z(self.a + o.a, self.b + o.b)

    def __sub__(self, o):
        return Z(self.a - o.a, self.b - o.b)

    def __mul__(self, o):
        return Z((self.a * o.a - self.b * o.b) >> BITS, (self.a * o.b + self.b * o.a) >> BITS)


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


def certificate(X, start, radius=56):
    """X: three exact masses, start: twenty rough numbers, radius 2^(radius - 120) -> mc, me, cr, ci, r, yr, yi"""
    m = [Z((x.numerator << BITS) // x.denominator) for x in X]; mf = [float(x) for x in X]; one = Z(ONE)
    u = [Z(int(Fr(a) * ONE), int(Fr(b) * ONE)) for a, b in zip(start[:10], start[10:])]
    for it in range(60):                                            # Newton steps: the inverse in floats, the equations with 200 bits
        F = rows(m, u, one); uf = [Steps(z.a / ONE, z.b / ONE) for z in u]; J = jac(mf, uf); big = max(max(abs(f.a), abs(f.b)) for f in F)
        if not big:
            break
        d = solve(J, [Steps(f.a / ONE, f.b / ONE) for f in F]); step = 0; n = []
        for z, w in zip(u, d):
            a, b = Fr(w.real), Fr(w.imag); a, b = (a.numerator << BITS) // a.denominator, (b.numerator << BITS) // b.denominator; n.append(Z(z.a - a, z.b - b)); step = max(step, abs(a), abs(b))
        u = n
        if step < 1 << 60:
            break
    rnd = lambda v: (v + (1 << (BITS - 121))) >> (BITS - 120)
    mc = [round(x * SC) for x in X]; me = [int(x * SC != v) for x, v in zip(X, mc)]
    J = jac(mf, [Steps(z.a / ONE, z.b / ONE) for z in u]); Y = [solve(J, [1.0 if i == k else 0.0 for i in range(10)]) for k in range(10)]
    big = lambda v: round(v * SC)
    return mc, me, [rnd(z.a) for z in u], [rnd(z.b) for z in u], [1 << radius] * 10, [[big(Y[k][i].real) for k in range(10)] for i in range(10)], [[big(Y[k][i].imag) for k in range(10)] for i in range(10)]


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
