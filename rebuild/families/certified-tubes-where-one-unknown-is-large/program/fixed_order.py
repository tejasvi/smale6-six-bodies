"""Small complex linear algebra, written out step by step in double precision, so that every processor gives the same last digits.

The numbers in our files were found with numpy and its library OpenBLAS (LAPACK).  Their last digits depend on the order in which the
library adds up, and that depends on the processor.  Two forms were at work, and both stand here:
  wide = True    as on processors with AVX-512          wide = False   as on processors with AVX2 but without it
Matrices are lists of rows, numbers are pairs (real part, imaginary part); fma(a, b, c) is a b + c with one rounding.

The order of the operations is that of OpenBLAS and of LAPACK (both under the BSD licence with three clauses), found from their public
source and by comparing results number by number; the code is our own.
"""
try:
    from math import fma
except ImportError:                                                    # Python before 3.13: exact, but slow
    from fractions import Fraction

    def fma(a, b, c):
        if a == 0 or b == 0:
            return a * b + c
        r = Fraction(a) * Fraction(b) + Fraction(c)
        return r.numerator / r.denominator if r else a * b + c


def mul(a, b, wide):
    """one complex product"""
    if wide:
        return fma(a[0], b[0], -(a[1] * b[1])), fma(a[0], b[1], a[1] * b[0])
    return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]


def dot(a, b, alternating=False):
    """the sum of a[k] b[k]: four separate sums, or two sums with fused steps in turn"""
    if alternating:
        c = d = 0.0
        for x, y in zip(a, b):
            c = fma(x[0], y[0], -fma(x[1], y[1], -c))
            d = fma(x[1], y[0], fma(x[0], y[1], d))
        return c, d
    x, y = a[0], b[0]
    p, q, r, s = x[0] * y[0], x[1] * y[1], x[1] * y[0], x[0] * y[1]
    for x, y in zip(a[1:], b[1:]):
        p, q, r, s = fma(x[0], y[0], p), fma(x[1], y[1], q), fma(x[1], y[0], r), fma(x[0], y[1], s)
    return p - q, r + s


def reciprocal(a, wide):
    r, i = a
    if abs(r) >= abs(i):
        q = i / r
        d = 1.0 / (r * (fma(q, q, 1.0) if wide else 1.0 + q * q))
        return d, -q * d
    q = r / i
    d = 1.0 / (i * (fma(q, q, 1.0) if wide else 1.0 + q * q))
    return q * d, -d


def factors(M, wide):
    """L and U by columns, and the exchanges of rows"""
    n = len(M)
    A = [[M[i][j] for i in range(n)] for j in range(n)]
    exchanges = []
    for j in range(n):
        b = A[j]
        for i, p in enumerate(exchanges):
            b[i], b[p] = b[p], b[i]
        for i in range(j):
            x = (-b[i][0], -b[i][1])
            for t in range(i + 1, j):
                u = mul(x, A[i][t], wide)
                b[t] = (b[t][0] + u[0], b[t][1] + u[1])
        if j:
            four = n - (n - j) % 4
            for t in range(j, n):
                re = im = 0.0
                if t < four:
                    s = 0
                    while s < j:
                        g = 4 if j - s >= 4 else 2 if j - s >= 2 else 1
                        u = dot([A[c][t] for c in range(s, s + g)], b[s:s + g])
                        re, im, s = re + u[0], im + u[1], s + g
                else:
                    for c in range(j):
                        u = mul(A[c][t], b[c], wide)
                        re, im = re + u[0], im + u[1]
                b[t] = (b[t][0] - re, b[t][1] - im)
        p = max(range(j, n), key=lambda t: (abs(b[t][0]) + abs(b[t][1]), -t))
        exchanges.append(p)
        if p != j:
            for c in range(j + 1):
                A[c][j], A[c][p] = A[c][p], A[c][j]
        q = reciprocal(b[j], False)
        for t in range(j + 1, n):
            b[t] = mul(q, b[t], False)
    return A, exchanges


def blocks(n):
    out, i = [], 0
    while i < n:
        g = 4 if n - i >= 4 else 2 if n - i >= 2 else 1
        out.append((i, i + g))
        i += g
    return out


def back(A, diagonal, c, wide):
    """L y = c, then U x = y, in blocks of 4, 2 and 1 rows"""
    n = len(c)
    for lo, hi in blocks(n):
        if lo:
            for t in range(lo, hi):
                u = dot([A[s][t] for s in range(lo)], c[:lo], wide and hi - lo < 4)
                c[t] = (c[t][0] - u[0], c[t][1] - u[1])
        for s in range(lo, hi):
            v = c[s] = mul((1.0, 0.0), c[s], wide)
            for t in range(s + 1, hi):
                u = mul(v, A[s][t], wide)
                c[t] = (c[t][0] - u[0], c[t][1] - u[1])
    for lo, hi in reversed(blocks(n)):
        if hi < n:
            for t in range(lo, hi):
                u = dot([A[s][t] for s in range(hi, n)], c[hi:], wide and hi - lo < 4)
                c[t] = (c[t][0] - u[0], c[t][1] - u[1])
        for s in range(hi - 1, lo - 1, -1):
            v = c[s] = mul(diagonal[s], c[s], wide)
            for t in range(lo, s):
                u = mul(v, A[s][t], wide)
                c[t] = (c[t][0] - u[0], c[t][1] - u[1])
    return c


def solve(M, v, wide):
    """x with M x = v"""
    A, exchanges = factors(M, wide)
    c = list(v)
    for i, p in enumerate(exchanges):
        c[i], c[p] = c[p], c[i]
    return back(A, [reciprocal(A[j][j], wide) for j in range(len(c))], c, wide)


def inverse(M, wide):
    n = len(M)
    A, exchanges = factors(M, wide)
    X = [[(1.0 if i == j else 0.0, 0.0) for i in range(n)] for j in range(n)]
    for i, p in enumerate(exchanges):
        for c in X:
            c[i], c[p] = c[p], c[i]
    diagonal = [reciprocal(A[j][j], wide) for j in range(n)]
    X = [back(A, diagonal, c, wide) for c in X]
    return [[X[j][i] for j in range(n)] for i in range(n)]


# ---- least squares with one fixed matrix
def conjugate_dot(c, v, wide):
    """the sum of conj(c[i]) v[i]: four products at a time in two lanes, the last n % 4 one after the other"""
    n = len(v)
    m = n - n % 4
    r = s = 0.0
    if m:
        p = [0.0] * 8
        for i in range(m):
            k = 4 * (i % 2)
            a, b = c[i], v[i]
            p[k] = fma(a[0], b[0], p[k])
            p[k + 1] = fma(a[1], b[0], p[k + 1])
            p[k + 2] = fma(a[0], b[1], p[k + 2])
            p[k + 3] = fma(a[1], b[1], p[k + 3])
        r = (p[3] + p[0]) + (p[7] + p[4])
        s = (p[2] - p[1]) + (p[6] - p[5])
    if m < n:
        t = None
        for a, b in zip(c[m:], v[m:]):
            if wide:
                w = fma(a[0], b[0], a[1] * b[1]), fma(a[0], b[1], -(a[1] * b[0]))
            else:
                w = a[0] * b[0] + a[1] * b[1], a[0] * b[1] - a[1] * b[0]
            t = w if t is None else (t[0] + w[0], t[1] + w[1])
        r, s = r + t[0], s + t[1]
    return r, s


def reflect(columns, top, v, tau, wide):
    """C - tau w w^H C with w = (1, v), for the rows top, top + 1, .. of every column; the first row goes by itself"""
    if tau == (0.0, 0.0):
        return
    n = len(v)
    while n and v[n - 1] == (0.0, 0.0):                                # zeros at the end are left out
        n -= 1
    m = n - n % 16
    a, b = -tau[0], -tau[1]
    for c in columns:
        if not n:
            c[top] = mul((1.0 - tau[0], b), c[top], False)
            continue
        w = conjugate_dot(c[top + 1:top + 1 + n], v[:n], wide)
        w = (w[0] + c[top][0], w[1] - c[top][1])
        u = mul(tau, (w[0], -w[1]), False)
        c[top] = (c[top][0] - u[0], c[top][1] - u[1])
        if wide:
            x, y = fma(a, w[0], b * w[1]), fma(-a, w[1], b * w[0])
        else:
            x, y = a * w[0] + b * w[1], -a * w[1] + b * w[0]
        for i in range(n):
            (p, q), (r, s) = v[i], c[top + 1 + i]
            if i < m:
                c[top + 1 + i] = fma(-y, q, fma(x, p, r)), fma(y, p, fma(x, q, s))
            else:
                u = mul((x, y), (p, q), wide)
                c[top + 1 + i] = r + u[0], s + u[1]


def chain(a, b):
    s = 0.0
    for x, y in zip(a, b):
        s = fma(x, y, s)
    return s


class LeastSquares:
    """the coefficients that fit given values best, for one matrix, whose factors the library has found:
    two rows of reflections, singular values with their two orthogonal matrices, a third row of reflections"""

    def __init__(self, stored, wide):
        x = float.fromhex
        pair = lambda z: (x(z[0]), x(z[1]))
        self.wide = wide
        self.first, self.second, self.third = ([([pair(z) for z in v], pair(t)) for v, t in stored[k]] for k in ('first', 'second', 'third'))
        self.left, self.right = ([[x(z) for z in row] for row in stored[k]] for k in ('left', 'right'))
        self.inverse = [1.0 / x(z) for z in stored['values']]
        self.scale = 1.0 / x(stored['scale'])

    def __call__(self, columns):
        n, C, out = len(self.left), [list(c) for c in columns], []
        for part in (self.first, self.second):
            for i, (v, tau) in enumerate(part):
                reflect(C, i, v, tau, self.wide)
        for c in C:
            parts = []
            for h in (0, 1):
                b = [z[h] for z in c[:n]]
                b = [chain(u, b) * f for u, f in zip(self.left, self.inverse)]
                parts.append([chain(u, b) * self.scale for u in self.right])
            out.append(list(zip(*parts)))
        for i in range(n - 2, -1, -1):
            v, tau = self.third[i]
            reflect(out, i + 1, v, tau, self.wide)
        return out
