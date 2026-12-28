# The length of a complex number is formed after C. F. Borges, An Improved Algorithm for hypot(a,b), arXiv:1904.09481 (2019), as the GNU C Library does it.
"""Square root, size and quotient of complex numbers and the roots of a polynomial, written out, so that every machine gives the same last digits.

The published numbers were computed with cmath.sqrt, abs, numpy's division and numpy.roots.  The first two call hypot of the C library, which has other last
digits from one version to the next (from_glibc.py has the one that is needed).  numpy.roots takes the eigenvalues of the companion matrix with LAPACK's
zgeev.  For a small matrix this is: balance by powers of two (zgebal), nothing to reduce, since the matrix has Hessenberg form already, and the single shift
QR iteration (zlahqr).  All of it stands here step by step in ordinary double precision, in the order of the compiled library; numbers are of ordinary size,
so its guards against overflow are left out.

The steps of csqrt follow cmath.sqrt of CPython 3.14 (Modules/cmathmodule.c): Copyright (c) 2001-2025 Python Software Foundation, PSF-2.0.
The steps of quot follow the division of complex numbers of numpy 2.5.3: Copyright (c) 2005-2025, NumPy Developers, BSD-3-Clause.
The steps from zladiv on follow LAPACK 3.12 (zladiv, zlarfg, zgebal, zlahqr) as OpenBLAS has it:
  Copyright (c) 1992-2023 The University of Tennessee and The University of Tennessee Research Foundation.  All rights reserved.
  Copyright (c) 2000-2023 The University of California Berkeley.  All rights reserved.
  Copyright (c) 2006-2023 The University of Colorado Denver.  All rights reserved.
  BSD-3-Clause; written in Python, for eigenvalues only and for matrices as they occur here.
The licence texts stand in THIRD_PARTY of this release."""
import math
from from_glibc import fma, length, root  # noqa: F401

ULP, SAFMIN = 2.0 ** -52, 2.0 ** -1022


def size(z):
    """abs(z)"""
    return length(z.real, z.imag)


def csqrt(z):
    """cmath.sqrt(z)"""
    if z.real == 0. and z.imag == 0.:
        return complex(0., z.imag)
    a, b = abs(z.real) / 8.0, abs(z.imag)
    s = 2.0 * math.sqrt(a + length(a, b / 8.0))
    d = b / (2.0 * s)
    return complex(s, math.copysign(d, z.imag)) if z.real >= 0. else complex(d, math.copysign(s, z.imag))


def over(a, b):
    """a / b as numpy divides (Smith's way, with one reciprocal; Python's own division has other last digits)"""
    return complex(*quot((a.real, a.imag), (b.real, b.imag)))


# ---------------------------------------------------------------- numpy.roots; a number is a pair here
def mul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def conj(a):
    return (a[0], -a[1])


def abs1(a):
    return abs(a[0]) + abs(a[1])


def quot(a, b):
    """numpy's division (Smith)"""
    if abs(b[0]) >= abs(b[1]):
        r = b[1] / b[0]
        s = 1.0 / (b[0] + b[1] * r)
        return ((a[0] + a[1] * r) * s, (a[1] - a[0] * r) * s)
    r = b[0] / b[1]
    s = 1.0 / (b[1] + b[0] * r)
    return ((a[0] * r + a[1]) * s, (a[1] * r - a[0]) * s)


def zladiv(x, y):
    """LAPACK's division"""
    def one(a, b, c, d, r, t):
        if r != 0.0:
            br = b * r
            return (a + br) * t if br != 0.0 else a * t + (b * t) * r
        return (a + d * (b / c)) * t
    a, b, c, d = x[0], x[1], y[0], y[1]
    if abs(d) <= abs(c):
        r = d / c
        t = 1.0 / (c + d * r)
        return one(a, b, c, d, r, t), one(b, -a, c, d, r, t)
    r = c / d
    t = 1.0 / (d + c * r)
    return one(b, a, d, c, r, t), -one(a, -b, d, c, r, t)


def reflect(a, x):
    """zlarfg for two entries, the second one real: beta, second entry, tau"""
    if x[0] == 0.0 and x[1] == 0.0 and a[1] == 0.0:
        return a, x, (0.0, 0.0)
    n = abs(x[0]) if x[1] == 0.0 else length(x[0], x[1])
    w = max(abs(a[0]), abs(a[1]), n)
    p, q, r = abs(a[0]) / w, abs(a[1]) / w, n / w
    beta = -math.copysign(w * math.sqrt(p * p + q * q + r * r), a[0])
    return (beta, 0.0), mul(zladiv((1.0, 0.0), (a[0] - beta, a[1])), x), ((beta - a[0]) / beta, -a[1] / beta)


def balance(H, n):
    """zgebal: rows and columns get comparable length, by powers of two"""
    again = True
    while again:
        again = False
        for i in range(n):
            c = math.sqrt(sum(H[k][i][0] * H[k][i][0] + H[k][i][1] * H[k][i][1] for k in range(n)))
            r = math.sqrt(sum(H[i][k][0] * H[i][k][0] + H[i][k][1] * H[i][k][1] for k in range(n)))
            if c == 0.0 or r == 0.0:
                continue
            g, f, s = r / 2, 1.0, c + r
            while c < g:
                f, c, r, g = f * 2, c * 2, r / 2, g / 2
            g = c / 2
            while g >= r:
                f, c, g, r = f / 2, c / 2, g / 2, r * 2
            if c + r >= 0.95 * s:
                continue
            again = True
            for k in range(n):
                H[i][k] = (H[i][k][0] / f, H[i][k][1] / f)
            for k in range(n):
                H[k][i] = (H[k][i][0] * f, H[k][i][1] * f)


def cut_point(H, i, n, small):
    """the largest l so that the entry left of (l, l) may be taken as zero"""
    k = i
    while k > 0:
        a = abs1(H[k][k - 1])
        if a <= small:
            break
        t = abs1(H[k - 1][k - 1]) + abs1(H[k][k])
        if t == 0.0:
            if k - 2 >= 0:
                t += abs(H[k - 1][k - 2][0])
            if k + 1 <= n - 1:
                t += abs(H[k + 1][k][0])
        if abs(H[k][k - 1][0]) <= ULP * t:
            b, d = abs1(H[k - 1][k]), abs1(sub(H[k - 1][k - 1], H[k][k]))
            ab, ba, e = max(a, b), min(a, b), abs1(H[k][k])
            aa, bb = max(e, d), min(e, d)
            s = aa + ab
            if ba * (ab / s) <= max(small, ULP * (bb * (aa / s))):
                break
        k -= 1
    return k


def shift(H, i, l, since):
    if since % 20 == 0:
        return add((0.75 * abs(H[i][i - 1][0]), 0.0), H[i][i])
    if since % 10 == 0:
        return add((0.75 * abs(H[l + 1][l][0]), 0.0), H[l][l])
    t = H[i][i]
    u = mul(root(H[i - 1][i]), root(H[i][i - 1]))
    if abs1(u) == 0.0:
        return t
    x = sub(H[i - 1][i - 1], t)
    x = (0.5 * x[0], 0.5 * x[1])
    sx = abs1(x)
    s = max(abs1(u), sx)
    p, r = (x[0] / s, x[1] / s), (u[0] / s, u[1] / s)
    y = root(add(mul(p, p), mul(r, r)))
    y = (s * y[0], s * y[1])
    if sx > 0.0 and (x[0] / sx) * y[0] + (x[1] / sx) * y[1] < 0.0:
        y = (-y[0], -y[1])
    return sub(t, mul(u, zladiv(u, add(x, y))))


def sweep(H, l, i, t):
    """one step of the iteration with the shift t on the rows and columns l .. i"""
    m = i - 1
    while True:
        h = sub(H[m][m], t)
        b = H[m + 1][m][0]
        s = abs1(h) + abs(b)
        h, b = (h[0] / s, h[1] / s), b / s
        if m == l or abs(H[m][m - 1][0]) * abs(b) <= ULP * (abs1(h) * (abs1(H[m][m]) + abs1(H[m + 1][m + 1]))):
            break
        m -= 1
    v = [h, (b, 0.0)]
    for k in range(m, i):
        if k > m:
            v = [H[k][k - 1], H[k + 1][k - 1]]
        v1, v2, t1 = reflect(*v)
        if k > m:
            H[k][k - 1], H[k + 1][k - 1] = v1, (0.0, 0.0)
        t2 = t1[0] * v2[0] - t1[1] * v2[1]
        for j in range(k, i + 1):
            s = add(mul(conj(t1), H[k][j]), (t2 * H[k + 1][j][0], t2 * H[k + 1][j][1]))
            H[k][j] = sub(H[k][j], s)
            H[k + 1][j] = sub(H[k + 1][j], mul(s, v2))
        for j in range(l, min(k + 2, i) + 1):
            s = add(mul(t1, H[j][k]), (t2 * H[j][k + 1][0], t2 * H[j][k + 1][1]))
            H[j][k] = sub(H[j][k], s)
            H[j][k + 1] = sub(H[j][k + 1], mul(s, conj(v2)))
        if k == m and m > l:
            z = (1.0 - t1[0], -t1[1])
            a = length(*z)
            z = (z[0] / a, z[1] / a)
            H[m + 1][m] = mul(H[m + 1][m], conj(z))
            if m + 2 <= i:
                H[m + 2][m + 1] = mul(H[m + 2][m + 1], z)
            for j in range(m, i + 1):
                if j != m + 1:
                    for c in range(j + 1, i + 1):
                        H[j][c] = mul(z, H[j][c])
                    for c in range(l, j):
                        H[c][j] = mul(conj(z), H[c][j])
    z = H[i][i - 1]
    if z[1] != 0.0:
        a = length(*z)
        H[i][i - 1] = (a, 0.0)
        z = (z[0] / a, z[1] / a)
        for c in range(l, i):
            H[c][i] = mul(z, H[c][i])


def eigenvalues(H):
    """of a matrix in Hessenberg form with a real subdiagonal"""
    n = len(H)
    balance(H, n)
    w, small, i = [None] * n, SAFMIN * (n / ULP), n - 1
    while i >= 0:
        for since in range(1, 30 * max(10, n) + 2):
            l = cut_point(H, i, n, small)
            if l > 0:
                H[l][l - 1] = (0.0, 0.0)
            if l >= i:
                break
            sweep(H, l, i, shift(H, i, l, since))
        else:
            raise ArithmeticError('no convergence')
        w[i] = H[i][i]
        i = l - 1
    return w


def roots(p):
    """numpy.roots(p); p: complex coefficients, the highest first, the first and the last not zero"""
    p = [(z.real, z.imag) for z in map(complex, p)]
    n = len(p) - 1
    H = [[quot((-z[0], -z[1]), p[0]) for z in p[1:]]] + [[(1.0 if j == i - 1 else 0.0, 0.0) for j in range(n)] for i in range(1, n)]
    return [complex(*z) for z in eigenvalues(H)]
