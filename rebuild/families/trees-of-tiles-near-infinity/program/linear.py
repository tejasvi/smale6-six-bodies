"""linear.py: products and the inverse of small matrices in single double-precision operations

The certificates hold the last digits that numpy gave with its library OpenBLAS. These digits depend on the routines that the library
takes for a processor. They are written out here step by step, so they come out on every computer and without numpy:
  sky = True    as on processors with AVX-512
  sky = False   as on processors without it
The order of the operations is that of OpenBLAS with its LAPACK routines and of numpy 2.5.3, written anew in Python. All three stand under the BSD licence:
  OpenBLAS  Copyright (c) 2011-2014, The OpenBLAS Project; LAPACK  Copyright (c) 1992-2023, The University of Tennessee and others;
  numpy     Copyright (c) 2005-2025, NumPy Developers; the full texts lie beside this file (LICENCE-*.txt).
fma(a, b, c) = a b + c with one rounding. Complex matrices are lists of rows of pairs (real part, imaginary part)."""
import math

try:
    from math import fma
except ImportError:                     # Python before 3.13
    fma = None
# Three sums whose exact value lies half way between two doubles; some C libraries round them wrongly on processors without the
# instruction (before 2013). The fourth is 0 where the product is rounded first.
CASES = (("-0x1.be6c378p+16", "-0x1.1d278p-33", "0x1.3fb35679e624ap-6", "0x1.3ff17ee555a6ap-6"),
         ("-0x1.0cc93dd8p+17", "-0x1.cba8p-22", "0x1.f599a33bcb293p+6", "0x1.f5d5f6e28984ep+6"),
         ("0x1.b82d878p-32", "-0x1.af478p-12", "0x1.8321102ad6f3p-33", "0x1.82c45e37dbf8p-33"),
         ("0x1.999999999999ap-4", "0x1.4p+3", "-0x1p+0", "0x1p-54"))
if fma is None or any(fma(*[float.fromhex(z) for z in t[:3]]) != float.fromhex(t[3]) for t in CASES):   # then exact, slower
    from fractions import Fraction

    def fma(a, b, c):
        if a == 0 or b == 0:
            return a * b + c
        r = Fraction(a) * Fraction(b) + Fraction(c)
        return r.numerator / r.denominator if r else a * b + c


def mul(a, b, sky):
    """one complex product as the library's C code forms it"""
    if sky:
        return fma(a[0], b[0], -(a[1] * b[1])), fma(a[0], b[1], a[1] * b[0])
    return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]


def dot(a, b, form):
    """sum of a[k] b[k]: form 0 two separate sums, 1 alternating fused steps with b.re first, 2 with b.im first"""
    if form == 0:
        p = q = r = s = None
        for x, y in zip(a, b):
            if p is None:
                p, q, r, s = x[0] * y[0], x[1] * y[1], x[1] * y[0], x[0] * y[1]
            else:
                p, q, r, s = fma(x[0], y[0], p), fma(x[1], y[1], q), fma(x[1], y[0], r), fma(x[0], y[1], s)
        return p - q, r + s
    c = d = 0.0
    if form == 1:
        for x, y in zip(a, b):
            c = fma(x[1], y[1], -fma(x[0], y[0], -c))
            d = fma(x[0], y[1], fma(x[1], y[0], d))
        return -c, d
    for x, y in zip(a, b):
        c = fma(x[0], y[0], -fma(x[1], y[1], -c))
        d = fma(x[1], y[0], fma(x[0], y[1], d))
    return c, d


def form(row, rows, cols, sky):
    """which form the kernel takes for a row of a block of rows, when cols columns are worked on together"""
    four = row < rows - rows % 4
    return (0 if four else 2) if sky else (1 if four and cols >= 4 else 0)


def product(A, B, sky):
    """A @ B for matrices stored by rows: the library sees the transposed problem"""
    n, k, m = len(A), len(B), len(B[0])
    if m < 2 or n < 2:
        raise ValueError('for a single row or column the library takes another routine')
    out = [[None] * m for _ in range(n)]
    j = 0
    while j < n:                        # rows of A in groups of 6, then 2, then 1
        g = 6 if n - j >= 6 else 2 if n - j >= 2 else 1
        for i in range(m):
            f, col = form(i, m, g, sky), [B[t][i] for t in range(k)]
            for h in range(j, j + g):
                out[h][i] = dot(col, A[h], f)
        j += g
    return out


def reciprocal(a, sky):
    r, i = a
    if abs(r) >= abs(i):
        q = i / r
        d = 1.0 / (r * (fma(q, q, 1.0) if sky else 1.0 + q * q))
        return d, -q * d
    q = r / i
    d = 1.0 / (i * (fma(q, q, 1.0) if sky else 1.0 + q * q))
    return q * d, -d


def factor(M, sky):
    """the factors L and U by columns, with the row exchanges"""
    n = len(M)
    A = [[M[i][j] for i in range(n)] for j in range(n)]          # columns
    piv = []
    for j in range(n):                                           # LU factors, column by column
        b = A[j]
        for i, p in enumerate(piv):
            b[i], b[p] = b[p], b[i]
        for i in range(j):
            x = (-b[i][0], -b[i][1])
            for t in range(i + 1, j):
                u = mul(x, A[i][t], sky)
                b[t] = (b[t][0] + u[0], b[t][1] + u[1])
        if j:
            m = n - j
            for t in range(j, n):
                if t < n - m % 4:
                    yr = yi = 0.0
                    s = 0
                    while s < j:
                        g = 4 if j - s >= 4 else 2 if j - s >= 2 else 1
                        u = dot([A[c][t] for c in range(s, s + g)], b[s:s + g], 0)
                        yr, yi, s = yr + u[0], yi + u[1], s + g
                else:
                    yr = yi = 0.0
                    for c in range(j):
                        u = mul(A[c][t], b[c], sky)
                        yr, yi = yr + u[0], yi + u[1]
                b[t] = (b[t][0] - yr, b[t][1] - yi)
        p = max(range(j, n), key=lambda t: (abs(b[t][0]) + abs(b[t][1]), -t))
        piv.append(p)
        if p != j:
            for c in range(j + 1):
                A[c][j], A[c][p] = A[c][p], A[c][j]
        q = reciprocal(b[j], False)
        for t in range(j + 1, n):
            b[t] = mul(q, b[t], False)
    return A, piv


def back(A, c, sky):
    """L y = c, then U x = y, in blocks of 4, 2 and 1 rows"""
    n = len(c)
    diag = [reciprocal(A[j][j], sky) for j in range(n)]
    blocks = []
    i = 0
    while i < n:
        g = 4 if n - i >= 4 else 2 if n - i >= 2 else 1
        blocks.append((i, i + g))
        i += g
    for lo, hi in blocks:
        if lo:
            for t in range(lo, hi):
                u = dot([A[s][t] for s in range(lo)], c[:lo], 0 if hi - lo == 4 or not sky else 2)
                c[t] = (c[t][0] - u[0], c[t][1] - u[1])
        for s in range(lo, hi):
            v = mul((1.0, 0.0), c[s], sky)
            c[s] = v
            for t in range(s + 1, hi):
                u = mul(v, A[s][t], sky)
                c[t] = (c[t][0] - u[0], c[t][1] - u[1])
    for lo, hi in reversed(blocks):
        if hi < n:
            for t in range(lo, hi):
                u = dot([A[s][t] for s in range(hi, n)], c[hi:], 0 if hi - lo == 4 or not sky else 2)
                c[t] = (c[t][0] - u[0], c[t][1] - u[1])
        for s in range(hi - 1, lo - 1, -1):
            v = mul(diag[s], c[s], sky)
            c[s] = v
            for t in range(lo, s):
                u = mul(v, A[s][t], sky)
                c[t] = (c[t][0] - u[0], c[t][1] - u[1])
    return c


def times(A, x, sky):
    """A @ x for a matrix by rows and one column x"""
    n = len(x)
    m = n - n % 4
    out = []
    for a in A:
        p = [[0.0, 0.0], [0.0, 0.0]]
        q = [[0.0, 0.0], [0.0, 0.0]]
        for i in range(m):
            l = i % 2
            p[l] = [fma(a[i][0], x[i][0], p[l][0]), fma(a[i][1], x[i][0], p[l][1])]
            q[l] = [fma(a[i][1], x[i][1], q[l][0]), fma(a[i][0], x[i][1], q[l][1])]
        r = (p[0][0] - q[0][0]) + (p[1][0] - q[1][0])
        s = (p[0][1] + q[0][1]) + (p[1][1] + q[1][1])
        if m < n:
            u = v = None
            for i in range(m, n):
                w = mul(a[i], x[i], sky)
                u, v = w if u is None else (u + w[0], v + w[1])
            r, s = (r + u, s + v) if m else (u, v)
        out.append((r, s))
    return out


def inverse(M, sky):
    n = len(M)
    A, piv = factor(M, sky)
    X = [[(1.0 if i == j else 0.0, 0.0) for i in range(n)] for j in range(n)]
    for i, p in enumerate(piv):
        for c in X:
            c[i], c[p] = c[p], c[i]
    X = [back(A, c, sky) for c in X]
    return [[X[j][i] for j in range(n)] for i in range(n)]


def real_times(M, v):
    """M v for a real matrix with seven columns: four products at once, the last three on their own"""
    out = []
    for a in M:
        l = [a[i] * v[i] for i in range(4)]
        out.append((l[0] + l[2]) + (l[1] + l[3]) + fma(a[6], v[6], fma(a[4], v[4], a[5] * v[5])))
    return out


def length(v, sky):
    """the Euclidean length of a short real vector"""
    s = 0.0
    for x in v: s = fma(x, x, s) if sky else s + x * x
    return math.sqrt(s)
