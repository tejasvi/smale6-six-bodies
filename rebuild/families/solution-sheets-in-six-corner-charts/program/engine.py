# The sum with a running correction is the method of A. Neumaier (1974) in the order of steps of the function sum() of CPython:
# Copyright (c) 2001-2025 Python Software Foundation, PSF-2.0; the licence text stands in THIRD_PARTY of this release.
"""Certified tubes over boxes of two parameters: the numbers of a box out of a start for its solution.

A chart is a system of 6 equations in 6 complex unknowns y with two real parameters (u, t).  On the box |u - uc| <= hu, |t - tc| <= ht the solution is approximated by a quadratic polynomial in the two
box variables (fitted at the 9 points of a 3 x 3 grid) and the inverse of the matrix of derivatives by a linear one; everything is rounded to whole numbers at 2^-60, and the radii are 8 times an exact bound
of the residual.  The double-precision steps stand here in the order in which they were done first.  Sums are written out, because sum() of Python does them in different ways: before version 3.14 it added
complex numbers one after the other, since then it carries a correction along.  Most sheets were made in the first way, a few in the second (exact = True).  The absolute value of a complex number is written
out too: where two numbers are equally large, its last digit decides which one becomes the pivot, and the C libraries differ in this digit."""
import math
import exact as T
S = 1 << 60; HUGE = 1 << 70
GRID = [(a, b) for a in (-1, 0, 1) for b in (-1, 0, 1)]
KIDS = ((-1, -1, '0'), (1, -1, '1'), (-1, 1, '2'), (1, 1, '3'))


def fit_matrix():
    """least squares over the 9 points for 1, a, b, a^2, ab, b^2, exactly and rounded once"""
    from fractions import Fraction as Q
    A = [[Q(v) for v in (1, a, b, a * a, a * b, b * b)] for a, b in GRID]; M = [[sum(r[i] * r[j] for r in A) for j in range(6)] + [Q(i == j) for j in range(6)] for i in range(6)]
    for c in range(6):
        p = next(r for r in range(c, 6) if M[r][c]); M[c], M[p] = M[p], M[c]; M[c] = [v / M[c][c] for v in M[c]]
        for r in range(6):
            if r != c and M[r][c]: f = M[r][c]; M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [[float(sum(M[k][6 + i] * A[j][i] for i in range(6))) for j in range(9)] for k in range(6)]


FIT = fit_matrix()


def length(z):
    """|z| after C. F. Borges, An Improved Algorithm for hypot(a, b), arXiv:1904.09481 (2019): the plain square root and one step of correction"""
    a, b = abs(z.real), abs(z.imag)
    if a < b: a, b = b, a
    if b <= a * 2.0 ** -54: return a + b
    h = math.sqrt(a * a + b * b)
    if h <= 2.0 * b: d = h - b; e = a * (2.0 * d - a) + (d - 2.0 * (a - b)) * d
    else: d = h - a; e = 2.0 * d * (a - 2.0 * b) + ((4.0 * d - b) * b + d * d)
    return h - e / (2.0 * h)


def total(z, exact):
    """sum of complex numbers: one after the other, or with the correction of Kahan, Babuska and Neumaier for both parts"""
    if not exact:
        s = 0
        for v in z: s = s + v
        return s
    if not z: return 0
    o = []
    for w in ([v.real for v in z], [v.imag for v in z]):
        h = 0.0 + w[0]; c = 0.0
        for x in w[1:]: t = h + x; c += (h - t) + x if abs(h) >= abs(x) else (x - t) + h; h = t
        o.append(h + c if c else h)
    return complex(*o)


def solve(A, B, exact=False):
    """A X = B for complex matrices, B given by its columns' rows (6 x m): elimination with the largest pivot, then from below"""
    M = [list(a) + list(b) for a, b in zip(A, B)]; w = len(M[0])
    for c in range(6):
        sizes = [length(M[r][c]) for r in range(c, 6)]; b = max(sizes); p = c + sizes.index(b)
        if b == 0: raise ZeroDivisionError
        M[c], M[p] = M[p], M[c]; m = M[c]; v = m[c]
        for r in range(c + 1, 6):
            q = M[r]; f = q[c] / v
            if f != 0:
                for k in range(c, w): q[k] -= f * m[k]
    X = [None] * 6
    for r in range(5, -1, -1):
        m = M[r]; x = []
        for k in range(6, w): x.append((m[k] - total([m[j] * X[j][k - 6] for j in range(r + 1, 6)], exact)) / m[r])
        X[r] = x
    return X


ONE = [[1.0 if i == j else 0.0 for j in range(6)] for i in range(6)]
def inverse(A, exact=False): return solve(A, ONE, exact)


def newton(ch, u, t, y):
    """(solution, size of the residual)"""
    y = list(y)
    for _ in range(40):
        F, J = ch.FJ(u, t, y)
        try: d = [r[0] for r in solve(J, [[-v] for v in F], ch.exact_sums)]
        except (ZeroDivisionError, OverflowError, ValueError): return y, float('inf')
        y = [a + b for a, b in zip(y, d)]
        if max([length(v) for v in d]) <= 1e-15 * (1 + max([length(v) for v in y])): break
    return y, max([length(v) for v in ch.FJ(u, t, y)[0]])


def track(ch, u0, t0, y, u1, t1, steps=8):
    """the solution followed along a line, or None"""
    for k in range(1, steps + 1):
        a = k / steps; y, r = newton(ch, u0 + a * (u1 - u0), t0 + a * (t1 - t0), y)
        if not r < 1e-9: return None
    return y


def whole(z): return int(round(z.real * S)), int(round(z.imag * S))


def centre(ch, box, y, real):
    """the 6 coefficients of the quadratic centre, whole numbers at 2^-60, and the solutions at the 9 points"""
    uc, hu, tc, ht = box; Y = [newton(ch, (uc + hu * a) / S, (tc + ht * b) / S, y)[0] for a, b in GRID]; C = []
    for w in FIT:
        r = []
        for i in range(6): z = whole(total([v * q[i] for v, q in zip(w, Y)], ch.exact_sums)); r.append((z[0], 0) if real else z)
        C.append(r)
    return C, Y


def linear_inverse(ch, box, Y):
    """inverse of the matrix of derivatives: value in the middle, half differences along the two axes"""
    uc, hu, tc, ht = box; Z = {}
    for k in (4, 7, 1, 5, 3): a, b = GRID[k]; Z[k] = inverse(ch.FJ((uc + hu * a) / S, (tc + ht * b) / S, Y[k])[1], ch.exact_sums)
    return [[whole(v) for v in r] for r in Z[4]], [[whole((a - b) / 2) for a, b in zip(p, q)] for p, q in zip(Z[7], Z[1])], [[whole((a - b) / 2) for a, b in zip(p, q)] for p, q in zip(Z[5], Z[3])]


def residuals(ch, box, C, P):
    """exact bounds of |P F(centre)|, one for each row"""
    q = [T.quad(*[C[k][i] for k in range(6)]) for i in range(6)]; F = ch.exact(*box, q)
    if len(P) == 1: return [T.size(T.row_const(r, F)) for r in P[0]]
    return [T.bound(T.row_lin(P[0][i], P[1][i], P[2][i], F)) for i in range(6)]


def numbers(ch, box, y, real, const=False):
    """(centre, inverse, radii before any enlargement)"""
    C, Y = centre(ch, box, y, real); P = ([[whole(v) for v in r] for r in inverse(ch.FJ(box[0] / S, box[2] / S, y)[1], ch.exact_sums)],) if const else linear_inverse(ch, box, Y); r = residuals(ch, box, C, P); return C, P, [8 * v + 64 for v in r]


def middle(C): return [complex(z[0], z[1]) / S for z in C[0]]
def kids(box): uc, hu, tc, ht = box; a, b = hu // 2, ht // 2; return [(uc + i * a, a, tc + j * b, b) for i, j, _ in KIDS]
