# The square root of a complex number is formed in the order of steps of the function cmath.sqrt of CPython (Modules/cmathmodule.c), written again here for single numbers:
# Copyright (c) 2001-2025 Python Software Foundation, PSF-2.0; the licence text stands in THIRD_PARTY of this release.
"""Roots, powers and complex numbers in double precision, the same digits on every machine: plain steps + - * / on doubles, and roots in whole numbers, correctly rounded."""
import math


def _double(n, t):
    """n / 2^t as the nearest double; n is a whole number that was cut off, so its last digit is made odd"""
    n |= 1
    return n / (1 << t) if t >= 0 else float(n << -t)


def power(x, k):
    """x^(-k/2) for x > 0 and odd k"""
    m, d = x.as_integer_ratio()             # x = m / d, d a power of 2
    t = 80 + max(0, (k * (m.bit_length() - d.bit_length())) // 2 + k)
    return _double(math.isqrt((d ** k << 2 * t) // m ** k), t)


def length(a, b):
    """the length of (a, b)"""
    p, q = a.as_integer_ratio()
    r, s = b.as_integer_ratio()
    d = max(q, s)
    n = (p * (d // q)) ** 2 + (r * (d // s)) ** 2
    if n == 0:
        return 0.0
    t = max(0, 70 - n.bit_length() // 2)
    return _double(math.isqrt(n << 2 * t), t + d.bit_length() - 1)


def times(a, b):
    return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]


def over(a, b):
    """a / b, the larger part of b divided out first"""
    if abs(b[0]) >= abs(b[1]):
        q = b[1] / b[0]
        d = b[0] + b[1] * q
        return (a[0] + a[1] * q) / d, (a[1] - a[0] * q) / d
    q = b[0] / b[1]
    d = b[0] * q + b[1]
    return (a[0] * q + a[1]) / d, (a[1] * q - a[0]) / d


def root(z):
    """the square root of a complex number with a real part that is not negative"""
    x, y = abs(z[0]) / 8.0, abs(z[1])
    s = 2.0 * math.sqrt(x + length(x, y / 8.0))
    d = y / (2.0 * s)
    return (s, math.copysign(d, z[1])) if z[0] >= 0.0 else (d, math.copysign(s, z[1]))


def turned(z):
    """1 / root(z), correctly rounded"""
    p, q = z[0].as_integer_ratio()
    r, s = z[1].as_integer_ratio()
    d = max(q, s)
    x, y = p * (d // q), r * (d // s)       # z = (x + i y) / d
    e = 2 * max(0, 110 - max(x.bit_length(), y.bit_length()))
    x, y = x << e, y << e
    n = x * x + y * y
    h = math.isqrt(n << 40)                 # |x + i y| 2^20
    a, b = math.isqrt((h + (x << 20)) << 41), math.isqrt((h - (x << 20)) << 41)     # 2^31 roots of 2 (|z| +- x), up to a factor
    u, v = (a, -b if y >= 0 else b)
    w = h
    # 1 / root(z) = (a - i b) / (2 |z|) in the scale of x, y; root(d 2^e) brings it back to z
    t = 400
    f = math.isqrt((d << e) << 200)         # root(d 2^e) 2^100
    k = (1 << t) // w
    return tuple(math.copysign(_double(abs(g) * k * f >> 200, t + 100 + 30 + 1 - 20 - 200), g) if g else 0.0 for g in (u, v))


def inverse(R, I, least):
    """the inverse of an 8 x 8 matrix R + i I by columns, the largest entry first; None when an entry to divide by is below `least`"""
    n = range(8)
    R = [list(r) + [1.0 if i == j else 0.0 for j in n] for i, r in enumerate(R)]
    I = [list(r) + [0.0] * 8 for r in I]
    for c in n:
        p = max(range(c, 8), key=lambda r: length(R[r][c], I[r][c]))
        if length(R[p][c], I[p][c]) < least:
            return None
        R[c], R[p], I[c], I[p] = R[p], R[c], I[p], I[c]
        x, y = over((1.0, 0.0), (R[c][c], I[c][c]))
        a, b = R[c], I[c]
        R[c], I[c] = a, b = [s * x - t * y for s, t in zip(a, b)], [s * y + t * x for s, t in zip(a, b)]
        for r in n:
            if r != c:
                f, g = R[r][c], I[r][c]
                if f != 0.0 or g != 0.0:
                    s, t = R[r], I[r]
                    for j in range(c, 16):
                        u, v = a[j], b[j]
                        s[j] -= f * u - g * v
                        t[j] -= f * v + g * u
    return [r[8:] for r in R], [r[8:] for r in I]
