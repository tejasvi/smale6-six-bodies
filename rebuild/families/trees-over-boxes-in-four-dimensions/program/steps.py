"""The floating-point steps of the search, written out so that every machine gives the same digits.

The search guesses a polynomial in double precision, rounds it to whole numbers at 2^-52 and proves its error with exact arithmetic. The guesses were first made with numpy on
a processor with AVX-512: there a product of two complex numbers has one fused step in each part, and a quotient goes by the reciprocal of the denominator.
The order of these two is that of numpy 2.5.3 (BSD-3-Clause, Copyright (c) 2005-2025, NumPy Developers); no line of its code stands here.
Powers, sine and cosine come from the C library of the system. The rest is written here from published formulas and holds no code of a library:
  size      C. F. Borges, An Improved Algorithm for hypot(a, b), arXiv:1904.09481 (2019), with a fused multiply-add
  quotient  R. L. Smith, Algorithm 116: Complex division, Communications of the ACM 5 (1962), 435
  root      the square root of x + iy out of its length d: its larger part is the root of (d + |x|) / 2, the other one y divided by twice the larger
  angle     the arc tangent in whole numbers, rounded once"""
import math, struct
try: fma = math.fma
except AttributeError:
    from fractions import Fraction
    def fma(a, b, c): return float(Fraction(a) * Fraction(b) + Fraction(c)) or a * b + c


def size(x, y):
    """the length of x + iy"""
    b, a = sorted((abs(x), abs(y)))                                          # a >= b
    if b * 2.0 ** 54 <= a: return a + b
    if a > 2.0 * b: return math.sqrt(fma(a, a, b * b))
    return math.sqrt(fma(2.0 * b, a, (a - b) * (a - b)))                      # a^2 + b^2 = 2 a b + (a - b)^2, here the difference is exact


def fused(a, b):
    """product of two complex numbers with one fused step in each part"""
    return complex(fma(a.real, b.real, -(a.imag * b.imag)), fma(a.real, b.imag, a.imag * b.real))


def quotient(a, b):
    """a / b by the reciprocal of the denominator"""
    r, i = b.real, b.imag
    if abs(r) >= abs(i): t = i / r; s = 1.0 / (r + i * t); return complex((a.real + a.imag * t) * s, (a.imag - a.real * t) * s)
    t = r / i; s = 1.0 / (i + r * t); return complex((a.real * t + a.imag) * s, (a.imag * t - a.real) * s)


def root(c):
    """the square root with real part >= 0"""
    x, y = c.real, c.imag; g = math.sqrt((size(x, y) + abs(x)) / 2.0)
    if g == 0: return complex(0.0, y)
    k = abs(y) / g / 2.0 if x else g; u, v = (g, k) if x >= 0 else (k, g); return complex(u, math.copysign(v, y))


def angle(y, x, last=0):
    """arc tangent of y / x for x > 0: atan t = 16 atan(t'), t' after four halvings t -> t / (1 + sqrt(1 + t^2)), and the series.
    last: the first computer's vector library gave the neighbour of the rounded value in some cases; the plan names them: +1 the next larger size, -1 the next smaller one"""
    if y == 0: return y
    (a, b), (c, d) = abs(y).as_integer_ratio(), x.as_integer_ratio(); n, m = a * d, b * c; k = 130 + max(0, m.bit_length() - n.bit_length()); one = 1 << k; t = (n << k) // m
    for _ in range(4): t = (t << k) // (one + math.isqrt((one << k) + t * t))
    q = t * t >> k; s = 0; p = t; j = 1
    while p: s += -(p // j) if j & 2 else p // j; p = p * q >> k; j += 2
    v = 16 * s / one
    if last: v = struct.unpack('<d', struct.pack('<q', struct.unpack('<q', struct.pack('<d', v))[0] + last))[0]
    return math.copysign(v, y)
