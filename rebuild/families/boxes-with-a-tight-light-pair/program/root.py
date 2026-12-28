"""inverse, product, absolute value and square root of complex numbers in plain steps

The files were made with a Python whose C library rounds hypot once (a fused step); other versions of the library give another last digit for some numbers.  Here every step
is an operation of ordinary double precision or is rounded once from fractions, so the digits are the same with every Python on every machine.

length: the published formulas of C. F. Borges, An improved algorithm for hypot(a, b), arXiv 1904.09481 (the GNU C Library 2.43 forms hypot so); own lines.
root, inverse, times: the order of the steps of cmath.sqrt and of the complex arithmetic of Python 3.14, Copyright (c) 2001 Python Software Foundation, PSF-2.0;
own lines; the licence text stands once in the release."""
import math
from fractions import Fraction


def fused(a, b, c):
    """a * b + c, rounded once"""
    return float(Fraction(a) * Fraction(b) + Fraction(c))


def length(a, b):
    """sqrt(a^2 + b^2) for a, b >= 0"""
    if a < b: a, b = b, a
    if b <= a * 2.0 ** -54: return a + b
    t, u = b + b, a - b
    return math.sqrt(fused(t, a, u * u)) if t >= a else math.sqrt(fused(a, a, b * b))


def size(z):
    return length(abs(z.real), abs(z.imag))


def times(x, y):
    return complex(x.real * y.real - x.imag * y.imag, x.real * y.imag + x.imag * y.real)


def inverse(z):
    a, b = z.real, z.imag
    if abs(a) >= abs(b):
        q = b / a
        d = a + b * q
        return complex(1.0 / d, -q / d)
    q = a / b
    d = a * q + b
    return complex(q / d, -1.0 / d)


def root(z):
    """the square root with real part >= 0"""
    a, b = abs(z.real) / 8.0, abs(z.imag)
    s = 2.0 * math.sqrt(a + length(a, b / 8.0))
    d = b / (2.0 * s)
    return complex(s, math.copysign(d, z.imag)) if z.real >= 0 else complex(d, math.copysign(s, z.imag))
