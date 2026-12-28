"""same_digits.py: length and square root of a complex number with the last digits that the GNU C Library 2.43 gives.
The length: C. F. Borges, An Improved Algorithm for hypot(a,b), arXiv:1904.09481 (2019), one fused multiplication and addition below the root.
Other C libraries give another last digit here, and the last digits of the start values hang on it. The numbers of this folder are far from the limits of the exponent."""
import math
from fractions import Fraction
fma = getattr(math, 'fma', None) or (lambda x, y, z: float(Fraction(x) * Fraction(y) + Fraction(z)))


def length(z):
    z = complex(z)
    a, b = max(abs(z.real), abs(z.imag)), min(abs(z.real), abs(z.imag))
    if b <= a * 2.0 ** -54:
        return a + b
    s, d = b + b, a - b
    return math.sqrt(fma(s, a, d * d)) if s >= a else math.sqrt(fma(a, a, b * b))


def root(z):
    z = complex(z)
    x, y = z.real, z.imag
    if y == 0:
        return complex(0.0, math.copysign(math.sqrt(-x), y)) if x < 0 else complex(math.sqrt(x), y)
    if x == 0:
        r = math.sqrt(0.5 * abs(y))
        return complex(r, math.copysign(r, y))
    if x > 0:
        r = math.sqrt(0.5 * (length(z) + x))
        return complex(r, 0.5 * (y / r))
    s = math.sqrt(0.5 * (length(z) - x))
    return complex(abs(0.5 * (y / s)), math.copysign(s, y))
