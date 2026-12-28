"""A power of a complex number, always with the same last digits.

Python forms it from the length of the number, which it takes from the C library, and the versions of the GNU C library do not agree in the last digit of a
length: 2.41 and 2.43 differ for one number in ten. The files of the proof were made with 2.43. Here the length is computed with one fused step out of a
published formula (C. F. Borges, An Improved Algorithm for hypot(a,b), arXiv:1904.09481, 2019), which gives the same digits; no code of a library stands here.
It matters for the start value of a cube root: from it come whole numbers at the leaves of the trees."""
import math

if hasattr(math, 'fma'):          # Python 3.13 and later
    fused = math.fma
else:
    from fractions import Fraction

    def fused(x, y, z):
        """x y + z, rounded once"""
        return float(Fraction(x) * Fraction(y) + Fraction(z))


def length(x, y):
    """the root of x^2 + y^2 for numbers of moderate size; where the smaller one, b, is more than half of a: a^2 + b^2 = 2ab + (a - b)^2"""
    b, a = sorted((abs(x), abs(y)))
    d = a - b
    return math.sqrt(fused(2 * b, a, d * d) if 2 * b >= a else fused(a, a, b * b))


def power(z, e):
    """z ** e for a real number e"""
    r, angle = length(z.real, z.imag) ** e, math.atan2(z.imag, z.real) * e
    return complex(r * math.cos(angle), r * math.sin(angle))
