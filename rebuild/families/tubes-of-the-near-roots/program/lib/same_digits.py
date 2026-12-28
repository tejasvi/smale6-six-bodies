"""same_digits.py: the length of a complex number, always with the same last digit.

Python takes abs of a complex number from the C library, and the versions of the GNU C library do not agree in its last digit: 2.41 (Debian 13) and 2.43 differ
for one number in ten. The start values of this folder depend on it, because the step of a numerical derivative is taken from such a length. The files of
the proof were made with 2.43. Importing this module puts the function length() below in the place of abs for complex numbers; for everything else abs stays
Python's own.

For a >= b >= 0 the sum a^2 + b^2 is 2ab + (a - b)^2. Taking the root of the second form where 2b >= a and of the first form else, with one fused
multiply-add, keeps the error below one unit of the last place (C. F. Borges, An improved algorithm for hypot(a, b), arXiv 1904.09481)."""
import builtins
import math

_abs = builtins.abs
if hasattr(math, 'fma'):          # Python 3.13 and later
    _fma = math.fma
else:
    from fractions import Fraction

    def _fma(x, y, z):
        return float(Fraction(x) * Fraction(y) + Fraction(z))


def length(a, b):
    """sqrt(a^2 + b^2) for a, b >= 0, not very large and not very small"""
    if a < b:
        a, b = b, a
    if b <= a * 2.0 ** -54:
        return a + b
    t, u = b + b, a - b
    return math.sqrt(_fma(t, a, u * u)) if t >= a else math.sqrt(_fma(a, a, b * b))


def abs(z):
    if isinstance(z, complex):
        a, b = _abs(z.real), _abs(z.imag)
        if 1e-150 < a + b < 1e150:
            return type(a)(length(a, b))
    return _abs(z)


builtins.abs = abs
