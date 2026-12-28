# The square root of a complex number is formed in the order of steps of the function cmath.sqrt of CPython (Modules/cmathmodule.c), written again here for single numbers:
# Copyright (c) 2001-2025 Python Software Foundation, PSF-2.0; the licence text stands in THIRD_PARTY of this release.
# The length of a complex number is formed after C. F. Borges, An Improved Algorithm for hypot(a,b), arXiv:1904.09481 (2019), as the GNU C Library does it.
"""The length of a complex number (abs, cmath.sqrt) is computed by some builds of Python with a fused multiply-add and by others without it; the last digit can differ. The texts were written with the fused form.
Here it is written out, so that every build gives the same digits. To be imported before the other modules."""
import builtins, cmath, math
_abs, _sqrt = builtins.abs, cmath.sqrt
if hasattr(math, 'fma'): _fma = math.fma
else:
    from fractions import Fraction as _F
    def _fma(x, y, z): return float(_F(x) * _F(y) + _F(z))
def length(a, b):
    if a < b: a, b = b, a
    if b <= a * 2.0 ** -54: return a + b
    t = b + b; u = a - b
    return math.sqrt(_fma(t, a, u * u)) if t >= a else math.sqrt(_fma(a, a, b * b))
def _in(a, b): return 1e-150 < a + b < 1e150
def abs(z):
    if type(z) is complex:
        a, b = _abs(z.real), _abs(z.imag)
        if _in(a, b): return length(a, b)
    return _abs(z)
def sqrt(z):
    z = complex(z); a, b = _abs(z.real), _abs(z.imag)
    if not _in(a, b): return _sqrt(z)
    a /= 8.0; s = 2.0 * math.sqrt(a + length(a, b / 8.0)); d = b / (2.0 * s)
    return complex(s, math.copysign(d, z.imag)) if z.real >= 0 else complex(d, math.copysign(s, z.imag))
builtins.abs, cmath.sqrt = abs, sqrt
