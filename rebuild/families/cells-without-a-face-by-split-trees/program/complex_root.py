# The length of a complex number is formed after C. F. Borges, An Improved Algorithm for hypot(a,b), arXiv:1904.09481 (2019), as the GNU C Library does it.
"""complex_root.py: root, size and quotient of complex numbers, written out, so that every machine gives the same last digits.

cmath.sqrt and abs of python call hypot of the C library, and that function has two forms (from_glibc.py).  ROOT_FORM=fma is the form with fused operations
(the default), ROOT_FORM=plain the one without.  csqrt follows the steps of cmath.sqrt, quot those of python's own division (on some processors the compiler
of python fuses them).

The steps of csqrt and quot are those of CPython 3.14 (Modules/cmathmodule.c and Objects/complexobject.c): Copyright (c) 2001-2025 Python Software
Foundation, PSF-2.0; the licence text stands in THIRD_PARTY of this release."""
import math
from from_glibc import hyp


def size(z):
    return hyp(z.real, z.imag)


def csqrt(z):
    if z.real == 0. and z.imag == 0.:
        return complex(0., z.imag)
    a, b = abs(z.real) / 8.0, abs(z.imag)
    s = 2.0 * math.sqrt(a + hyp(a, b / 8.0))
    d = b / (2.0 * s)
    return complex(s, math.copysign(d, z.imag)) if z.real >= 0. else complex(d, math.copysign(s, z.imag))


def quot(a, b):
    if abs(b.real) >= abs(b.imag):
        r = b.imag / b.real
        d = b.real + b.imag * r
        return complex((a.real + a.imag * r) / d, (a.imag - a.real * r) / d)
    r = b.real / b.imag
    d = b.real * r + b.imag
    return complex((a.real * r + a.imag) / d, (a.imag * r - a.real) / d)
