"""from_python.py: the square root of a complex number, in the steps of Python's cmath.sqrt.

Taken from Python 3.14, Modules/cmathmodule.c, function cmath_sqrt_impl.
Copyright (c) 2001-2026 Python Software Foundation; All Rights Reserved.   Licence: PSF-2.0 (its text stands in THIRD_PARTY of this release)
What was changed (2026-12-27): written in Python; the length of the number comes from from_glibc.py and not from the reader's C library; the branches
for infinite, undefined and very small numbers are left out, such numbers do not occur here."""
from math import sqrt, copysign
from from_glibc import size


def square_root(z):
    """the square root with real part >= 0"""
    x, y = abs(z.real) / 8.0, abs(z.imag); s = 2.0 * sqrt(x + size(complex(x, y / 8.0))); d = y / (2.0 * s)
    return complex(s, copysign(d, z.imag)) if z.real >= 0.0 else complex(d, copysign(s, z.imag))
