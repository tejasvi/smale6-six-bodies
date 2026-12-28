# The quotient or the power of a complex number is formed in the order of steps of CPython (Objects/complexobject.c), written again here for single numbers:
# Copyright (c) 2001-2025 Python Software Foundation, PSF-2.0; the licence text stands in THIRD_PARTY of this release.
"""plain.py: the square root of an ordinary complex number, written out as Python 3.13 computes it (|z|, the angle, half of it); |z| itself stands in hypot_glibc.py.  Python's own abs(z) and z ** .5 give other last digits under other versions of Python and of the C library."""
import math, os
from hypot_glibc import size, size_fused
if os.environ.get("XYD_FUSED") == "1": size = size_fused      # some boxes were made with a newer C library (word fused=1 in data/settings.tsv)


def root(z):
    """z ** .5"""
    n = size(z) ** .5; a = math.atan2(z.imag, z.real) * .5
    return complex(n * math.cos(a), n * math.sin(a))
