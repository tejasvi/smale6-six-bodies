"""from_glibc.py: the length sqrt(x^2 + y^2) of two floats and the square root of a complex number, in the steps of the GNU C Library 2.43.

SPDX-License-Identifier: LGPL-2.1-or-later   (its text stands in THIRD_PARTY of this release)

Taken from the GNU C Library 2.43
  sysdeps/ieee754/dbl-64/e_hypot.c   Euclidean distance function.  Double/Binary64 version.
                                     Copyright (C) 2021-2026 Free Software Foundation, Inc.
  math/s_csqrt_template.c            Complex square root of a float type.
                                     Copyright (C) 1997-2026 Free Software Foundation, Inc.
These files are part of the GNU C Library.

The GNU C Library is free software; you can redistribute it and/or
modify it under the terms of the GNU Lesser General Public
License as published by the Free Software Foundation; either
version 2.1 of the License, or (at your option) any later version.

The GNU C Library is distributed in the hope that it will be useful,
but WITHOUT ANY WARRANTY; without even the implied warranty of
MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the GNU
Lesser General Public License for more details.

You should have received a copy of the GNU Lesser General Public
License along with the GNU C Library; if not, see
<https://www.gnu.org/licenses/>.

What was changed (2026-12-27): written in Python under other names; of the length only the form with a fused multiply-add (the function kernel); the
branches for infinite, undefined, very large and very small numbers are left out, such numbers do not occur here.  This file stands under the same licence.

Why it is here: the versions of the library differ in the last digit of these two functions, and the published numbers were computed with 2.43."""
import math

try:
    from math import fma                                          # Python 3.13 and later
except ImportError:
    from fractions import Fraction

    def fma(a, b, c):
        return float(Fraction(a) * Fraction(b) + Fraction(c))     # exact, then rounded once


def length(a, b):
    """hypot(a, b)"""
    a, b = abs(a), abs(b)
    if a < b:
        a, b = b, a
    if b <= a * 2.0 ** -54:
        return a + b
    t, u = b + b, a - b
    return math.sqrt(fma(t, a, u * u)) if t >= a else math.sqrt(fma(a, a, b * b))


def root(x):
    """csqrt(x); x and the result are pairs"""
    a, b = x
    if b == 0.0:
        return (0.0, math.copysign(math.sqrt(-a), b)) if a < 0 else (math.sqrt(a) + 0.0, math.copysign(0.0, b))
    if a == 0.0:
        r = math.sqrt(0.5 * abs(b))
        return (r, math.copysign(r, b))
    d = length(a, b)
    if a > 0:
        r = math.sqrt(0.5 * (d + a))
        s = 0.5 * (b / r)
    else:
        s = math.sqrt(0.5 * (d - a))
        r = abs(0.5 * (b / s))
    return (r, math.copysign(s, b))
