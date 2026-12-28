"""from_glibc.py: the length sqrt(x^2 + y^2) of two doubles and the square root of a complex number, in the steps of the GNU C Library 2.43.

SPDX-License-Identifier: LGPL-2.1-or-later   (its text stands in THIRD_PARTY of this release)

Taken from the GNU C Library 2.43 (https://sourceware.org/git/glibc.git, tag glibc-2.43)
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

What was changed (2026-12-27): written in Python under other names; of hypot only the form with a fused multiply-add (the function kernel); the
branches for infinite, undefined, very large and very small numbers are left out, such numbers do not occur here.  This file stands under the same
licence.

Why it is here: older versions of the library work without fused operations, and one value in eight has another last digit."""
import math
from fused import fma


def length(x, y):
    """sqrt(x^2 + y^2), the last digit as in the GNU C library 2.43"""
    x, y = abs(x), abs(y)
    if x < y:
        x, y = y, x
    if y <= x * 2.0 ** -54:
        return x + y
    s, d = y + y, x - y
    return math.sqrt(fma(s, x, d * d)) if s >= x else math.sqrt(fma(x, x, y * y))


def root(x, y):
    """the square root of x + i y as the C library takes it (csqrt)"""
    if y == 0.0:
        return (0.0, math.copysign(math.sqrt(-x), y)) if x < 0 else (abs(math.sqrt(x)), math.copysign(0.0, y))
    if x == 0.0:
        r = math.sqrt(0.5 * abs(y))
        return r, math.copysign(r, y)
    d = length(x, y)
    if x > 0:
        r = math.sqrt(0.5 * (d + x))
        s = 0.5 * (y / r)
    else:
        s = math.sqrt(0.5 * (d - x))
        r = abs(0.5 * (y / s))
    return r, math.copysign(s, y)
