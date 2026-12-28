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
from math import sqrt, copysign
from fused import fused


def size(z):
    """sqrt(x^2 + y^2) for z = x + i y, the last digit as in the GNU C library 2.43"""
    x, y = abs(z.real), abs(z.imag)
    if x < y: x, y = y, x
    if y <= x * 2.0 ** -54: return x + y
    t = y + y; u = x - y; return sqrt(fused(t, x, u * u)) if t >= x else sqrt(fused(x, x, y * y))


def csqrt(z):
    """the square root of a complex number as the C library takes it"""
    x, y = z.real, z.imag
    if y == 0.0: return complex(0.0, copysign(sqrt(-x), y)) if x < 0.0 else complex(sqrt(x), y)
    if x == 0.0: r = sqrt(0.5 * abs(y)); return complex(r, copysign(r, y))
    d = size(z)
    if x > 0.0: r = sqrt(0.5 * (d + x)); s = 0.5 * (y / r)
    else: s = sqrt(0.5 * (d - x)); r = abs(0.5 * (y / s))
    return complex(r, copysign(s, y))
