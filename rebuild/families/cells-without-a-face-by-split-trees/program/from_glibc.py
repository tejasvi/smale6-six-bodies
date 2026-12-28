"""from_glibc.py: the length sqrt(x^2 + y^2) of two floats in the steps of the GNU C Library, in both of its forms.

SPDX-License-Identifier: LGPL-2.1-or-later   (its text stands in THIRD_PARTY of this release)

Taken from the GNU C Library 2.43
  sysdeps/ieee754/dbl-64/e_hypot.c   Euclidean distance function.  Double/Binary64 version.
                                     Copyright (C) 2021-2026 Free Software Foundation, Inc.
This file is part of the GNU C Library.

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

What was changed (2026-12-27): written in Python under another name; both forms of the function kernel, with and without a fused multiply-add, chosen by
ROOT_FORM; the branches for infinite, undefined, very large and very small numbers are left out, such numbers do not occur here.  This file stands under the
same licence.

Why it is here: the library takes the one or the other form (measured on x86-64: glibc 2.41 works without fused operations, glibc 2.43 with them), and one
value in eight has another last digit.  All published numbers were computed with the fused form."""
import math
import os

FORM = os.environ.get('ROOT_FORM', 'fma')
if hasattr(math, 'fma'):
    fma = math.fma
else:
    from fractions import Fraction

    def fma(a, b, c):
        return float(Fraction(a) * Fraction(b) + Fraction(c))


def hyp(a, b):
    a, b = abs(a), abs(b)
    if a < b:
        a, b = b, a
    if b <= a * 2.0 ** -54:
        return a + b
    if FORM == 'fma':
        t, u = b + b, a - b
        return math.sqrt(fma(t, a, u * u)) if t >= a else math.sqrt(fma(a, a, b * b))
    h = math.sqrt(a * a + b * b)
    if h <= 2.0 * b:
        d = h - b
        s, t = a * (2.0 * d - a), (d - 2.0 * (a - b)) * d
    else:
        d = h - a
        s, t = 2.0 * d * (a - 2.0 * b), (4.0 * d - b) * b + d * d
    return h - (s + t) / (2.0 * h)
