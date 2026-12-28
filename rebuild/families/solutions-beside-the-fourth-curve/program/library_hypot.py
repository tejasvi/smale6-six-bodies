"""library_hypot.py: the function hypot of the GNU C Library 2.43, in the form for processors with a fused multiply-add, for the absolute value of a complex number given as a pair.
SPDX-License-Identifier: LGPL-2.1-or-later

Taken from the file  sysdeps/ieee754/dbl-64/e_hypot.c  (functions kernel and __hypot) of the GNU C Library, https://sourceware.org/glibc/ .
Changed: written in Python instead of C; the fused multiply-add is done with fractions; the cases of infinite, of huge and of tiny numbers are left out, they do not occur here.
This file alone stands under that licence; no other file of the folder contains steps of that library. The notice of the source:

   Euclidean distance function.  Double/Binary64 version.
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
"""
from fractions import Fraction
from math import sqrt
def fused(a, b, c): return float(Fraction(a) * Fraction(b) + Fraction(c))          # a * b + c with a single rounding
def cabs(a):
    """root of a sum of two squares, the largest part with a single rounding"""
    x, y = max(abs(a[0]), abs(a[1])), min(abs(a[0]), abs(a[1]))
    if y <= x * 2.0 ** -54: return x + y
    return sqrt(fused(y + y, x, (x - y) * (x - y))) if y + y >= x else sqrt(fused(x, x, y * y))
