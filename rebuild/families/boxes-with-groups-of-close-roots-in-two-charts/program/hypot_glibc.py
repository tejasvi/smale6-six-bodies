"""hypot_glibc.py: the length of a complex number in double precision, with the last digit that the GNU C Library gives.  LGPL-2.1-or-later.

Written in Python after sysdeps/ieee754/dbl-64/e_hypot.c of the GNU C Library, version 2.41 (https://sourceware.org/glibc/), the branch without fused multiply-add.
Changed: only the way for ordinary numbers is here; the cases of infinite, very large and very small numbers are left out.  The correction is the one of
C. F. Borges, An improved algorithm for hypot(a, b), arXiv:1904.09481.  The notice of the original file:

   Euclidean distance function.  Double/Binary64 version.
   Copyright (C) 2021-2025 Free Software Foundation, Inc.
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
   <https://www.gnu.org/licenses/>."""
import math


def size(z):
    """|z| of an ordinary complex number"""
    a, b = abs(z.real), abs(z.imag)
    if a < b: a, b = b, a
    if b <= a * 2.0 ** -54: return a + b
    h = math.sqrt(a * a + b * b)
    if h <= 2.0 * b: d = h - b; p = a * (2.0 * d - a); q = (d - 2.0 * (a - b)) * d
    else: d = h - a; p = 2.0 * d * (a - 2.0 * b); q = (4.0 * d - b) * b + d * d
    return h - (p + q) / (2.0 * h)
