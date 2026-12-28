"""hypot_glibc.py: the size of a complex number with the last digit that the GNU C Library gives.  LGPL-2.1-or-later

Python and numpy take this number from the C library of the computer, and the libraries differ now and then in its last digit; the
first weights of a tile (part 4 of sheets.py) keep that digit.

Taken from the GNU C Library, release 2.41 (https://sourceware.org/glibc/), file sysdeps/ieee754/dbl-64/e_hypot.c, function `kernel`
and the common case of `__hypot`. The notice of that file:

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
   <https://www.gnu.org/licenses/>.

   The implementation uses a correction based on 'An Improved Algorithm for
   hypot(a,b)' by Carlos F. Borges, https://arxiv.org/pdf/1904.09481.pdf

This file stands under the same licence, LGPL-2.1-or-later (LICENCE-LGPL-2.1.txt beside it). What was changed: written in Python in
place of C; only ordinary numbers, neither infinite nor very large nor very small; of the two ways of the original the one with fused
steps, which release 2.43 takes on processors that have them.
"""
import math

from linear import fma


def modulus(z):
    """|z| of an ordinary complex number"""
    a, b = abs(float(z.real)), abs(float(z.imag))
    if a < b: a, b = b, a
    if b <= a * 2.0 ** -54: return a + b
    s, d = b + b, a - b
    return math.sqrt(fma(s, a, d * d) if s >= a else fma(a, a, b * b))
