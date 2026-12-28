"""hypot.py: sqrt(x^2 + y^2) of two floats in the steps of the GNU C Library

SPDX-License-Identifier: LGPL-2.1-or-later   (its text: LICENSE_LGPL-2.1.txt beside this file)
Taken from: GNU C Library 2.42, sysdeps/ieee754/dbl-64/e_hypot.c, the function kernel in its form with a fused multiply-add, and __hypot.
Changed: written in Python; the branches for infinite, undefined, very large and very small numbers are left out, such numbers do not occur here.

The notice of that file:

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
   hypot(a,b)' by Carlos F. Borges [1] usingthe MyHypot3 with the following
   changes:

   - Handle qNaN and sNaN.
   - Tune the 'widely varying operands' to avoid spurious underflow
     due the multiplication and fix the return value for upwards
     rounding mode.
   - Handle required underflow exception for subnormal results.

   The expected ULP is ~0.792 or ~0.948 if FMA is used.  For FMA, the
   correction is not used and the error of sqrt (x^2 + y^2) is below 1 ULP
   if x^2 + y^2 is computed with less than 0.707 ULP error.  If |x| >= |2y|,
   fma (x, x, y^2) has ~0.625 ULP.  If |x| < |2y|, fma (|2x|, |y|, (x - y)^2)
   has ~0.625 ULP.

   [1] https://arxiv.org/pdf/1904.09481.pdf
"""
from math import sqrt
from fused import fma
def hyp(x, y):
    """sqrt(x^2 + y^2) by the formula with which the accepted leaves were made (error below one unit in the last place)"""
    x, y = abs(x), abs(y); a, b = (y, x) if x < y else (x, y)
    if b <= a * 2. ** -54: return a + b
    s = b + b; d = a - b; return sqrt(fma(s, a, d * d)) if s >= a else sqrt(fma(a, a, b * b))
