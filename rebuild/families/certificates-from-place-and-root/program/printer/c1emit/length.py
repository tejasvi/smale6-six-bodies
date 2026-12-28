# SPDX-License-Identifier: LGPL-2.1-or-later
#
# Euclidean distance function.  Double/Binary64 version.
# Copyright (C) 2021-2025 Free Software Foundation, Inc.
# This file is part of the GNU C Library.
#
# The GNU C Library is free software; you can redistribute it and/or
# modify it under the terms of the GNU Lesser General Public
# License as published by the Free Software Foundation; either
# version 2.1 of the License, or (at your option) any later version.
#
# The GNU C Library is distributed in the hope that it will be useful,
# but WITHOUT ANY WARRANTY; without even the implied warranty of
# MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the GNU
# Lesser General Public License for more details.
#
# You should have received a copy of the GNU Lesser General Public
# License along with the GNU C Library; if not, see
# <https://www.gnu.org/licenses/>.
#
# Taken from the file sysdeps/ieee754/dbl-64/e_hypot.c of the GNU C Library 2.41 (the licence itself: LICENSE.LGPL-2.1 beside this file). The implementation there uses a correction
# based on "An Improved Algorithm for hypot(a,b)" by Carlos F. Borges, https://arxiv.org/pdf/1904.09481.pdf
#
# Changed: the function kernel is written out in Python, once for each of its two branches, without and with a fused multiply-add, so that either can be chosen on every machine. The
# scaling of huge and tiny numbers is left out: complex_functions.py calls these functions for numbers between 1e-150 and 1e150 only.
import math

def plain(a, b):
    """the length of a + ib, a and b not negative, as a C library without fused multiply-add computes it"""
    if a < b: a, b = b, a
    if b <= a * 2.0 ** -54: return a + b
    h = math.sqrt(a * a + b * b)
    if h <= 2.0 * b: d = h - b; p = a * (2.0 * d - a); q = (d - 2.0 * (a - b)) * d
    else: d = h - a; p = 2.0 * d * (a - 2.0 * b); q = (4.0 * d - b) * b + d * d
    return h - (p + q) / (2.0 * h)

if hasattr(math, 'fma'): fma = math.fma
else:
    from fractions import Fraction
    def fma(x, y, z): return float(Fraction(x) * Fraction(y) + Fraction(z))

def fused(a, b):
    """the same with a fused multiply-add"""
    if a < b: a, b = b, a
    if b <= a * 2.0 ** -54: return a + b
    t = b + b; u = a - b; return math.sqrt(fma(t, a, u * u)) if t >= a else math.sqrt(fma(a, a, b * b))
