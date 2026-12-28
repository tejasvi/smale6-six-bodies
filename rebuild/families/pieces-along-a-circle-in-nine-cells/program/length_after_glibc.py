"""The length |x + y i| of a complex number, step by step as the GNU C Library up to release 2.41 computes it on x86-64: Python takes it from there for abs() of a complex number and for
cmath.sqrt, and later editions of the library take other steps, so that the last digit differs now and then.

Taken from the GNU C Library, release 2.41, file sysdeps/ieee754/dbl-64/e_hypot.c, function kernel and the common case of __hypot. The notice of that file:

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

This file is under the same licence: LGPL-2.1-or-later. What was changed: written in Python in place of C; only the common case (finite numbers, neither very large nor very small);
of the two ways that the original offers, the one without fused operations, which release 2.41 as built for x86-64 takes.
"""
import math


def length(x, y):
    x, y = abs(x), abs(y)
    a, b = (x, y) if x >= y else (y, x)
    if b <= a * 2.0 ** -54:
        return a + b
    h = math.sqrt(a * a + b * b)
    if h <= 2.0 * b:
        d = h - b
        t1 = a * (2.0 * d - a)
        t2 = (d - 2.0 * (a - b)) * d
    else:
        d = h - a
        t1 = 2.0 * d * (a - 2.0 * b)
        t2 = (4.0 * d - b) * b + d * d
    return h - (t1 + t2) / (2.0 * h)
