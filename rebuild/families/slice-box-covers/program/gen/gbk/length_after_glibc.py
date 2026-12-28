"""The length |a + b i| of a complex number, step by step as the GNU C Library computes it: Python takes it from there for c ** (1/3), and other editions of the library take other
steps, so that the last digit differs now and then.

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
of the two ways that the original offers, the one without fused operations, which release 2.41 takes on every x86-64 processor.
"""
import math


def length(a, b):
    x, y = max(abs(a), abs(b)), min(abs(a), abs(b))
    if y <= x * 2.0 ** -54:
        return x + y
    h = math.sqrt(x * x + y * y)
    if h <= 2.0 * y:
        d = h - y
        t, u = x * (2.0 * d - x), (d - 2.0 * (x - y)) * d
    else:
        d = h - x
        t, u = 2.0 * d * (x - 2.0 * y), (4.0 * d - y) * y + d * d
    return h - (t + u) / (2.0 * h)
