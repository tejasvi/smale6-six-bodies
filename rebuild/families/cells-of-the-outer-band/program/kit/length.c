/* Euclidean distance function.  Double/Binary64 version.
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
   <https://www.gnu.org/licenses/>.  */

/* length.c.  LGPL-2.1-or-later.
   TAKEN FROM the GNU C Library 2.43, sysdeps/ieee754/dbl-64/e_hypot.c (the notice above is the one of that file): the function kernel in its form for processors with a fused multiply-add, and the return
   value for two numbers of very different size.
   CHANGED: only numbers of ordinary size are treated (no scaling, no infinite numbers, no errno); the fused step is mad() of fused.h, the same on every processor; other names.
   WHY: the files were made with that version; older ones give another last digit now and then. */
#include "fused.h"
double length(double x, double y)
{
    const double p = fabs(x), q = fabs(y), a = p < q ? q : p, b = p < q ? p : q, d = a - b, s = b + b;
    if (b <= a * 0x1p-54) return a + b;
    return sqrt(s >= a ? mad(s, a, d * d) : mad(a, a, b * b));
}
