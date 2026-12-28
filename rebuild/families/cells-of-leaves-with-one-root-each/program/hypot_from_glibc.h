/* hypot_from_glibc.h: the length of a vector of two numbers, its operations one by one after the GNU C Library, version 2.43 (branches for
   finite numbers of ordinary size only).  The library function of the same name gives other last digits from one system to the next.

   SPDX-License-Identifier: LGPL-2.1-or-later

   Taken from
     sysdeps/ieee754/dbl-64/e_hypot.c   Euclidean distance function.  Double/Binary64 version.
                                        Copyright (C) 2021-2025 Free Software Foundation, Inc.
   which is part of the GNU C Library.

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

   What was changed (2026-12-27): the branches for infinities, not-a-number, very large and very small numbers are left out; the fused
   multiply-add is written where the library has it on processors that offer it; other names; written as one C++ function. */
#include <cmath>
static double hyp(double x, double y) {
    x = std::fabs(x); y = std::fabs(y); if (x < y) { double t = x; x = y; y = t; }
    if (y == 0 || y <= x * 0x1p-54) return x + y;
    if (2 * y >= x) { double d = x - y; return std::sqrt(std::fma(2 * y, x, d * d)); }
    return std::sqrt(std::fma(x, x, y * y));
}
