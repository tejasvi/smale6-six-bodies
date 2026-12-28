/* complex_from_glibc.h: modulus and logarithm of a complex number, their operations one by one after the GNU C Library, version 2.41
   (branches for finite numbers only).  The library functions of the same names give other last digits from one system to the next.

   SPDX-License-Identifier: LGPL-2.1-or-later

   Taken from
     sysdeps/ieee754/dbl-64/e_hypot.c   Euclidean distance function.  Double/Binary64 version.
                                        Copyright (C) 2021-2025 Free Software Foundation, Inc.
     sysdeps/ieee754/dbl-64/x2y2m1.c    Compute x^2 + y^2 - 1, without large cancellation error.
                                        Copyright (C) 2012-2025 Free Software Foundation, Inc.
     math/s_clog_template.c             Compute complex natural logarithm.
                                        Copyright (C) 1997-2025 Free Software Foundation, Inc.
   which are part of the GNU C Library.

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

   What was changed (2026-12-27): the branches for zeros, infinities, not-a-number and underflow are left out; the fused multiply-add is
   written where the library has it on processors that offer it; the sorting of the five parts is written out; other names; three files in
   one.  This file stands under the same licence. */
static inline double hyp0(double ax, double ay) { double t1 = ay + ay, t2 = ax - ay; return t1 >= ax ? sqrt(fma(t1, ax, t2 * t2)) : sqrt(fma(ax, ax, ay * ay)); }
static double modulus(cplx z) {
  double x = fabs(creal(z)), y = fabs(cimag(z)), ax = x < y ? y : x, ay = x < y ? x : y;
  if (ax > 0x1p+511) { if (ay <= ax * 0x1p-54) return ax + ay; return hyp0(ax * 0x1p-600, ay * 0x1p-600) / 0x1p-600; }
  if (ay < 0x1p-459) { if (ax >= ay / 0x1p-54) return ax + ay; return hyp0(ax / 0x1p-600, ay / 0x1p-600) * 0x1p-600; }
  if (ay <= ax * 0x1p-54) return ax + ay;
  return hyp0(ax, ay); }
static void by_size(double *v, int n) { for (int i = 1; i < n; i++) { double t = v[i]; int j = i; while (j > 0 && fabs(v[j - 1]) > fabs(t)) { v[j] = v[j - 1]; j--; } v[j] = t; } }
static double squares_less_1(double x, double y) {   /* x^2 + y^2 - 1 in five exact parts, added from the smallest */
  double v[5]; v[1] = x * x; v[0] = fma(x, x, -v[1]); v[3] = y * y; v[2] = fma(y, y, -v[3]); v[4] = -1; by_size(v, 5);
  for (int i = 0; i <= 3; i++) { double a = v[i + 1], b = v[i]; v[i + 1] = a + b; v[i] = (a - v[i + 1]) + b; by_size(v + i + 1, 4 - i); }
  return v[4] + v[3] + v[2] + v[1] + v[0]; }
static cplx logarithm(cplx z) {
  double x = fabs(creal(z)), y = fabs(cimag(z)), a = x < y ? y : x, b = x < y ? x : y, re;
  if (a == 1) re = log1p(b * b) / 2;
  else if (a > 1 && a < 2 && b < 1) { double d = (a - 1) * (a + 1); if (b >= 0x1p-52) d = fma(b, b, d); re = log1p(d) / 2; }
  else if (a < 1 && a >= .5 && b < 0x1p-53) re = log1p((a - 1) * (a + 1)) / 2;
  else if (a < 1 && a >= .5 && fma(a, a, b * b) >= .5) re = log1p(squares_less_1(a, b)) / 2;
  else re = log(modulus(z));
  return CMPLX(re, atan2(cimag(z), creal(z))); }
