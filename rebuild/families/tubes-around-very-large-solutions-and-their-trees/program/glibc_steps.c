/* glibc_steps.c: the length and the logarithm of a complex number, with the last digits of the GNU C Library 2.43 as it is built for processors with fused operations.
 *
 * SPDX-License-Identifier: LGPL-2.1-or-later
 *
 * The steps are those of three files of the GNU C Library 2.43:
 *   sysdeps/ieee754/dbl-64/e_hypot.c   Euclidean distance function.  Double/Binary64 version.
 *                                      Copyright (C) 2021-2026 Free Software Foundation, Inc.
 *   math/s_clog_template.c             Compute complex natural logarithm.
 *                                      Copyright (C) 1997-2026 Free Software Foundation, Inc.
 *   sysdeps/ieee754/dbl-64/x2y2m1.c    Compute x^2 + y^2 - 1, without large cancellation error.
 *                                      Copyright (C) 2012-2026 Free Software Foundation, Inc.
 * These files are part of the GNU C Library.
 *
 * The GNU C Library is free software; you can redistribute it and/or modify it under the terms of the GNU Lesser General Public License as published by the Free Software Foundation;
 * either version 2.1 of the License, or (at your option) any later version.
 * The GNU C Library is distributed in the hope that it will be useful, but WITHOUT ANY WARRANTY; without even the implied warranty of MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.
 * See the GNU Lesser General Public License for more details.  You should have received a copy of the GNU Lesser General Public License along with the GNU C Library; if not, see
 * <https://www.gnu.org/licenses/>.
 *
 * What was changed here (2026): the parts that are needed were written together in one short file under other names; the fused steps are written out with fma, so that the result does not depend
 * on the compiler; infinite and undefined numbers, underflow and very large numbers in the logarithm are not treated.  This file is under the same licence.
 *
 * Why it is here: later and earlier versions of the library end on other last digits in these two functions.  Compile with -ffp-contract=off. */
#include <complex.h>
#include <float.h>
#include <math.h>
#include <stdlib.h>
static double fused_root(double a, double b) { double s = b + b, d = a - b; return s >= a ? sqrt(fma(s, a, d * d)) : sqrt(fma(a, a, b * b)); }
double length2(double x, double y) {
  x = fabs(x); y = fabs(y); double a = x < y ? y : x, b = x < y ? x : y;
  if (a > 0x1p+511) return b <= a * 0x1p-54 ? a + b : fused_root(a * 0x1p-600, b * 0x1p-600) / 0x1p-600;
  if (b < 0x1p-459) return a >= b / 0x1p-54 ? a + b : fused_root(a / 0x1p-600, b / 0x1p-600) * 0x1p-600;
  return b <= a * 0x1p-54 ? a + b : fused_root(a, b); }
double length(double complex z) { return length2(creal(z), cimag(z)); }
static int by_size(const void *p, const void *q) { double a = fabs(*(const double *)p), b = fabs(*(const double *)q); return a < b ? -1 : a > b; }
static double length2_minus_1(double x, double y) {
  double v[5] = {fma(x, x, -(x * x)), x * x, fma(y, y, -(y * y)), y * y, -1}; qsort(v, 5, sizeof(double), by_size);
  for (int i = 0; i <= 3; i++) { double s = v[i + 1] + v[i], e = (v[i + 1] - s) + v[i]; v[i + 1] = s; v[i] = e; qsort(v + i + 1, 4 - i, sizeof(double), by_size); }
  return v[4] + v[3] + v[2] + v[1] + v[0]; }
double complex logarithm(double complex z) {
  double x = fabs(creal(z)), y = fabs(cimag(z)), r; if (x < y) { double t = x; x = y; y = t; }
  if (x == 1) r = log1p(y * y) / 2;
  else if (x > 1 && x < 2 && y < 1) { double d = (x - 1) * (x + 1); if (y >= DBL_EPSILON) d = fma(y, y, d); r = log1p(d) / 2; }
  else if (x < 1 && x >= .5 && y < DBL_EPSILON / 2) r = log1p((x - 1) * (x + 1)) / 2;
  else if (x < 1 && x >= .5 && x * x + y * y >= .5) r = log1p(length2_minus_1(x, y)) / 2;
  else r = log(length2(x, y));
  return CMPLX(r, atan2(cimag(z), creal(z))); }
