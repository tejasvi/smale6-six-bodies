/* library.c: hypot, cabs and clog of double numbers with fixed last digits.
 *
 * SPDX-License-Identifier: LGPL-2.1-or-later
 *
 * The steps are those of three files of the GNU C Library:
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
 * What was changed here (2026): the parts that are needed were written together in one short file; error codes and flags are left out; the two forms that differ in the last digit stand side by side:
 * without fused operations (as ordinary builds of the library have them) and, with -DFMA_LIBRARY, with the fused steps written out (as builds for processors with fused multiply-add have them).  This file is under the same licence.
 *
 * Why it is here: with it the programs of this folder give the same numbers under every C library.  Compile with -ffp-contract=off. */
#include <complex.h>
#include <float.h>
#include <math.h>
#include <stdlib.h>
static double root(double a, double b) {      /* sqrt(a^2 + b^2), a >= b > 0, no overflow */
#ifdef FMA_LIBRARY
  double s = b + b, d = a - b; return s >= a ? sqrt(__builtin_fma(s, a, d * d)) : sqrt(__builtin_fma(a, a, b * b));
#else
  double h = sqrt(a * a + b * b), t, u, d;
  if (h <= 2.0 * b) { d = h - b; t = a * (2.0 * d - a); u = (d - 2.0 * (a - b)) * d; }
  else { d = h - a; t = 2.0 * d * (a - 2.0 * b); u = (4.0 * d - b) * b + d * d; }
  return h - (t + u) / (2.0 * h);
#endif
}
double hypot(double x, double y) {
  if (!isfinite(x) || !isfinite(y)) return isinf(x) || isinf(y) ? INFINITY : x + y;
  x = fabs(x); y = fabs(y); double a = x < y ? y : x, b = x < y ? x : y;
  if (a > 0x1p+511) return b <= a * 0x1p-54 ? a + b : root(a * 0x1p-600, b * 0x1p-600) / 0x1p-600;
  if (b < 0x1p-459) return a >= b / 0x1p-54 ? a + b : root(a / 0x1p-600, b / 0x1p-600) * 0x1p-600;
  return b <= a * 0x1p-54 ? a + b : root(a, b); }
double cabs(double complex z) { return hypot(creal(z), cimag(z)); }
static int smaller(const void *p, const void *q) { double a = fabs(*(const double *)p), b = fabs(*(const double *)q); return a < b ? -1 : a > b; }
static double squares_minus_one(double x, double y) {      /* x^2 + y^2 - 1 without cancellation, 1 > x >= y */
  double v[5]; v[1] = x * x; v[0] = __builtin_fma(x, x, -v[1]); v[3] = y * y; v[2] = __builtin_fma(y, y, -v[3]); v[4] = -1.0; qsort(v, 5, sizeof(double), smaller);
  for (int i = 0; i <= 3; i++) { double h = v[i + 1] + v[i], l = (v[i + 1] - h) + v[i]; v[i + 1] = h; v[i] = l; qsort(v + i + 1, 4 - i, sizeof(double), smaller); }
  return v[4] + v[3] + v[2] + v[1] + v[0]; }
double complex clog(double complex z) {
  double re = creal(z), im = cimag(z); if (!isfinite(re) || !isfinite(im) || (re == 0 && im == 0)) return CMPLX(log(hypot(re, im)), atan2(im, re));
  double x = fabs(re), y = fabs(im), r; int scale = 0; if (x < y) { double t = x; x = y; y = t; }
  if (x > DBL_MAX / 2) { scale = -1; x = scalbn(x, scale); y = y >= DBL_MIN * 2 ? scalbn(y, scale) : 0; } else if (x < DBL_MIN && y < DBL_MIN) { scale = DBL_MANT_DIG; x = scalbn(x, scale); y = scalbn(y, scale); }
  if (x == 1 && scale == 0) r = log1p(y * y) / 2;
  else if (x > 1 && x < 2 && y < 1 && scale == 0) { double d = (x - 1) * (x + 1);
#ifdef FMA_LIBRARY
    if (y >= DBL_EPSILON) d = __builtin_fma(y, y, d);
#else
    if (y >= DBL_EPSILON) d += y * y;
#endif
    r = log1p(d) / 2; }
  else if (x < 1 && x >= 0.5 && y < DBL_EPSILON / 2 && scale == 0) r = log1p((x - 1) * (x + 1)) / 2;
  else if (x < 1 && x >= 0.5 && scale == 0 && x * x + y * y >= 0.5) r = log1p(squares_minus_one(x, y)) / 2;
  else { double d = hypot(x, y); r = log(d) - scale * M_LN2; }
  return CMPLX(r, atan2(im, re)); }
