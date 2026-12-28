/* same_digits.c: hypot, cabs and csqrt of double numbers in the steps of the GNU C Library 2.43, for C libraries that were built without fused multiply-add (tested with Debian's 2.41): one fused
   multiplication and addition below the root; the square root of a complex number goes through hypot.  write_text.py compiles this file when it is needed.

   SPDX-License-Identifier: LGPL-2.1-or-later   (its text stands in THIRD_PARTY of this release)

   Taken from the GNU C Library 2.43 (https://sourceware.org/git/glibc.git, tag glibc-2.43)
     sysdeps/ieee754/dbl-64/e_hypot.c   Euclidean distance function.  Double/Binary64 version.
                                        Copyright (C) 2021-2026 Free Software Foundation, Inc.
     math/s_csqrt_template.c            Complex square root of a float type.
                                        Copyright (C) 1997-2026 Free Software Foundation, Inc.
   These files are part of the GNU C Library.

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

   What was changed (2026-12-27): written shorter and for double numbers only; of hypot only the form with a fused multiply-add (the function kernel);
   error numbers (errno) and the exceptions for very small numbers are left out.  This file stands under the same licence. */
#include <math.h>
#include <float.h>
#include <complex.h>
static double kernel(double a, double b) { double s = b + b, d = a - b; return s >= a ? __builtin_sqrt(__builtin_fma(s, a, d * d)) : __builtin_sqrt(__builtin_fma(a, a, b * b)); }
double hypot(double x, double y) {
  if (!isfinite(x) || !isfinite(y)) return isinf(x) || isinf(y) ? INFINITY : x + y;
  x = fabs(x); y = fabs(y); double a = x < y ? y : x, b = x < y ? x : y;
  if (a > 0x1p+511) return b <= a * 0x1p-54 ? a + b : kernel(a * 0x1p-600, b * 0x1p-600) / 0x1p-600;
  if (b < 0x1p-459) return a >= b / 0x1p-54 ? a + b : kernel(a / 0x1p-600, b / 0x1p-600) * 0x1p-600;
  return b <= a * 0x1p-54 ? a + b : kernel(a, b); }
double cabs(double complex z) { return hypot(creal(z), cimag(z)); }
double complex csqrt(double complex z) {
  double re = creal(z), im = cimag(z), r, s;
  if (!isfinite(re) || !isfinite(im)) { if (isinf(im)) return CMPLX(INFINITY, im); if (isnan(re)) return CMPLX(NAN, NAN); if (re < 0) return isnan(im) ? CMPLX(NAN, copysign(INFINITY, im)) : CMPLX(0, copysign(INFINITY, im)); if (isinf(re)) return CMPLX(re, isnan(im) ? NAN : copysign(0, im)); return CMPLX(NAN, NAN); }
  if (im == 0) return re < 0 ? CMPLX(0, copysign(sqrt(-re), im)) : CMPLX(fabs(sqrt(re)), copysign(0, im));
  if (re == 0) { r = fabs(im) >= 2 * DBL_MIN ? sqrt(0.5 * fabs(im)) : 0.5 * sqrt(2 * fabs(im)); return CMPLX(r, copysign(r, im)); }
  int k = 0;
  if (fabs(re) > DBL_MAX / 4) { k = 1; re = scalbn(re, -2); im = scalbn(im, -2); }
  else if (fabs(im) > DBL_MAX / 4) { k = 1; re = fabs(re) >= 4 * DBL_MIN ? scalbn(re, -2) : 0; im = scalbn(im, -2); }
  else if (fabs(re) < 2 * DBL_MIN && fabs(im) < 2 * DBL_MIN) { k = -((DBL_MANT_DIG + 1) / 2); re = scalbn(re, -2 * k); im = scalbn(im, -2 * k); }
  double d = hypot(re, im);
  if (re > 0) { r = sqrt(0.5 * (d + re)); if (k == 1 && fabs(im) < 2) { s = im / r; r = scalbn(r, k); k = 0; } else s = 0.5 * (im / r); }
  else { s = sqrt(0.5 * (d - re)); if (k == 1 && fabs(im) < 2) { r = fabs(im / s); s = scalbn(s, k); k = 0; } else r = fabs(0.5 * (im / s)); }
  if (k) { r = scalbn(r, k); s = scalbn(s, k); }
  return CMPLX(r, copysign(s, im)); }
