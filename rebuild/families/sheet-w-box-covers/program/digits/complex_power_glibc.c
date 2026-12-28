/* complex_power_glibc.c: a complex number to a complex power, in double precision, with the last digits of the GNU C Library 2.43 on a processor with fused multiply-add
   (numpy takes the function cpow from the C library, and other versions of the library give other last digits).
   Taken from the GNU C Library, release 2.42 (https://sourceware.org/git/glibc.git): math/s_cpow_template.c, math/s_clog_template.c, math/s_cexp_template.c and
   sysdeps/ieee754/dbl-64/x2y2m1.c.   SPDX-License-Identifier: LGPL-2.1-or-later

   Compute complex natural logarithm.                       Copyright (C) 1997-2025 Free Software Foundation, Inc.
   Return value of complex exponential function.            Copyright (C) 1997-2025 Free Software Foundation, Inc.
   Compute x^2 + y^2 - 1, without large cancellation error. Copyright (C) 2012-2025 Free Software Foundation, Inc.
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

   Changed (2026-12-27, for this release): the three functions put together into cpow, for finite numbers whose power neither overflows nor underflows; the products of the
   logarithm written with fma where the compiler fuses them in the library's variant for processors with fused multiply-add; sorting written out; the length by hypot, which
   same_digits.c beside this file provides.
   The text of the license lies in the file LGPL-2.1.txt of the release. */
#pragma GCC visibility push(default)      /* leanc hides all names unless a file says otherwise */
double hypot(double, double), log(double), log1p(double), atan2(double, double), exp(double), sin(double), cos(double);
#define FMA __builtin_fma
#define FABS __builtin_fabs
#define EPSILON 0x1p-52

static void sort(double *v, int n) {
  for (int i = 1; i < n; i++) for (int j = i; j > 0 && FABS(v[j - 1]) > FABS(v[j]); j--) { double t = v[j]; v[j] = v[j - 1]; v[j - 1] = t; }
}

/* x^2 + y^2 - 1, computed without large cancellation error; 1 > x >= y >= epsilon / 2 and x^2 + y^2 >= 0.5 */
static double x2y2m1(double x, double y) {
  double v[5] = {FMA(x, x, -(x * x)), x * x, FMA(y, y, -(y * y)), y * y, -1.0};
  sort(v, 5);
  for (int i = 0; i <= 3; i++) {     /* so that each element has absolute value at most equal to the last set bit of the next nonzero element */
    double a = v[i + 1], b = v[i], h = a + b;
    v[i + 1] = h; v[i] = (a - h) + b;
    sort(v + i + 1, 4 - i);
  }
  return v[4] + v[3] + v[2] + v[1] + v[0];
}

double _Complex cpow(double _Complex x, double _Complex y) {
  double re = __real__ x, im = __imag__ x, absx = FABS(re), absy = FABS(im), l, phi, u, w, e;
  if (absx < absy) { double t = absx; absx = absy; absy = t; }
  if (absx == 1) l = log1p(absy * absy) / 2;
  else if (absx > 1 && absx < 2 && absy < 1) {
    double d2m1 = (absx - 1) * (absx + 1);
    if (absy >= EPSILON) d2m1 = FMA(absy, absy, d2m1);
    l = log1p(d2m1) / 2;
  }
  else if (absx < 1 && absx >= 0.5 && absy < EPSILON / 2) l = log1p((absx - 1) * (absx + 1)) / 2;
  else if (absx < 1 && absx >= 0.5 && absx * absx + absy * absy >= 0.5) l = log1p(x2y2m1(absx, absy)) / 2;
  else l = log(hypot(absx, absy));
  phi = atan2(im, re);
  u = __real__ y * l - __imag__ y * phi; w = __real__ y * phi + __imag__ y * l; e = exp(u);
  if (FABS(w) > 0x1p-1022) return __builtin_complex(e * cos(w), e * sin(w));
  return __builtin_complex(e, e * w);
}
