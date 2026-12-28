/* cube_root_glibc.c: the cube root in double precision with the last digits of the GNU C Library 2.43 on a processor with fused multiply-add.
   Taken from sysdeps/ieee754/dbl-64/s_cbrt.c of the GNU C Library 2.43 (https://sourceware.org/git/glibc.git).   SPDX-License-Identifier: LGPL-2.1-or-later
   Copyright (C) 1997-2026 Free Software Foundation, Inc.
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

   Changed (2026-12-27, for this release): the steps of the polynomial written with fma(), as the compiler fuses them in the library's variant for x86-64-v3; with -DPLAIN_STEPS
   without fused steps, as in the variant for all x86-64 processors; the names of the library's inner functions replaced by those of the C standard;
   the two headers replaced by functions that the compiler has built in, so that Lean's compiler leanc will do, too.
   The text of the license lies in the file LGPL-2.1.txt of the release. */
#pragma GCC visibility push(default)      /* leanc hides all names unless a file says otherwise */
#define fma __builtin_fma
#define fabs __builtin_fabs
#define frexp __builtin_frexp
#define ldexp __builtin_ldexp
#define isfinite(x) __builtin_isfinite (x)

#define CBRT2 1.2599210498948731648		/* 2^(1/3) */
#define SQR_CBRT2 1.5874010519681994748		/* 2^(2/3) */

#ifdef PLAIN_STEPS
#define STEP(c, x, y) ((c) + (x) * (y))
#else
#define STEP(c, x, y) fma (x, y, c)
#endif

static const double factor[5] =
{
  1.0 / SQR_CBRT2,
  1.0 / CBRT2,
  1.0,
  CBRT2,
  SQR_CBRT2
};

double
cbrt (double x)
{
  double xm, ym, u, t2;
  int xe;

  /* If X is not finite or is null return it.  */
  if (!isfinite (x) || x == 0.0)
    return x + x;

  /* Reduce X.  XM now is an range 1.0 to 0.5.  */
  xm = frexp (fabs (x), &xe);

  u = STEP (0.784932344976639262, -0.145263899385486377, xm);
  u = STEP (1.83469277483613086, -u, xm);
  u = STEP (2.44693122563534430, -u, xm);
  u = STEP (2.11499494167371287, -u, xm);
  u = STEP (1.50819193781584896, -u, xm);
  u = STEP (0.354895765043919860, u, xm);

  t2 = u * u * u;

  ym = u * (t2 + 2.0 * xm) / (2.0 * t2 + xm) * factor[2 + xe % 3];

  return ldexp (x > 0.0 ? ym : -ym, xe / 3);
}
