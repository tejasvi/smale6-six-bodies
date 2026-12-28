"""cube_root_glibc.py: the cube root in double precision with the last digits of the GNU C Library 2.43 on a processor with fused multiply-add, for arrays.
SPDX-License-Identifier: LGPL-2.1-or-later

Taken from the GNU C Library 2.43 (https://sourceware.org/git/glibc.git), sysdeps/ieee754/dbl-64/s_cbrt.c   Compute cubic root of double value.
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

What was changed (2026-12-27, for this release): written in Python for numpy arrays; the steps of the polynomial with a fused multiply-add (fma of same_digits.py), as the compiler fuses
them in the library's variant for x86-64-v3. This file stands under the same licence; its text lies in the file LGPL-2.1.txt of the release."""
import numpy as np

_T, _S = 1.2599210498948731648, 1.5874010519681994748                          # 2^(1/3), 2^(2/3)
_FACTOR = np.array([1.0 / _S, 1.0 / _T, 1.0, _T, _S])


def cube_root(x):
    from same_digits import fma
    x = np.asarray(x, float)
    with np.errstate(all='ignore'):
        m, e = np.frexp(np.abs(x))
        u = fma(-0.145263899385486377, m, 0.784932344976639262)
        for c, s in ((1.83469277483613086, -1), (2.44693122563534430, -1), (2.11499494167371287, -1), (1.50819193781584896, -1), (0.354895765043919860, 1)):
            u = fma(s * u, m, c)
        t = u * u * u
        q = np.sign(e) * (np.abs(e) // 3)                                       # e / 3 cut towards 0, as in C
        y = u * (t + 2.0 * m) / (2.0 * t + m) * _FACTOR[2 + e - 3 * q]
        y = np.copysign(np.ldexp(y, q), x)
    return np.where(np.isfinite(x) & (x != 0), y, x + x)[()]
