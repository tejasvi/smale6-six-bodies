# NOTICES.  This file was written for these texts, but its operations stand in the order of two free libraries, so that the last digits are theirs:
# OpenBLAS 0.3 (https://github.com/OpenMathLib/OpenBLAS; lapack/getf2, lapack/getrf, kernel/generic/trsm_kernel, and the kernels Haswell and SkylakeX in kernel/x86_64) for products, elimination and linear systems.
# Changed: plain C for small matrices in place of assembler and of blocks for the cache.
# NumPy (https://github.com/numpy/numpy; numpy/_core/src/umath/loops_unary_complex.dispatch.c.src) for the absolute value of a complex number.  Changed: one number at a time, without the cases of infinite numbers.
# Their notices:
#
# Copyright 2009, 2010 The University of Texas at Austin.
# All rights reserved.
#
# Redistribution and use in source and binary forms, with or
# without modification, are permitted provided that the following
# conditions are met:
#
# 1. Redistributions of source code must retain the above
# copyright notice, this list of conditions and the following
# disclaimer.
#
# 2. Redistributions in binary form must reproduce the above
# copyright notice, this list of conditions and the following
# disclaimer in the documentation and/or other materials
# provided with the distribution.
#
# THIS  SOFTWARE IS PROVIDED  BY THE  UNIVERSITY OF  TEXAS AT
# AUSTIN  ``AS IS''  AND ANY  EXPRESS OR  IMPLIED WARRANTIES,
# INCLUDING, BUT  NOT LIMITED  TO, THE IMPLIED  WARRANTIES OF
# MERCHANTABILITY  AND FITNESS FOR  A PARTICULAR  PURPOSE ARE
# DISCLAIMED.  IN  NO EVENT SHALL THE UNIVERSITY  OF TEXAS AT
# AUSTIN OR CONTRIBUTORS BE  LIABLE FOR ANY DIRECT, INDIRECT,
# INCIDENTAL,  SPECIAL, EXEMPLARY,  OR  CONSEQUENTIAL DAMAGES
# (INCLUDING, BUT  NOT LIMITED TO,  PROCUREMENT OF SUBSTITUTE
# GOODS  OR  SERVICES; LOSS  OF  USE,  DATA,  OR PROFITS;  OR
# BUSINESS INTERRUPTION) HOWEVER CAUSED  AND ON ANY THEORY OF
# LIABILITY, WHETHER  IN CONTRACT, STRICT  LIABILITY, OR TORT
# (INCLUDING NEGLIGENCE OR OTHERWISE)  ARISING IN ANY WAY OUT
# OF  THE  USE OF  THIS  SOFTWARE,  EVEN  IF ADVISED  OF  THE
# POSSIBILITY OF SUCH DAMAGE.
#
# The views and conclusions contained in the software and
# documentation are those of the authors and should not be
# interpreted as representing official policies, either expressed
# or implied, of The University of Texas at Austin.
#
# Copyright (c) 2011-2014, The OpenBLAS Project
# All rights reserved.
#
# Redistribution and use in source and binary forms, with or without
# modification, are permitted provided that the following conditions are
# met:
#
#    1. Redistributions of source code must retain the above copyright
#       notice, this list of conditions and the following disclaimer.
#
#    2. Redistributions in binary form must reproduce the above copyright
#       notice, this list of conditions and the following disclaimer in
#       the documentation and/or other materials provided with the
#       distribution.
#    3. Neither the name of the OpenBLAS project nor the names of
#       its contributors may be used to endorse or promote products
#       derived from this software without specific prior written
#       permission.
#
# THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS"
# AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE
# IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE
# ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT OWNER OR CONTRIBUTORS BE
# LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL
# DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR
# SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER
# CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY,
# OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE
# USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
#
# Copyright (c) 2005-2025, NumPy Developers.
# All rights reserved.
#
# Redistribution and use in source and binary forms, with or without
# modification, are permitted provided that the following conditions are
# met:
#
#     * Redistributions of source code must retain the above copyright
#        notice, this list of conditions and the following disclaimer.
#
#     * Redistributions in binary form must reproduce the above
#        copyright notice, this list of conditions and the following
#        disclaimer in the documentation and/or other materials provided
#        with the distribution.
#
#     * Neither the name of the NumPy Developers nor the names of any
#        contributors may be used to endorse or promote products derived
#        from this software without specific prior written permission.
#
# THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS
# "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT
# LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR
# A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT
# OWNER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,
# SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT
# LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
# DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY
# THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
# (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
# OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
"""cones.py: seven tests for a box in the plane of two parameters, as trees of small boxes with their numbers.

The box is x2 in [xLo, xHi], t = x3 - x2 in [tLo, tHi]. For each of seven limit systems (the ways in which two or three of the seven unknowns can
run to infinity) an expression has to stay away from 0 over the box. On a small box the parts of it, inverses, square roots and cube roots of
known polynomials, are written as polynomials of order 2 or 3 in the two variables with an error e: found in double precision, rounded to whole
numbers over 2^80, and the error is proved by whole numbers alone, exactly as Lean repeats it. If a test fails, the box is halved.
Nothing is searched for and nothing is read: the numbers are a function of the box. Where the last digit of a double hangs on a library (the length
and the square root of a complex number, the roots of a polynomial, the product of a matrix and a column) its steps are written out."""
import cmath
import math
from fractions import Fraction as Fr

from from_glibc import length
from from_python import sqrt
from fused import fma
from quintic import roots, smith

SC = 1 << 80
HALF_SC = SC >> 1
SQRT3_HALF_FL = math.isqrt(3 << 158)
assert SQRT3_HALF_FL == 1046960471077192669696698


def fl(a: int, b: int) -> int:
    return a // b


def ce(a: int, b: int) -> int:
    return -((-a) // b)


def frac_to_i80(val) -> int:
    if isinstance(val, int):
        return val
    f = val if isinstance(val, Fr) else Fr(str(val))
    num = f.numerator * SC
    assert num % f.denominator == 0, f"Non-dyadic fraction: {f}"
    return num // f.denominator


def c_to_c80(z: complex):
    return (int(round(z.real * SC)), int(round(z.imag * SC)))


def c80_to_c(c) -> complex:
    return complex(c[0] / SC, c[1] / SC)

C80_ZERO = (0, 0)
C80_ONE = (SC, 0)
C80_I = (0, SC)
C80_NEGI = (0, -SC)

def c80_add(a, b): return (a[0] + b[0], a[1] + b[1])
def c80_sub(a, b): return (a[0] - b[0], a[1] - b[1])
def c80_neg(a): return (-a[0], -a[1])
def c80_scale(k, a): return (k * a[0], k * a[1])
def c80_mulI(a): return (-a[1], a[0])
def c80_norm1(a): return abs(a[0]) + abs(a[1])

def _mRe(x, y): return x[0] * y[0] - x[1] * y[1]
def _mIm(x, y): return x[0] * y[1] + x[1] * y[0]
def _mk(r, im): return (fl(r, SC), fl(im, SC))

def tm2_ofC(c, e=0): return (c, C80_ZERO, C80_ZERO, C80_ZERO, C80_ZERO, C80_ZERO, e)
TM2_ONE = tm2_ofC(C80_ONE, 0)
TM2_CI = tm2_ofC(C80_I, 0)
TM2_CNEGI = tm2_ofC(C80_NEGI, 0)
TM2_OMEGA1 = tm2_ofC((-HALF_SC, SQRT3_HALF_FL), 1)
TM2_OMEGA2 = tm2_ofC((-HALF_SC, -SQRT3_HALF_FL), 1)

def tm2_varU(c, hw): return ((c, 0), (hw, 0), C80_ZERO, C80_ZERO, C80_ZERO, C80_ZERO, 0)
def tm2_varV(c, hw): return ((c, 0), C80_ZERO, (hw, 0), C80_ZERO, C80_ZERO, C80_ZERO, 0)
def tm2_noErr(p): return (p[0], p[1], p[2], p[3], p[4], p[5], 0)
def tm2_rad1(p): return c80_norm1(p[1]) + c80_norm1(p[2])
def tm2_rad2(p): return c80_norm1(p[3]) + c80_norm1(p[4]) + c80_norm1(p[5])
def tm2_absUb(p): return c80_norm1(p[0]) + tm2_rad1(p) + tm2_rad2(p) + p[6]
def tm2_absLb(p): return max(abs(p[0][0]), abs(p[0][1])) - (tm2_rad1(p) + tm2_rad2(p) + p[6])
def tm2_add(p, q): return tuple(c80_add(p[i], q[i]) for i in range(6)) + (p[6] + q[6],)
def tm2_sub(p, q): return tuple(c80_sub(p[i], q[i]) for i in range(6)) + (p[6] + q[6],)
def tm2_neg(p): return tuple(c80_neg(p[i]) for i in range(6)) + (p[6],)
def tm2_mulI(p): return tuple(c80_mulI(p[i]) for i in range(6)) + (p[6],)
def tm2_scaleInt(k, p): return tuple(c80_scale(k, p[i]) for i in range(6)) + (abs(k) * p[6],)


def tm2_mul(p, q):
    c0 = _mk(_mRe(p[0], q[0]), _mIm(p[0], q[0]))
    c1 = _mk(_mRe(p[0], q[1]) + _mRe(p[1], q[0]), _mIm(p[0], q[1]) + _mIm(p[1], q[0]))
    c2 = _mk(_mRe(p[0], q[2]) + _mRe(p[2], q[0]), _mIm(p[0], q[2]) + _mIm(p[2], q[0]))
    c3 = _mk(_mRe(p[0], q[3]) + _mRe(p[3], q[0]) + _mRe(p[1], q[1]),
             _mIm(p[0], q[3]) + _mIm(p[3], q[0]) + _mIm(p[1], q[1]))
    c4 = _mk(_mRe(p[0], q[4]) + _mRe(p[4], q[0]) + _mRe(p[1], q[2]) + _mRe(p[2], q[1]),
             _mIm(p[0], q[4]) + _mIm(p[4], q[0]) + _mIm(p[1], q[2]) + _mIm(p[2], q[1]))
    c5 = _mk(_mRe(p[0], q[5]) + _mRe(p[5], q[0]) + _mRe(p[2], q[2]),
             _mIm(p[0], q[5]) + _mIm(p[5], q[0]) + _mIm(p[2], q[2]))
    r1p = tm2_rad1(p); r2p = tm2_rad2(p)
    r1q = tm2_rad1(q); r2q = tm2_rad2(q)
    rap = c80_norm1(p[0]) + r1p + r2p
    raq = c80_norm1(q[0]) + r1q + r2q
    errNum = r1p * r2q + r2p * (r1q + r2q) + rap * q[6] + raq * p[6] + p[6] * q[6]
    return (c0, c1, c2, c3, c4, c5, ce(errNum, SC) + 12)

def tm2_sq(p): return tm2_mul(p, p)
def tm2_cb(p): return tm2_mul(tm2_mul(p, p), p)
def tm2_checkNz(p): return tm2_absLb(p) > 0


def tm2_checkInv(x, y):
    lb = tm2_absLb(x)
    return y[6] >= 0 and lb > 0 and tm2_absUb(tm2_sub(TM2_ONE, tm2_mul(x, tm2_noErr(y)))) * SC <= y[6] * lb


def tm2_checkSqrt(x, s):
    s0 = tm2_noErr(s)
    lb = tm2_absLb(s0)
    return s[6] >= 0 and s[6] < lb and tm2_absUb(tm2_sub(x, tm2_sq(s0))) * SC <= s[6] * (2 * lb - s[6])


def tm2_checkCubeRoot(t, z):
    z0 = tm2_noErr(z)
    lb = tm2_absLb(z0)
    return z[6] >= 0 and lb > 0 and 4 * tm2_absUb(tm2_sub(t, tm2_cb(z0))) * SC * SC <= 3 * z[6] * lb * lb


def mk_inv2(x):
    lb = tm2_absLb(x)
    if lb <= 0: return None
    a = [c80_to_c(x[i]) for i in range(6)]
    if abs(a[0]) == 0.0: return None
    y0 = 1.0 / a[0]
    y1 = -y0 * y0 * a[1]; y2 = -y0 * y0 * a[2]
    y3 = -y0 * y0 * a[3] + y0**3 * a[1] * a[1]
    y4 = -y0 * y0 * a[4] + 2.0 * y0**3 * a[1] * a[2]
    y5 = -y0 * y0 * a[5] + y0**3 * a[2] * a[2]
    y_no = tuple(c_to_c80(v) for v in (y0, y1, y2, y3, y4, y5)) + (0,)
    res = tm2_absUb(tm2_sub(TM2_ONE, tm2_mul(x, y_no)))
    ye = ce(res * SC, lb) + 4
    y = y_no[:6] + (ye,)
    return y if tm2_checkInv(x, y) else None


def mk_sqrt2(x):
    a = [c80_to_c(x[i]) for i in range(6)]
    if abs(a[0]) == 0.0: return None
    s0 = sqrt(a[0])
    s1 = a[1] / (2.0 * s0); s2 = a[2] / (2.0 * s0)
    s3 = (a[3] - s1 * s1) / (2.0 * s0)
    s4 = (a[4] - 2.0 * s1 * s2) / (2.0 * s0)
    s5 = (a[5] - s2 * s2) / (2.0 * s0)
    s_no = tuple(c_to_c80(v) for v in (s0, s1, s2, s3, s4, s5)) + (0,)
    lb = tm2_absLb(s_no)
    if lb <= 0: return None
    res = tm2_absUb(tm2_sub(x, tm2_sq(s_no)))
    disc = lb * lb - res * SC
    if disc <= 0: return None
    se = lb - math.isqrt(disc) + 4
    if se >= lb: return None
    s = s_no[:6] + (se,)
    return s if tm2_checkSqrt(x, s) else None


def mk_cbrt2(t):
    a = [c80_to_c(t[i]) for i in range(6)]
    if abs(a[0]) == 0.0: return None
    r0 = size(a[0]) ** (1.0 / 3.0)
    th = cmath.phase(a[0]) / 3.0
    z0 = cmath.rect(r0, th)
    z1 = a[1] / (3.0 * z0 * z0); z2 = a[2] / (3.0 * z0 * z0)
    z3 = (a[3] - 3.0 * z0 * z1 * z1) / (3.0 * z0 * z0)
    z4 = (a[4] - 6.0 * z0 * z1 * z2) / (3.0 * z0 * z0)
    z5 = (a[5] - 3.0 * z0 * z2 * z2) / (3.0 * z0 * z0)
    z_no = tuple(c_to_c80(v) for v in (z0, z1, z2, z3, z4, z5)) + (0,)
    lb = tm2_absLb(z_no)
    if lb <= 0: return None
    res = tm2_absUb(tm2_sub(t, tm2_cb(z_no)))
    ze = ce(4 * res * SC * SC, 3 * lb * lb) + 4
    z = z_no[:6] + (ze,)
    return z if tm2_checkCubeRoot(t, z) else None

def tm3_ofC(c, e=0): return (c,) + (C80_ZERO,) * 9 + (e,)
TM3_ONE = tm3_ofC(C80_ONE, 0)
TM3_CI = tm3_ofC(C80_I, 0)
TM3_NEGHALF = tm3_ofC((-HALF_SC, 0), 0)

def tm3_varU(c, hw): return ((c, 0), (hw, 0)) + (C80_ZERO,) * 8 + (0,)
def tm3_varV(c, hw): return ((c, 0), C80_ZERO, (hw, 0)) + (C80_ZERO,) * 7 + (0,)
def tm3_noErr(p): return p[:10] + (0,)
def tm3_inflate(p, rad): return p[:10] + (p[10] + rad,)
def tm3_rad1(p): return c80_norm1(p[1]) + c80_norm1(p[2])
def tm3_rad2(p): return c80_norm1(p[3]) + c80_norm1(p[4]) + c80_norm1(p[5])
def tm3_rad3(p): return c80_norm1(p[6]) + c80_norm1(p[7]) + c80_norm1(p[8]) + c80_norm1(p[9])
def tm3_absUb(p): return c80_norm1(p[0]) + tm3_rad1(p) + tm3_rad2(p) + tm3_rad3(p) + p[10]
def tm3_absLb(p): return max(abs(p[0][0]), abs(p[0][1])) - (tm3_rad1(p) + tm3_rad2(p) + tm3_rad3(p) + p[10])
def tm3_add(p, q): return tuple(c80_add(p[i], q[i]) for i in range(10)) + (p[10] + q[10],)
def tm3_sub(p, q): return tuple(c80_sub(p[i], q[i]) for i in range(10)) + (p[10] + q[10],)
def tm3_neg(p): return tuple(c80_neg(p[i]) for i in range(10)) + (p[10],)
def tm3_scaleInt(k, p): return tuple(c80_scale(k, p[i]) for i in range(10)) + (abs(k) * p[10],)


def tm3_mul(p, q):
    c0 = _mk(_mRe(p[0], q[0]), _mIm(p[0], q[0]))
    c1 = _mk(_mRe(p[0], q[1]) + _mRe(p[1], q[0]), _mIm(p[0], q[1]) + _mIm(p[1], q[0]))
    c2 = _mk(_mRe(p[0], q[2]) + _mRe(p[2], q[0]), _mIm(p[0], q[2]) + _mIm(p[2], q[0]))
    c3 = _mk(_mRe(p[0], q[3]) + _mRe(p[3], q[0]) + _mRe(p[1], q[1]),
             _mIm(p[0], q[3]) + _mIm(p[3], q[0]) + _mIm(p[1], q[1]))
    c4 = _mk(_mRe(p[0], q[4]) + _mRe(p[4], q[0]) + _mRe(p[1], q[2]) + _mRe(p[2], q[1]),
             _mIm(p[0], q[4]) + _mIm(p[4], q[0]) + _mIm(p[1], q[2]) + _mIm(p[2], q[1]))
    c5 = _mk(_mRe(p[0], q[5]) + _mRe(p[5], q[0]) + _mRe(p[2], q[2]),
             _mIm(p[0], q[5]) + _mIm(p[5], q[0]) + _mIm(p[2], q[2]))
    c6 = _mk(_mRe(p[0], q[6]) + _mRe(p[6], q[0]) + _mRe(p[1], q[3]) + _mRe(p[3], q[1]),
             _mIm(p[0], q[6]) + _mIm(p[6], q[0]) + _mIm(p[1], q[3]) + _mIm(p[3], q[1]))
    c7 = _mk(_mRe(p[0], q[7]) + _mRe(p[7], q[0]) + _mRe(p[1], q[4]) + _mRe(p[4], q[1]) + _mRe(p[2], q[3]) + _mRe(p[3], q[2]),
             _mIm(p[0], q[7]) + _mIm(p[7], q[0]) + _mIm(p[1], q[4]) + _mIm(p[4], q[1]) + _mIm(p[2], q[3]) + _mIm(p[3], q[2]))
    c8 = _mk(_mRe(p[0], q[8]) + _mRe(p[8], q[0]) + _mRe(p[1], q[5]) + _mRe(p[5], q[1]) + _mRe(p[2], q[4]) + _mRe(p[4], q[2]),
             _mIm(p[0], q[8]) + _mIm(p[8], q[0]) + _mIm(p[1], q[5]) + _mIm(p[5], q[1]) + _mIm(p[2], q[4]) + _mIm(p[4], q[2]))
    c9 = _mk(_mRe(p[0], q[9]) + _mRe(p[9], q[0]) + _mRe(p[2], q[5]) + _mRe(p[5], q[2]),
             _mIm(p[0], q[9]) + _mIm(p[9], q[0]) + _mIm(p[2], q[5]) + _mIm(p[5], q[2]))
    r1p = tm3_rad1(p); r2p = tm3_rad2(p); r3p = tm3_rad3(p)
    r1q = tm3_rad1(q); r2q = tm3_rad2(q); r3q = tm3_rad3(q)
    rap = c80_norm1(p[0]) + r1p + r2p + r3p
    raq = c80_norm1(q[0]) + r1q + r2q + r3q
    errNum = r1p * r3q + r2p * (r2q + r3q) + r3p * (r1q + r2q + r3q) + rap * q[10] + raq * p[10] + p[10] * q[10]
    return (c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, ce(errNum, SC) + 20)

def tm3_sq(p): return tm3_mul(p, p)
def tm3_cb(p): return tm3_mul(tm3_sq(p), p)
def tm3_checkNz(p): return tm3_absLb(p) > 0


def tm3_checkInv(x, y):
    lb = tm3_absLb(x)
    return y[10] >= 0 and lb > 0 and tm3_absUb(tm3_sub(TM3_ONE, tm3_mul(x, tm3_noErr(y)))) * SC <= y[10] * lb


def tm3_checkSqrt(x, s):
    s0 = tm3_noErr(s)
    lb = tm3_absLb(s0)
    return s[10] >= 0 and s[10] < lb and tm3_absUb(tm3_sub(x, tm3_sq(s0))) * SC <= s[10] * (2 * lb - s[10])


def _f3_mul(a, b):
    return (
        a[0]*b[0],
        a[0]*b[1] + a[1]*b[0],
        a[0]*b[2] + a[2]*b[0],
        a[0]*b[3] + a[3]*b[0] + a[1]*b[1],
        a[0]*b[4] + a[4]*b[0] + a[1]*b[2] + a[2]*b[1],
        a[0]*b[5] + a[5]*b[0] + a[2]*b[2],
        a[0]*b[6] + a[6]*b[0] + a[1]*b[3] + a[3]*b[1],
        a[0]*b[7] + a[7]*b[0] + a[1]*b[4] + a[4]*b[1] + a[2]*b[3] + a[3]*b[2],
        a[0]*b[8] + a[8]*b[0] + a[1]*b[5] + a[5]*b[1] + a[2]*b[4] + a[4]*b[2],
        a[0]*b[9] + a[9]*b[0] + a[2]*b[5] + a[5]*b[2],
    )


def mk_inv3(x):
    lb = tm3_absLb(x)
    if lb <= 0: return None
    a = tuple(c80_to_c(x[i]) for i in range(10))
    if abs(a[0]) == 0.0: return None
    y = (1.0 / a[0],) + (0j,) * 9
    for _ in range(3):
        xy = _f3_mul(a, y)
        twom = (2.0 - xy[0],) + tuple(-xy[i] for i in range(1, 10))
        y = _f3_mul(y, twom)
    y_no = tuple(c_to_c80(v) for v in y) + (0,)
    res = tm3_absUb(tm3_sub(TM3_ONE, tm3_mul(x, y_no)))
    ye = ce(res * SC, lb) + 8
    yy = y_no[:10] + (ye,)
    return yy if tm3_checkInv(x, yy) else None


def mk_sqrt3(x):
    a = tuple(c80_to_c(x[i]) for i in range(10))
    if abs(a[0]) == 0.0: return None
    s = (sqrt(a[0]),) + (0j,) * 9
    invs = (1.0 / s[0],) + (0j,) * 9
    for _ in range(3):
        si = _f3_mul(s, invs)
        invs = _f3_mul(invs, (2.0 - si[0],) + tuple(-si[i] for i in range(1, 10)))
        ai = _f3_mul(a, invs)
        s = tuple(0.5 * (s[i] + ai[i]) for i in range(10))
    s_no = tuple(c_to_c80(v) for v in s) + (0,)
    lb = tm3_absLb(s_no)
    if lb <= 0: return None
    res = tm3_absUb(tm3_sub(x, tm3_sq(s_no)))
    disc = lb * lb - res * SC
    if disc <= 0: return None
    se = lb - math.isqrt(disc) + 8
    if se >= lb: return None
    ss = s_no[:10] + (se,)
    return ss if tm3_checkSqrt(x, ss) else None


def try_T8B_par(x2c, hw2, tc, hwt):
    x2 = tm2_varU(x2c, hw2); t = tm2_varV(tc, hwt); x3 = tm2_add(x2, t)
    invIx2 = mk_inv2(tm2_sub(TM2_CI, x2)); invIx3 = mk_inv2(tm2_sub(TM2_CI, x3))
    if invIx2 is None or invIx3 is None: return None
    al2 = tm2_scaleInt(4, invIx2); al3 = tm2_scaleInt(4, invIx3); ga = tm2_neg(t)
    for g in (TM2_ONE, TM2_OMEGA1, TM2_OMEGA2):
        g2 = tm2_sq(g); term = tm2_sub(tm2_mul(al2, g2), al3); c4g2 = tm2_scaleInt(4, g2)
        for et in (TM2_ONE, TM2_OMEGA1, TM2_OMEGA2):
            if not tm2_checkNz(tm2_add(tm2_mul(tm2_mul(ga, tm2_sq(et)), term), c4g2)):
                return None
    return dict(invIx2=invIx2, invIx3=invIx3)


def try_DP7_par(x2c, hw2, tc, hwt):
    x2 = tm2_varU(x2c, hw2); t = tm2_varV(tc, hwt); x3 = tm2_add(x2, t)
    invMIx2 = mk_inv2(tm2_sub(TM2_CNEGI, x2)); invIx3 = mk_inv2(tm2_sub(TM2_CI, x3)); invGa = mk_inv2(tm2_neg(t))
    if None in (invMIx2, invIx3, invGa): return None
    bs = mk_sqrt2(tm2_scaleInt(-2, tm2_mulI(invMIx2)))
    cs = mk_sqrt2(tm2_scaleInt(2, tm2_mulI(invIx3)))
    es = mk_sqrt2(tm2_scaleInt(2, tm2_mulI(invGa)))
    if None in (bs, cs, es): return None
    B0 = tm2_cb(bs); C0 = tm2_cb(cs); E0 = tm2_cb(es)
    for sb in (1, -1):
        B = tm2_scaleInt(sb, B0)
        for sc in (1, -1):
            C = tm2_scaleInt(sc, C0)
            for se in (1, -1):
                if not tm2_checkNz(tm2_sub(tm2_sub(tm2_add(B, C), tm2_scaleInt(se, E0)), TM2_ONE)):
                    return None
    return dict(invMIx2=invMIx2, invIx3=invIx3, invGa=invGa, bs=bs, cs=cs, es=es)


def try_T8A_par(x2c, hw2, tc, hwt):
    x2 = tm2_varU(x2c, hw2); t = tm2_varV(tc, hwt); x3 = tm2_add(x2, t)
    ix2 = tm2_sub(TM2_CI, x2); ix3 = tm2_sub(TM2_CI, x3)
    invIx2 = mk_inv2(ix2); invIx3 = mk_inv2(ix3)
    invMIx2 = mk_inv2(tm2_sub(TM2_CNEGI, x2)); invMIx3 = mk_inv2(tm2_sub(TM2_CNEGI, x3))
    if None in (invIx2, invIx3, invMIx2, invMIx3): return None
    al2 = tm2_scaleInt(4, invIx2); al3 = tm2_scaleInt(4, invIx3)
    rIx = tm2_mul(ix2, invIx3); g2 = tm2_sq(rIx); g3_0 = tm2_mul(rIx, g2)
    bs = mk_sqrt2(tm2_scaleInt(-2, tm2_mulI(invMIx2)))
    ds = mk_sqrt2(tm2_scaleInt(-2, tm2_mulI(invMIx3)))
    invDenE = mk_inv2(tm2_mul(tm2_neg(t), tm2_sub(tm2_mul(al2, g2), al3)))
    if None in (bs, ds, invDenE): return None
    es = mk_sqrt2(tm2_mul(tm2_scaleInt(-4, g2), invDenE))
    if es is None: return None
    B0 = tm2_cb(bs); D0 = tm2_cb(ds); E0 = tm2_cb(es)
    for sg in (1, -1):
        g3 = tm2_scaleInt(sg, g3_0); omG3 = tm2_sub(TM2_ONE, g3)
        if not tm2_checkNz(omG3): return None
        for sb in (1, -1):
            B = tm2_scaleInt(sb, B0); Bm1 = tm2_sub(B, TM2_ONE)
            for sd in (1, -1):
                BmD = tm2_sub(B, tm2_scaleInt(sd, D0))
                for se in (1, -1):
                    E = tm2_scaleInt(se, E0)
                    if not tm2_checkNz(tm2_sub(tm2_mul(BmD, tm2_sub(E, g3)), tm2_mul(tm2_mul(Bm1, E), omG3))):
                        return None
    return dict(invIx2=invIx2, invIx3=invIx3, invMIx2=invMIx2, invMIx3=invMIx3, bs=bs, ds=ds, invDenE=invDenE, es=es)


def try_E5_par(x2c, hw2, tc, hwt):
    x2 = tm2_varU(x2c, hw2); x3 = tm2_add(x2, tm2_varV(tc, hwt))
    ix2 = tm2_sub(TM2_CI, x2); mIx2 = tm2_sub(TM2_CNEGI, x2)
    ix3 = tm2_sub(TM2_CI, x3); mIx3 = tm2_sub(TM2_CNEGI, x3)
    invIx2 = mk_inv2(ix2); invMIx2 = mk_inv2(mIx2); invIx3 = mk_inv2(ix3); invMIx3 = mk_inv2(mIx3)
    if None in (invIx2, invMIx2, invIx3, invMIx3): return None
    ra = mk_sqrt2(tm2_mul(ix3, invIx2)); rb = mk_sqrt2(tm2_mul(mIx3, invMIx2))
    if None in (ra, rb): return None
    ka0 = tm2_cb(ra); kb0 = tm2_cb(rb)
    rho = tm2_cb(tm2_mul(ix3, invMIx3)); al3c = tm2_cb(tm2_scaleInt(4, invIx3))
    invKa1P = mk_inv2(tm2_sub(tm2_scaleInt(1, ka0), TM2_ONE))
    invKa1N = mk_inv2(tm2_sub(tm2_scaleInt(-1, ka0), TM2_ONE))
    if None in (invKa1P, invKa1N): return None
    for s1, invKa1 in ((1, invKa1P), (-1, invKa1N)):
        ka = tm2_scaleInt(s1, ka0); ka1 = tm2_sub(ka, TM2_ONE)
        if not (tm2_checkNz(ka1) and tm2_checkInv(ka1, invKa1)): return None
        for s2 in (1, -1):
            kb = tm2_scaleInt(s2, kb0); kb1 = tm2_sub(kb, TM2_ONE)
            if not tm2_checkNz(kb1): return None
            Q = tm2_mul(tm2_sq(tm2_mul(kb1, invKa1)), rho)
            t1 = tm2_scaleInt(-8, tm2_mulI(tm2_mul(tm2_sq(tm2_add(TM2_ONE, Q)), tm2_sq(kb1))))
            t2 = tm2_mul(tm2_mul(al3c, tm2_sq(tm2_sub(kb, ka))), tm2_cb(tm2_sub(Q, TM2_ONE)))
            if not tm2_checkNz(tm2_sub(t1, t2)): return None
    return dict(invIx2=invIx2, invMIx2=invMIx2, invIx3=invIx3, invMIx3=invMIx3,
                ra=ra, rb=rb, invKa1P=invKa1P, invKa1N=invKa1N)


def _try_E12_branch(Z, kA, kk, alX, beX, Bt0, Et0, is_E1):
    zm1 = tm2_sub(Z, TM2_ONE)
    if not tm2_checkNz(zm1): return None
    invZm1 = mk_inv2(zm1)
    if invZm1 is None: return None
    wX = tm2_mul(tm2_mulI(tm2_add(Z, TM2_ONE)), invZm1)
    invWmI = mk_inv2(tm2_sub(wX, TM2_CI)); invWpI = mk_inv2(tm2_add(wX, TM2_CI))
    if None in (invWmI, invWpI): return None
    cs = mk_sqrt2(tm2_mul(alX, invWmI)); ds = mk_sqrt2(tm2_mul(beX, invWpI))
    if None in (cs, ds): return None
    C0 = tm2_cb(cs); D0 = tm2_cb(ds)
    for sc in (1, -1):
        C = tm2_scaleInt(sc, C0)
        for sd in (1, -1):
            D = tm2_scaleInt(sd, D0)
            if tm2_checkNz(tm2_sub(tm2_mul(kA, C), tm2_mul(kk, D))):
                continue
            for sb in (1, -1):
                Bt = tm2_scaleInt(sb, Bt0)
                for se in (1, -1):
                    Et = tm2_scaleInt(se, Et0)
                    if is_E1:
                        lhs = tm2_mul(kA, tm2_sub(tm2_sub(TM2_ONE, C), Et))
                        rhs = tm2_mul(kk, tm2_sub(tm2_mul(Bt, tm2_sub(TM2_ONE, D)), Et))
                    else:
                        lhs = tm2_mul(tm2_mul(kA, tm2_sub(C, TM2_ONE)), tm2_sub(Et, TM2_ONE))
                        rhs = tm2_mul(tm2_mul(kk, tm2_sub(D, TM2_ONE)), tm2_sub(Et, Bt))
                    if not tm2_checkNz(tm2_sub(lhs, rhs)):
                        return None
    return dict(invZm1=invZm1, invWmI=invWmI, invWpI=invWpI, cs=cs, ds=ds)


def try_E1_par(x2c, hw2, tc, hwt):
    x2 = tm2_varU(x2c, hw2); t = tm2_varV(tc, hwt); x3 = tm2_add(x2, t)
    ix2 = tm2_sub(TM2_CI, x2); mIx2 = tm2_sub(TM2_CNEGI, x2)
    ix3 = tm2_sub(TM2_CI, x3); mIx3 = tm2_sub(TM2_CNEGI, x3)
    x3pI = tm2_add(x3, TM2_CI)
    invIx2 = mk_inv2(ix2); invMIx2 = mk_inv2(mIx2); invIx3 = mk_inv2(ix3); invMIx3 = mk_inv2(mIx3)
    invGa = mk_inv2(tm2_neg(t)); invX3pI = mk_inv2(x3pI)
    if None in (invIx2, invMIx2, invIx3, invMIx3, invGa, invX3pI): return None
    zRoot = mk_cbrt2(tm2_mul(tm2_sub(x3, TM2_CI), invX3pI))
    bt = mk_sqrt2(tm2_mul(ix2, invMIx2))
    et = mk_sqrt2(tm2_neg(tm2_mul(ix2, invGa)))
    if None in (zRoot, bt, et): return None
    k1 = tm2_scaleInt(-2, tm2_mulI(tm2_mul(ix3, invIx2)))
    kk = tm2_scaleInt(-2, tm2_mulI(tm2_mul(x3pI, invIx2)))
    Bt0 = tm2_cb(bt); Et0 = tm2_cb(et)
    al3 = tm2_scaleInt(4, invIx3); be3 = tm2_scaleInt(4, invMIx3)
    b0 = _try_E12_branch(zRoot, k1, kk, al3, be3, Bt0, Et0, True)
    if b0 is None: return None
    b1 = _try_E12_branch(tm2_mul(TM2_OMEGA1, zRoot), k1, kk, al3, be3, Bt0, Et0, True)
    if b1 is None: return None
    b2 = _try_E12_branch(tm2_mul(TM2_OMEGA2, zRoot), k1, kk, al3, be3, Bt0, Et0, True)
    if b2 is None: return None
    return dict(invIx2=invIx2, invMIx2=invMIx2, invIx3=invIx3, invMIx3=invMIx3,
                invGa=invGa, invX3pI=invX3pI, zRoot=zRoot, bt=bt, et=et, b0=b0, b1=b1, b2=b2)


def try_E2_par(x2c, hw2, tc, hwt):
    x2 = tm2_varU(x2c, hw2); t = tm2_varV(tc, hwt); x3 = tm2_add(x2, t)
    ix2 = tm2_sub(TM2_CI, x2); mIx2 = tm2_sub(TM2_CNEGI, x2)
    ix3 = tm2_sub(TM2_CI, x3); mIx3 = tm2_sub(TM2_CNEGI, x3)
    x2pI = tm2_add(x2, TM2_CI)
    invIx2 = mk_inv2(ix2); invMIx2 = mk_inv2(mIx2); invIx3 = mk_inv2(ix3); invMIx3 = mk_inv2(mIx3)
    invGa = mk_inv2(tm2_neg(t)); invX2pI = mk_inv2(x2pI)
    if None in (invIx2, invMIx2, invIx3, invMIx3, invGa, invX2pI): return None
    zRoot = mk_cbrt2(tm2_mul(tm2_sub(x2, TM2_CI), invX2pI))
    dt = mk_sqrt2(tm2_mul(ix3, invMIx3))
    et = mk_sqrt2(tm2_mul(ix3, invGa))
    if None in (zRoot, dt, et): return None
    k2 = tm2_scaleInt(2, tm2_mulI(tm2_mul(ix2, invIx3)))
    kk = tm2_scaleInt(2, tm2_mulI(tm2_mul(x2pI, invIx3)))
    Dt0 = tm2_cb(dt); Et0 = tm2_cb(et)
    al2 = tm2_scaleInt(4, invIx2); be2 = tm2_scaleInt(4, invMIx2)
    b0 = _try_E12_branch(zRoot, k2, kk, al2, be2, Dt0, Et0, False)
    if b0 is None: return None
    b1 = _try_E12_branch(tm2_mul(TM2_OMEGA1, zRoot), k2, kk, al2, be2, Dt0, Et0, False)
    if b1 is None: return None
    b2 = _try_E12_branch(tm2_mul(TM2_OMEGA2, zRoot), k2, kk, al2, be2, Dt0, Et0, False)
    if b2 is None: return None
    return dict(invIx2=invIx2, invMIx2=invMIx2, invIx3=invIx3, invMIx3=invMIx3,
                invGa=invGa, invX2pI=invX2pI, zRoot=zRoot, dt=dt, et=et, b0=b0, b1=b1, b2=b2)

GRID = (-0.8, -0.3, 0.3, 0.8)
PTS4 = [(u, v) for u in GRID for v in GRID]
# The matrix that turns 16 values at these points into the ten coefficients of a polynomial of order 3 (least squares), row by row, doubles in
# hexadecimal digits. It is a constant; it stands here because the last digits that a library gives for it depend on the processor.
FIT = [[float.fromhex(x) for x in line.split()] for line in """
-1.a7904a7904a93p-4 1.0000000000005p-4 1.0000000000004p-4 -1.a7904a7904a6ep-4 1.fffffffffffffp-5 1.d3c8253c82539p-3 1.d3c8253c8253bp-3 1.0000000000004p-4 1.0000000000002p-4 1.d3c8253c8253bp-3 1.d3c8253c8253bp-3 1.0000000000002p-4 -1.a7904a7904a72p-4 1.0000000000000p-4 1.0000000000000p-4 -1.a7904a7904a72p-4
1.a8ba2e8ba2e7dp-3 -1.3fffffffffffcp-3 -1.3fffffffffff6p-3 1.a8ba2e8ba2e7dp-3 -1.aaaaaaaaaaaabp-2 -1.1b26c9b26c9b2p-1 -1.1b26c9b26c9aep-1 -1.aaaaaaaaaaaa3p-2 1.aaaaaaaaaaaadp-2 1.1b26c9b26c9afp-1 1.1b26c9b26c9aep-1 1.aaaaaaaaaaaacp-2 -1.a8ba2e8ba2e93p-3 1.4000000000015p-3 1.3fffffffffff3p-3 -1.a8ba2e8ba2e82p-3
1.a8ba2e8ba2e84p-3 -1.aaaaaaaaaaaaep-2 1.aaaaaaaaaaaa8p-2 -1.a8ba2e8ba2e8ap-3 -1.3ffffffffffeep-3 -1.1b26c9b26c9b1p-1 1.1b26c9b26c9b5p-1 1.400000000000ep-3 -1.400000000000fp-3 -1.1b26c9b26c9b0p-1 1.1b26c9b26c9b0p-1 1.3fffffffffff5p-3 1.a8ba2e8ba2e86p-3 -1.aaaaaaaaaaaa3p-2 1.aaaaaaaaaaaaap-2 -1.a8ba2e8ba2e90p-3
1.d1745d1745d24p-3 1.d1745d1745d1ap-3 1.d1745d1745d1ep-3 1.d1745d1745d0dp-3 -1.d1745d1745d1ap-3 -1.d1745d1745d0fp-3 -1.d1745d1745d12p-3 -1.d1745d1745d23p-3 -1.d1745d1745d16p-3 -1.d1745d1745d0dp-3 -1.d1745d1745d0fp-3 -1.d1745d1745d1cp-3 1.d1745d1745d0bp-3 1.d1745d1745d19p-3 1.d1745d1745d1ap-3 1.d1745d1745d13p-3
1.337326497fed4p-2 1.cd2cb96e3fe45p-4 -1.cd2cb96e3fe44p-4 -1.337326497fed5p-2 1.cd2cb96e3fe3cp-4 1.59e18b12afec6p-5 -1.59e18b12afea6p-5 -1.cd2cb96e3fe3ep-4 -1.cd2cb96e3fe3ap-4 -1.59e18b12afe91p-5 1.59e18b12afeb9p-5 1.cd2cb96e3fe44p-4 -1.337326497fed7p-2 -1.cd2cb96e3fe42p-4 1.cd2cb96e3fe36p-4 1.337326497fed6p-2
1.d1745d1745d28p-3 -1.d1745d1745d21p-3 -1.d1745d1745d20p-3 1.d1745d1745d0cp-3 1.d1745d1745d1ep-3 -1.d1745d1745d0bp-3 -1.d1745d1745d0ap-3 1.d1745d1745d21p-3 1.d1745d1745d17p-3 -1.d1745d1745d15p-3 -1.d1745d1745d10p-3 1.d1745d1745d1bp-3 1.d1745d1745d15p-3 -1.d1745d1745d1cp-3 -1.d1745d1745d1bp-3 1.d1745d1745d0dp-3
-1.22e8ba2e8ba29p-2 -1.22e8ba2e8ba30p-2 -1.22e8ba2e8ba30p-2 -1.22e8ba2e8ba2ap-2 1.83e0f83e0f83bp-1 1.83e0f83e0f83fp-1 1.83e0f83e0f83fp-1 1.83e0f83e0f83ap-1 -1.83e0f83e0f841p-1 -1.83e0f83e0f83ep-1 -1.83e0f83e0f837p-1 -1.83e0f83e0f83ep-1 1.22e8ba2e8ba40p-2 1.22e8ba2e8ba17p-2 1.22e8ba2e8ba34p-2 1.22e8ba2e8ba28p-2
-1.fe1650f9f1558p-2 -1.7e90bcbb74ff0p-3 1.7e90bcbb7500ap-3 1.fe1650f9f1558p-2 1.fe1650f9f1550p-2 1.7e90bcbb74ffep-3 -1.7e90bcbb7500fp-3 -1.fe1650f9f155ep-2 1.fe1650f9f155ap-2 1.7e90bcbb7500ap-3 -1.7e90bcbb75006p-3 -1.fe1650f9f1554p-2 -1.fe1650f9f1551p-2 -1.7e90bcbb7500fp-3 1.7e90bcbb74ff0p-3 1.fe1650f9f155dp-2
-1.fe1650f9f1557p-2 1.fe1650f9f155cp-2 1.fe1650f9f1559p-2 -1.fe1650f9f1550p-2 -1.7e90bcbb74ffep-3 1.7e90bcbb74ff4p-3 1.7e90bcbb74fdcp-3 -1.7e90bcbb75018p-3 1.7e90bcbb7500cp-3 -1.7e90bcbb74ff1p-3 -1.7e90bcbb75007p-3 1.7e90bcbb74ffep-3 1.fe1650f9f1555p-2 -1.fe1650f9f1557p-2 -1.fe1650f9f1556p-2 1.fe1650f9f1559p-2
-1.22e8ba2e8ba2cp-2 1.83e0f83e0f83cp-1 -1.83e0f83e0f83bp-1 1.22e8ba2e8ba34p-2 -1.22e8ba2e8ba37p-2 1.83e0f83e0f83ap-1 -1.83e0f83e0f843p-1 1.22e8ba2e8ba22p-2 -1.22e8ba2e8ba1dp-2 1.83e0f83e0f83ap-1 -1.83e0f83e0f838p-1 1.22e8ba2e8ba32p-2 -1.22e8ba2e8ba30p-2 1.83e0f83e0f839p-1 -1.83e0f83e0f83bp-1 1.22e8ba2e8ba30p-2
""".split("\n") if line]


def fit(values):
    """FIT times 16 complex numbers: each sum runs in two lanes with fused steps"""
    out = []
    for row in FIT:
        p = q = r = s = 0.0
        for k in range(0, 16, 2):
            x, y, v, w = row[k], row[k + 1], values[k], values[k + 1]
            p, q, r, s = fma(x, v.real, p), fma(x, v.imag, q), fma(y, w.real, r), fma(y, w.imag, s)
        out.append(complex(p + r, q + s))
    return out


def size(z): return length(z.real, z.imag)


def quotient(a, b): return complex(*smith((a.real, a.imag), (b.real, b.imag)))


def _eval_c3(cs, u, v):
    return (cs[0] + cs[1]*u + cs[2]*v + cs[3]*u*u + cs[4]*u*v + cs[5]*v*v +
            cs[6]*u**3 + cs[7]*u*u*v + cs[8]*u*v*v + cs[9]*v**3)


def try_e3bu(u, tVar, x2mI, lam, lam3, w2, w3, R3c):
    if not tm3_checkNz(u): return None
    u2 = tm3_sq(u); u3 = tm3_mul(u2, u)
    a1 = tm3_sub(TM3_ONE, u2); b1 = tm3_sub(tm3_mul(w3, u2), w2)
    ba = tm3_sub(tm3_mul(tm3_add(w3, TM3_ONE), u2), tm3_add(w2, TM3_ONE))
    g3 = tm3_mul(lam3, u3)
    rem = tm3_mul(tm3_sub(a1, tm3_mul(b1, R3c)), g3)
    numU = tm3_mul(tm3_mul(x2mI, lam), u2)
    denU = tm3_mul(tVar, tm3_sub(TM3_ONE, tm3_mul(lam, u2)))
    baLb = tm3_absLb(ba); numLb = tm3_absLb(numU); remUb = tm3_absUb(rem); denUb = tm3_absUb(denU)
    if baLb > 0 and numLb > 0 and remUb * remUb * denUb**3 < baLb * baLb * numLb**3:
        return dict(kind="denSafe")
    invDen = mk_inv3(denU)
    if invDen is None: return None
    es = mk_sqrt3(tm3_mul(numU, invDen))
    if es is None: return None
    E0 = tm3_cb(es)
    if tm3_checkNz(tm3_add(tm3_mul(ba, E0), rem)) and tm3_checkNz(tm3_add(tm3_mul(ba, tm3_neg(E0)), rem)):
        return dict(kind="regular", invDen=invDen, es=es)
    return None


def check_kraw1du_exact(c5, c3, c2, c0, r0, Y0, rad):
    if r0[10] != 0 or Y0[10] != 0 or rad <= 0: return False
    r2 = tm3_sq(r0); r3 = tm3_mul(r2, r0); r5 = tm3_mul(r3, r2)
    Pr = tm3_add(tm3_add(tm3_add(tm3_mul(c5, r5), tm3_mul(c3, r3)), tm3_mul(c2, r2)), c0)
    alpha = tm3_absUb(tm3_mul(Y0, Pr))
    U = tm3_inflate(r0, rad); U2 = tm3_sq(U); U4 = tm3_sq(U2)
    dPU = tm3_add(tm3_add(tm3_mul(tm3_scaleInt(5, c5), U4), tm3_mul(tm3_scaleInt(3, c3), U2)),
                  tm3_mul(tm3_scaleInt(2, c2), U))
    rho = tm3_absUb(tm3_sub(TM3_ONE, tm3_mul(Y0, dPU)))
    return rho < SC and alpha * SC + rho * rad < rad * SC


def disjoint_kraw1du(k1, k2):
    return (k1["rad"] + k2["rad"]) < tm3_absLb(tm3_sub(k1["r"], k2["r"]))


def build_kraw1du_root(rv, max_r_f, c5, c3, c2, c0, c5c, c3c, c2c, c0c, tVar, x2mI, lam, lam3, w2, w3, R3c):
    vals = []
    for a, b in PTS4:
        r = rv
        p5, p3, p2, p0 = _eval_c3(c5c, a, b), _eval_c3(c3c, a, b), _eval_c3(c2c, a, b), _eval_c3(c0c, a, b)
        for _ in range(12):
            f = p5*r**5 + p3*r**3 + p2*r**2 + p0
            df = 5*p5*r**4 + 3*p3*r**2 + 2*p2*r
            if size(df) < 1e-14: return None
            dr = quotient(-f, df); r += dr
            if size(dr) < 1e-14: break
        if size(r - rv) > max_r_f * 1.35: return None
        vals.append(r)
    rc = fit(vals)
    r0 = tuple(c_to_c80(complex(x)) for x in rc) + (0,)
    r2 = tm3_sq(r0); r3 = tm3_mul(r2, r0); r5 = tm3_mul(r3, r2)
    dP0 = tm3_add(tm3_add(tm3_mul(tm3_scaleInt(5, c5), tm3_sq(r2)), tm3_mul(tm3_scaleInt(3, c3), r2)),
                  tm3_mul(tm3_scaleInt(2, c2), r0))
    Y_w = mk_inv3(dP0)
    if Y_w is None: return None
    Y0 = tm3_noErr(Y_w)
    Pr = tm3_add(tm3_add(tm3_add(tm3_mul(c5, r5), tm3_mul(c3, r3)), tm3_mul(c2, r2)), c0)
    alpha = tm3_absUb(tm3_mul(Y0, Pr))
    max_rad_i = max(32, int(max_r_f * SC))
    rad = max(3 * alpha + 128, 1 << 20)
    ok_rad = None
    for _ in range(12):
        ru = min(rad, max_rad_i)
        U = tm3_inflate(r0, ru); U2 = tm3_sq(U); U4 = tm3_sq(U2)
        dPU = tm3_add(tm3_add(tm3_mul(tm3_scaleInt(5, c5), U4), tm3_mul(tm3_scaleInt(3, c3), U2)),
                      tm3_mul(tm3_scaleInt(2, c2), U))
        rho = tm3_absUb(tm3_sub(TM3_ONE, tm3_mul(Y0, dPU)))
        if rho < (85 * SC) // 100 and alpha * SC + rho * ru < ru * SC:
            rt = ce(alpha * SC, SC - rho) + 128
            ru_use = min(ru, max(rt, 32))
            if check_kraw1du_exact(c5, c3, c2, c0, r0, Y0, ru_use):
                ok_rad = ru_use; break
            elif check_kraw1du_exact(c5, c3, c2, c0, r0, Y0, ru):
                ok_rad = ru; break
        if ru >= max_rad_i: break
        rad *= 4
    if ok_rad is None: return None
    e3b = try_e3bu(tm3_inflate(r0, ok_rad), tVar, x2mI, lam, lam3, w2, w3, R3c)
    if e3b is None: return None
    return dict(r=r0, Y=Y0, rad=ok_rad, e3b=e3b)


def syn_div5u(b3, b2, b0, r):
    q3 = r; q2 = tm3_add(tm3_mul(q3, r), b3); q1 = tm3_add(tm3_mul(q2, r), b2); q0 = tm3_mul(q1, r)
    return q3, q2, q1, q0


def syn_div4u(a3, a2, a1, a0, r):
    q2 = tm3_add(r, a3); q1 = tm3_add(tm3_mul(q2, r), a2); q0 = tm3_add(tm3_mul(q1, r), a1)
    return q2, q1, q0


def syn_div3u(a2, a1, a0, r):
    q1 = tm3_add(r, a2); q0 = tm3_add(tm3_mul(q1, r), a1)
    return q1, q0


def try_E3U_par(x2c, hw2, tc, hwt):
    x2 = tm3_varU(x2c, hw2); tVar = tm3_varV(tc, hwt); x3 = tm3_add(x2, tVar)
    q2 = tm3_sq(x2); q3 = tm3_sq(x3)
    x2mI = tm3_sub(x2, TM3_CI); x3mI = tm3_sub(x3, TM3_CI)
    s2 = mk_sqrt3(tm3_add(TM3_ONE, q2)); s3 = mk_sqrt3(tm3_add(TM3_ONE, q3))
    if None in (s2, s3): return None
    invS2 = mk_inv3(s2); invS3 = mk_inv3(s3)
    invX2mI = mk_inv3(x2mI); invX3mI = mk_inv3(x3mI)
    if None in (invS2, invS3, invX2mI, invX3mI): return None
    lam = tm3_mul(x2mI, invX3mI); lam3 = tm3_cb(lam)
    w2 = tm3_mul(tm3_add(x2, TM3_CI), invX2mI); w3 = tm3_mul(tm3_add(x3, TM3_CI), invX3mI)
    r2 = tm3_mul(x2mI, invS2); r3 = tm3_mul(x3mI, invS3)
    r2c = tm3_cb(r2); r3c = tm3_cb(r3)
    branches = {}
    for key, (sb, sd) in (("bPP", (1, 1)), ("bPN", (1, -1)), ("bNP", (-1, 1)), ("bNN", (-1, -1))):
        R2 = tm3_scaleInt(sb, r2); R3 = tm3_scaleInt(sd, r3)
        R2c = tm3_scaleInt(sb, r2c); R3c = tm3_scaleInt(sd, r3c)
        c5 = tm3_mul(lam3, tm3_add(TM3_ONE, R3))
        c3 = tm3_neg(tm3_mul(lam3, tm3_add(TM3_ONE, tm3_mul(w2, R3c))))
        c2 = tm3_neg(tm3_add(TM3_ONE, tm3_mul(w3, R2c)))
        c0 = tm3_add(TM3_ONE, R2)
        if not tm3_checkNz(c5): return None
        c5c = [c80_to_c(c5[k]) for k in range(10)]
        c3c = [c80_to_c(c3[k]) for k in range(10)]
        c2c = [c80_to_c(c2[k]) for k in range(10)]
        c0c = [c80_to_c(c0[k]) for k in range(10)]
        if abs(c5c[0]) == 0.0: return None
        fr = [complex(*z) for z in roots([(z.real, z.imag) for z in (c5c[0], 0j, c3c[0], c2c[0], 0j, c0c[0])])]
        if len(fr) != 5: return None
        dmin = [min(size(fr[i] - fr[j]) for j in range(5) if j != i) for i in range(5)]
        krs = [build_kraw1du_root(fr[i], max(dmin[i] / 2.8, 1e-12), c5, c3, c2, c0,
                                  c5c, c3c, c2c, c0c, tVar, x2mI, lam, lam3, w2, w3, R3c)
               for i in range(5)]
        br_ok = None
        if all(k is not None for k in krs):
            if all(disjoint_kraw1du(krs[i], krs[j]) for i in range(5) for j in range(i + 1, 5)):
                br_ok = dict(mode="simple5", roots=krs)
        if br_ok is None:
            invC5 = mk_inv3(c5)
            if invC5 is not None:
                _, pi, qi = min((size(fr[i] - fr[j]), i, j) for i in range(5) for j in range(i + 1, 5))
                other = [i for i in range(5) if i not in (pi, qi)]
                if all(krs[i] is not None for i in other):
                    r3l = [krs[i] for i in other]
                    if all(disjoint_kraw1du(r3l[i], r3l[j]) for i in range(3) for j in range(i + 1, 3)):
                        b3 = tm3_mul(c3, invC5); b2 = tm3_mul(c2, invC5); b0 = tm3_mul(c0, invC5)
                        q4 = syn_div5u(b3, b2, b0, tm3_inflate(r3l[0]["r"], r3l[0]["rad"]))
                        q3p = syn_div4u(*q4, tm3_inflate(r3l[1]["r"], r3l[1]["rad"]))
                        qb, qc = syn_div3u(*q3p, tm3_inflate(r3l[2]["r"], r3l[2]["rad"]))
                        center = tm3_mul(TM3_NEGHALF, qb)
                        disc = tm3_sub(tm3_sq(center), qc)
                        radPair = math.isqrt(max(0, tm3_absUb(disc) * SC)) + 32
                        if tm3_absUb(disc) * SC <= radPair * radPair:
                            e3bPair = try_e3bu(tm3_inflate(center, radPair), tVar, x2mI, lam, lam3, w2, w3, R3c)
                            if e3bPair is not None:
                                br_ok = dict(mode="split32", roots=r3l, invC5=invC5, radPair=radPair, e3bPair=e3bPair)
        if br_ok is None: return None
        branches[key] = br_ok
    return dict(s2=s2, invS2=invS2, s3=s3, invS3=invS3, invX2mI=invX2mI, invX3mI=invX3mI, **branches)

CONES = [
    ("t8a", try_T8A_par, "T8AParLeaf", "checkT8APar", 25),
    ("t8b", try_T8B_par, "T8BParLeaf", "checkT8BPar", 40),
    ("dp7", try_DP7_par, "DP7ParLeaf", "checkDP7Par", 40),
    ("e5",  try_E5_par,  "E5ParLeaf",  "checkE5Par",  25),
    ("e1",  try_E1_par,  "E1ParLeaf",  "checkE1Par",  16),
    ("e2",  try_E2_par,  "E2ParLeaf",  "checkE2Par",  16),
    ("e3",  try_E3U_par, "E3UParLeaf", "checkE3UPar",  6),
]


def solve_par_tree(cname, fn, xLo, xHi, tLo, tHi, max_depth=14, budget=1000):
    rem = [budget]
    def rec(x0, x1, t0, t1, d):
        if rem[0] <= 0: return None, 0
        x2c = (x0 + x1) // 2; hw2 = (x1 - x0) // 2
        tc = (t0 + t1) // 2; hwt = (t1 - t0) // 2
        assert x2c - hw2 == x0 and x2c + hw2 == x1 and tc - hwt == t0 and tc + hwt == t1
        w = fn(x2c, hw2, tc, hwt)
        if w is not None:
            return dict(type="leaf", x2c=x2c, hw2=hw2, tc=tc, hwt=hwt, w=w), 1
        if d >= max_depth:
            return None, 1
        rem[0] -= 1
        # Smart split: split t first if hwt/tc > 0.35 (needed for 1/t); for e3 bias x2 since TM3 error ~ hw2^4
        if hwt * 100 > tc * 35:
            split_x = False
        elif cname == "e3":
            split_x = (hw2 * tc * 4 > hwt * x2c) if (hw2 * 4 > hwt) else (d % 2 == 0)
        else:
            split_x = (hw2 * tc > hwt * x2c)
        if split_x:
            L, nL = rec(x0, x2c, t0, t1, d + 1)
            if L is None: return None, nL
            R, nR = rec(x2c, x1, t0, t1, d + 1)
            if R is None: return None, nL + nR
            return dict(type="splitX", xMid=x2c, left=L, right=R), nL + nR
        else:
            B, nB = rec(x0, x1, t0, tc, d + 1)
            if B is None: return None, nB
            U, nU = rec(x0, x1, tc, t1, d + 1)
            if U is None: return None, nB + nU
            return dict(type="splitT", tMid=tc, bot=B, top=U), nB + nU
    return rec(xLo, xHi, tLo, tHi, 0)

def fmt_c80(c): return f"{{ re := {c[0]}, im := {c[1]} }}"

def fmt_tm2(p):
    return (f"{{ a0 := {fmt_c80(p[0])}, a1 := {fmt_c80(p[1])}, a2 := {fmt_c80(p[2])}, "
            f"a3 := {fmt_c80(p[3])}, a4 := {fmt_c80(p[4])}, a5 := {fmt_c80(p[5])}, e := {p[6]} }}")

def fmt_tm3(p):
    return (f"{{ a0 := {fmt_c80(p[0])}, a1 := {fmt_c80(p[1])}, a2 := {fmt_c80(p[2])}, "
            f"a3 := {fmt_c80(p[3])}, a4 := {fmt_c80(p[4])}, a5 := {fmt_c80(p[5])}, "
            f"a6 := {fmt_c80(p[6])}, a7 := {fmt_c80(p[7])}, a8 := {fmt_c80(p[8])}, "
            f"a9 := {fmt_c80(p[9])}, e := {p[10]} }}")

def fmt_e12br(b):
    return (f"{{ invZm1 := {fmt_tm2(b['invZm1'])}, invWmI := {fmt_tm2(b['invWmI'])}, "
            f"invWpI := {fmt_tm2(b['invWpI'])}, cs := {fmt_tm2(b['cs'])}, ds := {fmt_tm2(b['ds'])} }}")

def fmt_e3bu(e):
    if e["kind"] == "denSafe": return "E3BUWit.denSafe"
    return f"(E3BUWit.regular {fmt_tm3(e['invDen'])} {fmt_tm3(e['es'])})"

def fmt_kraw1du(k):
    return f"{{ r := {fmt_tm3(k['r'])}, Y := {fmt_tm3(k['Y'])}, rad := {k['rad']}, e3b := {fmt_e3bu(k['e3b'])} }}"

def fmt_e3ubr(b):
    if b["mode"] == "simple5":
        rs = " ".join(f"({fmt_kraw1du(k)})" for k in b["roots"])
        return f"(E3UBranch.simple5 {rs})"
    rs = " ".join(f"({fmt_kraw1du(k)})" for k in b["roots"])
    return f"(E3UBranch.split32 {rs} ({fmt_tm3(b['invC5'])}) ({b['radPair']}) {fmt_e3bu(b['e3bPair'])})"


def fmt_leaf(cone, w):
    if cone == "t8b":
        return f"{{ invIx2 := {fmt_tm2(w['invIx2'])}, invIx3 := {fmt_tm2(w['invIx3'])} }}"
    if cone == "dp7":
        return (f"{{ invMIx2 := {fmt_tm2(w['invMIx2'])}, invIx3 := {fmt_tm2(w['invIx3'])}, invGa := {fmt_tm2(w['invGa'])}, "
                f"bs := {fmt_tm2(w['bs'])}, cs := {fmt_tm2(w['cs'])}, es := {fmt_tm2(w['es'])} }}")
    if cone == "t8a":
        return (f"{{ invIx2 := {fmt_tm2(w['invIx2'])}, invIx3 := {fmt_tm2(w['invIx3'])}, "
                f"invMIx2 := {fmt_tm2(w['invMIx2'])}, invMIx3 := {fmt_tm2(w['invMIx3'])}, "
                f"bs := {fmt_tm2(w['bs'])}, ds := {fmt_tm2(w['ds'])}, invDenE := {fmt_tm2(w['invDenE'])}, es := {fmt_tm2(w['es'])} }}")
    if cone == "e5":
        return (f"{{ invIx2 := {fmt_tm2(w['invIx2'])}, invMIx2 := {fmt_tm2(w['invMIx2'])}, "
                f"invIx3 := {fmt_tm2(w['invIx3'])}, invMIx3 := {fmt_tm2(w['invMIx3'])}, "
                f"ra := {fmt_tm2(w['ra'])}, rb := {fmt_tm2(w['rb'])}, invKa1P := {fmt_tm2(w['invKa1P'])}, invKa1N := {fmt_tm2(w['invKa1N'])} }}")
    if cone == "e1":
        return (f"{{ invIx2 := {fmt_tm2(w['invIx2'])}, invMIx2 := {fmt_tm2(w['invMIx2'])}, "
                f"invIx3 := {fmt_tm2(w['invIx3'])}, invMIx3 := {fmt_tm2(w['invMIx3'])}, "
                f"invGa := {fmt_tm2(w['invGa'])}, invX3pI := {fmt_tm2(w['invX3pI'])}, "
                f"zRoot := {fmt_tm2(w['zRoot'])}, bt := {fmt_tm2(w['bt'])}, et := {fmt_tm2(w['et'])}, "
                f"b0 := {fmt_e12br(w['b0'])}, b1 := {fmt_e12br(w['b1'])}, b2 := {fmt_e12br(w['b2'])} }}")
    if cone == "e2":
        return (f"{{ invIx2 := {fmt_tm2(w['invIx2'])}, invMIx2 := {fmt_tm2(w['invMIx2'])}, "
                f"invIx3 := {fmt_tm2(w['invIx3'])}, invMIx3 := {fmt_tm2(w['invMIx3'])}, "
                f"invGa := {fmt_tm2(w['invGa'])}, invX2pI := {fmt_tm2(w['invX2pI'])}, "
                f"zRoot := {fmt_tm2(w['zRoot'])}, dt := {fmt_tm2(w['dt'])}, et := {fmt_tm2(w['et'])}, "
                f"b0 := {fmt_e12br(w['b0'])}, b1 := {fmt_e12br(w['b1'])}, b2 := {fmt_e12br(w['b2'])} }}")
    raise ValueError(cone)


def count_leaves(node):
    if node["type"] == "leaf": return 1
    if node["type"] == "splitX": return count_leaves(node["left"]) + count_leaves(node["right"])
    return count_leaves(node["bot"]) + count_leaves(node["top"])


def split_subtrees(node, xLo, xHi, tLo, tHi, cap, out_subs):
    n = count_leaves(node)
    if n <= cap or node["type"] == "leaf":
        sid = len(out_subs)
        out_subs.append((node, xLo, xHi, tLo, tHi, n))
        return dict(type="sub", sid=sid, xLo=xLo, xHi=xHi, tLo=tLo, tHi=tHi)
    if node["type"] == "splitX":
        xm = node["xMid"]
        return dict(type="splitX", xMid=xm, xLo=xLo, xHi=xHi, tLo=tLo, tHi=tHi,
                    left=split_subtrees(node["left"], xLo, xm, tLo, tHi, cap, out_subs),
                    right=split_subtrees(node["right"], xm, xHi, tLo, tHi, cap, out_subs))
    tm = node["tMid"]
    return dict(type="splitT", tMid=tm, xLo=xLo, xHi=xHi, tLo=tLo, tHi=tHi,
                bot=split_subtrees(node["bot"], xLo, xHi, tLo, tm, cap, out_subs),
                top=split_subtrees(node["top"], xLo, xHi, tm, tHi, cap, out_subs))


def emit_flat_tree(lines, prefix, cone, ty, node, counter):
    if node["type"] == "leaf":
        idx = counter[0]; counter[0] += 1
        lname = f"{prefix}_l{idx}"
        if cone == "e3":
            w = node["w"]
            for bk in ("bPP", "bPN", "bNP", "bNN"):
                lines.append(f"def {lname}_{bk} : E3UBranch := {fmt_e3ubr(w[bk])}")
            lines.append(
                f"def {lname} : E3UParLeaf := {{ s2 := {fmt_tm3(w['s2'])}, invS2 := {fmt_tm3(w['invS2'])}, "
                f"s3 := {fmt_tm3(w['s3'])}, invS3 := {fmt_tm3(w['invS3'])}, "
                f"invX2mI := {fmt_tm3(w['invX2mI'])}, invX3mI := {fmt_tm3(w['invX3mI'])}, "
                f"bPP := {lname}_bPP, bPN := {lname}_bPN, bNP := {lname}_bNP, bNN := {lname}_bNN }}"
            )
        else:
            lines.append(f"def {lname} : {ty} := {fmt_leaf(cone, node['w'])}")
        return f"(HRParTree.leaf ({node['x2c']}) ({node['hw2']}) ({node['tc']}) ({node['hwt']}) {lname})"
    if node["type"] == "splitX":
        L = emit_flat_tree(lines, prefix, cone, ty, node["left"], counter)
        R = emit_flat_tree(lines, prefix, cone, ty, node["right"], counter)
        return f"(HRParTree.splitX ({node['xMid']}) {L} {R})"
    B = emit_flat_tree(lines, prefix, cone, ty, node["bot"], counter)
    U = emit_flat_tree(lines, prefix, cone, ty, node["top"], counter)
    return f"(HRParTree.splitT ({node['tMid']}) {B} {U})"
