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
"""polynomials.py: polynomials in the two parameters of a box, the seven equations on them, and small tools for the leaves (pair_leaf.py), in single double-precision operations of a fixed order. Complex numbers are pairs (real, imaginary)."""
import math
from small_inverse import fma

TERMS = [[(0, 0)], [(0, 1), (1, 0)], [(0, 2), (2, 0)], [(0, 3), (1, 1), (3, 0)], [(0, 4), (1, 2), (2, 1), (4, 0)], [(0, 5), (2, 2), (5, 0)], [(0, 6), (1, 3), (3, 1), (6, 0)],
         [(0, 7), (1, 4), (2, 3), (3, 2), (4, 1), (7, 0)], [(0, 8), (1, 5), (2, 4), (4, 2), (5, 1), (8, 0)], [(0, 9), (2, 5), (5, 2), (9, 0)]]


def pmul(a, b):
    """product of two polynomials in the two parameters, terms 1, u, v, u^2, uv, v^2, u^3, u^2 v, u v^2, v^3, cut off at 3, 6 or 10 terms"""
    r = []
    for T in TERMS[:len(a)]:
        i, j = T[0]; x, y = a[i], b[j]; p = x[0] * y[0] - x[1] * y[1]; q = x[0] * y[1] + x[1] * y[0]
        for i, j in T[1:]: x, y = a[i], b[j]; p += x[0] * y[0] - x[1] * y[1]; q += x[0] * y[1] + x[1] * y[0]
        r.append((p, q))
    return r


def padd(a, b): return [(x[0] + y[0], x[1] + y[1]) for x, y in zip(a, b)]
def psub(a, b): return [(x[0] - y[0], x[1] - y[1]) for x, y in zip(a, b)]
def prl(r, a): return [(r * x[0], r * x[1]) for x in a]
def pti(a): return [(-x[1], x[0]) for x in a]
def cst(c, n): return [c] + [(0.0, 0.0)] * (n - 1)


def equations(z, x2, x3):
    """the seven equations on polynomials of 3, 6 or 10 terms"""
    n = len(x2); I, M, four, one = cst((0.0, 1.0), n), cst((0.0, -1.0), n), cst((4.0, 0.0), n), cst((1.0, 0.0), n); W2, W3, v02, v12, v03, v13, v23 = z
    q02, q12, q03, q13, q23 = pmul(v02, v02), pmul(v12, v12), pmul(v03, v03), pmul(v13, v13), pmul(v23, v23)
    a, b, c, d, e = pmul(q02, v02), pmul(q12, v12), pmul(q03, v03), pmul(q13, v13), pmul(q23, v23)
    F0 = padd(pmul(q02, pmul(psub(I, x2), psub(I, W2))), four); F1 = padd(pmul(q12, pmul(psub(M, x2), psub(M, W2))), four)
    F2 = padd(pmul(q03, pmul(psub(I, x3), psub(I, W3))), four); F3 = padd(pmul(q13, pmul(psub(M, x3), psub(M, W3))), four)
    F4 = padd(pmul(q23, pmul(psub(x2, x3), psub(W2, W3))), four)
    A = padd(psub(psub(W2, W3), x2), x3); iB = pti(psub(pmul(x3, W2), pmul(x2, W3))); d0 = prl(0.5, psub(A, iB)); d1 = prl(0.5, padd(A, iB)); N = psub(pmul(d1, a), pmul(d0, b))
    F5 = psub(pmul(d1, psub(a, c)), pmul(d0, psub(b, d))); F6 = psub(pmul(iB, psub(pmul(a, d), e)), pmul(N, psub(psub(padd(a, d), e), one)))
    return F0, F1, F2, F3, F4, F5, F6


def times(Y, v, sky):
    """Y v for seven rows and columns, as the matrix library of the makers formed it: four entries in two lanes with fused steps, the other three one after the other"""
    out = []; v0, v1, v2, v3, v4, v5, v6 = v
    for r in Y:
        a, b, c, d = r[0], r[1], r[2], r[3]
        p = fma(c[0], v2[0], a[0] * v0[0]) - fma(c[1], v2[1], a[1] * v0[1]); q = fma(c[0], v2[1], a[0] * v0[1]) + fma(c[1], v2[0], a[1] * v0[0])
        p += fma(d[0], v3[0], b[0] * v1[0]) - fma(d[1], v3[1], b[1] * v1[1]); q += fma(d[0], v3[1], b[0] * v1[1]) + fma(d[1], v3[0], b[1] * v1[0]); s = t = 0.0
        for x, y in ((r[4], v4), (r[5], v5), (r[6], v6)):
            if sky: s += fma(x[0], y[0], -(x[1] * y[1])); t += fma(x[0], y[1], x[1] * y[0])
            else: s += x[0] * y[0] - x[1] * y[1]; t += x[0] * y[1] + x[1] * y[0]
        out.append((p + s, q + t))
    return out


def size(x, y):                      # sqrt(x^2 + y^2) by the formula of C. F. Borges, An improved algorithm for hypot(a, b), arXiv 1904.09481; the GNU C Library, which the makers used, forms it so. Own lines.
    x, y = abs(x), abs(y); a, b = (y, x) if x < y else (x, y)
    if b <= a * 2.0 ** -54: return a + b
    return math.sqrt(fma(b + b, a, (a - b) * (a - b))) if b + b >= a else math.sqrt(fma(a, a, b * b))


def pack(f):                         # whole numbers -> hexadecimal digits of the packed number
    z = [2 * k if k >= 0 else -2 * k - 1 for k in f]; w = max(1, max(z).bit_length()); fm = '0%db' % w
    return '%x' % (int(''.join([format(k, fm) for k in reversed(z)]), 2) << 8 | w)
