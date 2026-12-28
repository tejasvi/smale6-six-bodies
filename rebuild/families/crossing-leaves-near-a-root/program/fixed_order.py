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
"""fixed_order.py: the steps of the search whose last digits would hang on the processor or on the version of the C library, each in a fixed order.

size           absolute value of a complex number. x^2 + y^2 is taken as (x - y)^2 + 2 x y when the parts lie close together (the split that the comment of
               Sun's hypot describes, fdlibm 1993; on such formulas: C. F. Borges, arXiv 1904.09481), the product in the last sum is not rounded, then the
               root. The digits are those of glibc 2.43; older versions round otherwise
root, root_py  square root of a complex number by the school rule: the larger part is the root of (|z| + |x|) / 2, the other one |y| / 2 divided by it. The digits
               are those of numpy (root) and of Python's cmath (root_py) with glibc 2.43, parts below 1e-307 aside; the two differ in the type that they give back
solve, inv, times    small complex matrices with the digits of numpy 2.5.3 and its own OpenBLAS; FORM A as on processors with AVX-512, B as on processors with AVX2
               (origin and notices: fixed_order.c)

The matrices go through fixed_order.c, which make.py compiles (FIXED_ORDER = path of the compiled file). Without a C compiler numpy itself is asked; then make.py
chooses the routine of its library by OPENBLAS_CORETYPE, and form A needs a processor with AVX-512."""
import ctypes
import math
import os
import numpy as np

FORM = 'AB'.index(os.environ.get('FORM', 'A'))
LIB = ctypes.CDLL(os.environ['FIXED_ORDER']) if os.environ.get('FIXED_ORDER') else None
try:
    from math import fma
except ImportError:                             # Python before 3.13: the same number by exact fractions
    from fractions import Fraction

    def fma(a, b, c):
        s = Fraction(a) * Fraction(b) + Fraction(c)
        return s.numerator / s.denominator if s else a * b + c


def size(z):
    x, y = abs(float(z.real)), abs(float(z.imag))
    if math.inf in (x, y):
        return math.inf
    a, b = (y, x) if x < y else (x, y)
    if a == 0 or a != a or b != b:              # zero, or not a number
        return a + b
    e = math.frexp(a)[1]                        # both parts times 2^-e: nothing overflows, and no digit changes
    a, b = math.ldexp(a, -e), math.ldexp(b, -e)
    r = math.sqrt(fma(a, a, b * b) if a > 2 * b else fma(2 * b, a, (a - b) * (a - b)))
    return r * 2.0 ** (e // 2) * 2.0 ** (e - e // 2)


def root_py(z):
    x, y = float(z.real), float(z.imag)
    larger = math.sqrt(0.5 * (size(z) + abs(x)))
    other = abs(0.5 * (y / larger)) if larger else 0.0
    return complex(larger, math.copysign(other, y)) if x >= 0 else complex(other, math.copysign(larger, y))


def root(z):
    w = root_py(z)
    if float(z.real) == 0:                      # numpy gives the root of a purely imaginary number two equal parts
        w = complex(w.real, math.copysign(w.real, w.imag))
    return np.complex128(w)


def _at(a):
    return a.ctypes.data_as(ctypes.c_void_p)


def solve(A, b):
    """A x = b, one matrix and a vector, or many matrices with one right side each (.., N, 1)"""
    if LIB is None:
        return np.linalg.solve(A, b)
    A, x = np.ascontiguousarray(A, dtype=complex), np.array(b, dtype=complex, order='C')
    n = A.shape[-1]
    assert x.size * n == A.size
    if LIB.solution(x.size // n, n, _at(A), _at(x), FORM):
        raise np.linalg.LinAlgError('singular matrix')
    return x


def inv(A):
    if LIB is None:
        return np.linalg.inv(A)
    A = np.ascontiguousarray(A, dtype=complex)
    n, out = A.shape[-1], np.empty(A.shape, dtype=complex)
    if LIB.inverse(A.size // (n * n), n, _at(A), _at(out), FORM):
        raise np.linalg.LinAlgError('singular matrix')
    return out


def times(A, x):
    """matrix times vector"""
    if LIB is None:
        return A @ x
    A, x = np.ascontiguousarray(A, dtype=complex), np.ascontiguousarray(x, dtype=complex)
    out = np.empty(A.shape[0], dtype=complex)
    if LIB.times(A.shape[0], A.shape[1], _at(A), _at(x), _at(out), FORM):
        raise ValueError('size')
    return out
