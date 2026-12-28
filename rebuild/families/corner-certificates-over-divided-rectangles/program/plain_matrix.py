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
"""plain_matrix.py: inverse and product of small complex matrices, written out in single double-precision operations; it stands in for numpy in
corner_chart_v1.py, so that the last digits do not depend on the processor.

Every record holds an approximate inverse, and its last digits are part of our texts. They were calculated with numpy, whose library (OpenBLAS 0.3)
takes other routines on other processors. The two kinds that occur are written out here step by step:
  SKY = True    as on processors with AVX-512 (the library calls them SkylakeX)
  SKY = False   as on processors without it (Haswell)
fma(a, b, c) = a b + c with one rounding. The functions take matrices as lists of rows of pairs (real part, imaginary part); the class Matrix at the
end gives them the form in which corner_chart_v1.py uses numpy."""
try:
    from math import fma
except ImportError:                     # Python before 3.13: exact fractions, the same digits
    from fractions import Fraction

    def fma(a, b, c):
        if a == 0 or b == 0:
            return a * b + c
        r = Fraction(a) * Fraction(b) + Fraction(c)
        return r.numerator / r.denominator if r else a * b + c

SKY = False


def mul(a, b, sky):
    """one complex product as the library's C code forms it"""
    if sky:
        return fma(a[0], b[0], -(a[1] * b[1])), fma(a[0], b[1], a[1] * b[0])
    return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]


def dot(a, b, form):
    """sum of a[k] b[k]: form 0 two separate sums, 1 alternating fused steps with b.re first, 2 with b.im first"""
    if form == 0:
        p = q = r = s = None
        for x, y in zip(a, b):
            if p is None:
                p, q, r, s = x[0] * y[0], x[1] * y[1], x[1] * y[0], x[0] * y[1]
            else:
                p, q, r, s = fma(x[0], y[0], p), fma(x[1], y[1], q), fma(x[1], y[0], r), fma(x[0], y[1], s)
        return p - q, r + s
    c = d = 0.0
    if form == 1:
        for x, y in zip(a, b):
            c = fma(x[1], y[1], -fma(x[0], y[0], -c))
            d = fma(x[0], y[1], fma(x[1], y[0], d))
        return -c, d
    for x, y in zip(a, b):
        c = fma(x[0], y[0], -fma(x[1], y[1], -c))
        d = fma(x[1], y[0], fma(x[0], y[1], d))
    return c, d


def form(row, rows, cols, sky):
    """which form the kernel takes for a row of a block of rows, when cols columns are worked on together"""
    four = row < rows - rows % 4
    return (0 if four else 2) if sky else (1 if four and cols >= 4 else 0)


def product(A, B, sky):
    """A @ B for matrices stored by rows: the library sees the transposed problem"""
    n, k, m = len(A), len(B), len(B[0])
    if m < 2 or n < 2:
        raise ValueError('for a single row or column the library takes another routine')
    out = [[None] * m for _ in range(n)]
    j = 0
    while j < n:                        # rows of A in groups of 6, then 2, then 1
        g = 6 if n - j >= 6 else 2 if n - j >= 2 else 1
        for i in range(m):
            f, col = form(i, m, g, sky), [B[t][i] for t in range(k)]
            for h in range(j, j + g):
                out[h][i] = dot(col, A[h], f)
        j += g
    return out


def reciprocal(a, sky):
    r, i = a
    if abs(r) >= abs(i):
        q = i / r
        d = 1.0 / (r * (fma(q, q, 1.0) if sky else 1.0 + q * q))
        return d, -q * d
    q = r / i
    d = 1.0 / (i * (fma(q, q, 1.0) if sky else 1.0 + q * q))
    return q * d, -d


def inverse(M, sky):
    n = len(M)
    A = [[M[i][j] for i in range(n)] for j in range(n)]          # columns
    piv = []
    for j in range(n):                                           # LU factors, column by column
        b = A[j]
        for i, p in enumerate(piv):
            b[i], b[p] = b[p], b[i]
        for i in range(j):
            x = (-b[i][0], -b[i][1])
            for t in range(i + 1, j):
                u = mul(x, A[i][t], sky)
                b[t] = (b[t][0] + u[0], b[t][1] + u[1])
        if j:
            m = n - j
            for t in range(j, n):
                if t < n - m % 4:
                    yr = yi = 0.0
                    s = 0
                    while s < j:
                        g = 4 if j - s >= 4 else 2 if j - s >= 2 else 1
                        u = dot([A[c][t] for c in range(s, s + g)], b[s:s + g], 0)
                        yr, yi, s = yr + u[0], yi + u[1], s + g
                else:
                    yr = yi = 0.0
                    for c in range(j):
                        u = mul(A[c][t], b[c], sky)
                        yr, yi = yr + u[0], yi + u[1]
                b[t] = (b[t][0] - yr, b[t][1] - yi)
        p = max(range(j, n), key=lambda t: (abs(b[t][0]) + abs(b[t][1]), -t))
        piv.append(p)
        if p != j:
            for c in range(j + 1):
                A[c][j], A[c][p] = A[c][p], A[c][j]
        q = reciprocal(b[j], False)
        for t in range(j + 1, n):
            b[t] = mul(q, b[t], False)
    X = [[(1.0 if i == j else 0.0, 0.0) for i in range(n)] for j in range(n)]
    for i, p in enumerate(piv):
        for c in X:
            c[i], c[p] = c[p], c[i]
    diag = [reciprocal(A[j][j], sky) for j in range(n)]
    blocks = []
    i = 0
    while i < n:
        g = 4 if n - i >= 4 else 2 if n - i >= 2 else 1
        blocks.append((i, i + g))
        i += g
    for c in X:                                                  # L y = b, then U x = y, in blocks of rows
        for lo, hi in blocks:
            if lo:
                for t in range(lo, hi):
                    u = dot([A[s][t] for s in range(lo)], c[:lo], 0 if hi - lo == 4 or not sky else 2)
                    c[t] = (c[t][0] - u[0], c[t][1] - u[1])
            for s in range(lo, hi):
                v = mul((1.0, 0.0), c[s], sky)
                c[s] = v
                for t in range(s + 1, hi):
                    u = mul(v, A[s][t], sky)
                    c[t] = (c[t][0] - u[0], c[t][1] - u[1])
        for lo, hi in reversed(blocks):
            if hi < n:
                for t in range(lo, hi):
                    u = dot([A[s][t] for s in range(hi, n)], c[hi:], 0 if hi - lo == 4 or not sky else 2)
                    c[t] = (c[t][0] - u[0], c[t][1] - u[1])
            for s in range(hi - 1, lo - 1, -1):
                v = mul(diag[s], c[s], sky)
                c[s] = v
                for t in range(lo, s):
                    u = mul(v, A[s][t], sky)
                    c[t] = (c[t][0] - u[0], c[t][1] - u[1])
    return [[X[j][i] for j in range(n)] for i in range(n)]


class Matrix:
    """a matrix of complex numbers with the operations that the program asks of numpy"""

    def __init__(self, rows):
        self.rows = [list(r) for r in rows]

    def __getitem__(self, ij):
        return self.rows[ij[0]][ij[1]]

    def __neg__(self):
        return Matrix([[-v for v in r] for r in self.rows])

    def __sub__(self, other):
        return Matrix([[a - b for a, b in zip(r, s)] for r, s in zip(self.rows, other.rows)])

    def __truediv__(self, d):           # numpy multiplies by the rounded reciprocal
        e = 1.0 / d
        return Matrix([[complex(v.real * e, v.imag * e) for v in r] for r in self.rows])

    def __matmul__(self, other):
        return Matrix([[complex(*v) for v in r] for r in product(pairs(self), pairs(other), SKY)])

    @property
    def real(self):
        return Matrix([[v.real for v in r] for r in self.rows])

    @property
    def imag(self):
        return Matrix([[v.imag for v in r] for r in self.rows])


def pairs(m):
    return [[(v.real, v.imag) for v in r] for r in m.rows]


def array(rows, dtype=complex):
    return Matrix(rows)


def block(parts):
    """the rows of a matrix that is put together from parts"""
    return [sum((list(m.rows[i]) for m in line), []) for line in parts for i in range(len(line[0].rows))]


class linalg:
    @staticmethod
    def inv(m):
        return Matrix([[complex(*v) for v in r] for r in inverse(pairs(m), SKY)])
