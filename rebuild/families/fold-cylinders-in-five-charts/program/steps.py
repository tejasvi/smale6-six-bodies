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
"""steps.py: the floating-point steps behind the numbers of the small boxes, written out one by one.

The numbers were first computed with numpy, and their last digits depend on the order in which its library for linear algebra
(OpenBLAS 0.3.34) multiplies and adds. That order is written out here in single double-precision operations, so every machine
gives the same digits, whatever its processor. The library has two kinds of inner loops on the processors that were used:
    sky = True    with AVX-512
    sky = False   without it
and the table names the one for each file. fma(a, b, c) = a b + c with one rounding. Vectors and matrices are lists of complex numbers."""
from math import sqrt

try:
    from math import fma
except ImportError:                     # Python before 3.13: the same digits, much slower
    from fractions import Fraction

    def fma(a, b, c):
        if a == 0 or b == 0:
            return a * b + c
        r = Fraction(a) * Fraction(b) + Fraction(c)
        return r.numerator / r.denominator if r else 0.0


def fused(a, b):
    """a b as numpy forms it for arrays"""
    p, q, r, s = a.real, a.imag, b.real, b.imag
    return complex(fma(p, r, -(q * s)), fma(p, s, q * r))


def plain(a, b):
    """a b as numpy forms it for single numbers"""
    return a * b


def over(a, b):
    """a / b as numpy forms it for single numbers"""
    p, q, r, s = a.real, a.imag, b.real, b.imag
    if abs(r) >= abs(s):
        t = s / r
        u = 1.0 / (r + s * t)
        return complex((p + q * t) * u, (q - p * t) * u)
    t = r / s
    u = 1.0 / (s + r * t)
    return complex((p * t + q) * u, (q * t - p) * u)


# ---------------- products of matrices

def separate(a, b):
    """sum of a[k] b[k], its four real sums by themselves"""
    p = q = r = s = 0.0
    for (x, y), (u, v) in zip(a, b):
        p, q, r, s = fma(x, u, p), fma(y, v, q), fma(y, u, r), fma(x, v, s)
    return p - q, r + s


def imaginary_last(a, b):
    """sum of a[k] b[k] in alternating steps, b.imag last"""
    c = d = 0.0
    for (x, y), (u, v) in zip(a, b):
        c = fma(y, v, -fma(x, u, -c))
        d = fma(x, v, fma(y, u, d))
    return -c, d


def real_last(a, b):
    """sum of a[k] b[k] in alternating steps, b.real last"""
    c = d = 0.0
    for (x, y), (u, v) in zip(a, b):
        c = fma(x, u, -fma(y, v, -c))
        d = fma(y, u, fma(x, v, d))
    return c, d


def pairs(row):
    return [(z.real, z.imag) for z in row]


def product(A, B, sky):
    """A B: rows of A in groups of 6, 2 and 1, columns of B in groups of 4 and single ones"""
    A, columns = [pairs(r) for r in A], [pairs(c) for c in zip(*B)]
    n, four = len(A), len(columns) - len(columns) % 4
    out = [[] for _ in A]
    for i, c in enumerate(columns):
        for h, a in enumerate(A):
            if sky:
                s = separate if i < four else real_last
            else:
                s = imaginary_last if i < four and h < n - n % 6 else separate
            out[h].append(complex(*s(c, a)))
    return out


def times(A, x, sky):
    """A x for a vector x: the first entries of a row in two lanes, the last n mod 4 one by one"""
    n = len(x)
    m, x, out = n - n % 4, pairs(x), []
    for row in A:
        row = pairs(row)
        p = q = r = s = t = u = v = w = 0.0
        for l in range(0, m, 2):
            (a, b), (c, d) = row[l], x[l]
            p, q, r, s = fma(c, a, p), fma(c, b, q), fma(d, a, r), fma(d, b, s)
            (a, b), (c, d) = row[l + 1], x[l + 1]
            t, u, v, w = fma(c, a, t), fma(c, b, u), fma(d, a, v), fma(d, b, w)
        g, h = (t - w) + (p - s), (u + v) + (q + r)
        e = f = 0.0
        for l in range(m, n):
            (a, b), (c, d) = row[l], x[l]
            if sky:
                e, f = fma(a, c, -(b * d)) + e, fma(a, d, b * c) + f
            else:
                e, f = (a * c - b * d) + e, (a * d + b * c) + f
        out.append(complex(e + g, f + h))
    return out


# ---------------- the inverse of a matrix: LU factors with pivots, then the solution of L U X = P

def reciprocal(r, i, sky):
    if abs(r) >= abs(i):
        q = i / r
        d = 1.0 / (r * (fma(q, q, 1.0) if sky else 1.0 + q * q))
        return d, -q * d
    q = r / i
    d = 1.0 / (i * (fma(q, q, 1.0) if sky else 1.0 + q * q))
    return q * d, -d


def mul(a, b, sky):
    (x, y), (u, v) = a, b
    if sky:
        return fma(x, u, -(y * v)), fma(x, v, y * u)
    return x * u - y * v, x * v + y * u


def less(c, t, u):
    x, y = c[t]
    c[t] = x - u[0], y - u[1]


def factors(M, sky):
    """LU factors of a matrix with row exchanges, as columns and as rows, the exchanges and the reciprocals of the diagonal"""
    n = len(M)
    A = [pairs(c) for c in zip(*M)]                              # columns
    pivots = []
    for j, b in enumerate(A):
        for i, p in enumerate(pivots):
            b[i], b[p] = b[p], b[i]
        for i in range(j):
            x = (-b[i][0], -b[i][1])
            for t in range(i + 1, j):
                u = mul(x, A[i][t], sky)
                b[t] = (b[t][0] + u[0], b[t][1] + u[1])
        if j:
            four = n - (n - j) % 4
            for t in range(j, n):
                y = z = 0.0
                if t < four:
                    s = 0
                    while s < j:
                        g = 4 if j - s >= 4 else 2 if j - s >= 2 else 1
                        u = separate([A[c][t] for c in range(s, s + g)], b[s:s + g])
                        y, z, s = y + u[0], z + u[1], s + g
                else:
                    for c in range(j):
                        u = mul(A[c][t], b[c], sky)
                        y, z = y + u[0], z + u[1]
                less(b, t, (y, z))
        p = max(range(j, n), key=lambda t: (abs(b[t][0]) + abs(b[t][1]), -t))
        pivots.append(p)
        if p != j:
            for c in range(j + 1):
                A[c][j], A[c][p] = A[c][p], A[c][j]
        q = reciprocal(*b[j], False)
        for t in range(j + 1, n):
            b[t] = mul(q, b[t], False)
    return A, [[A[s][t] for s in range(n)] for t in range(n)], pivots, [reciprocal(*A[j][j], sky) for j in range(n)]


def solve(LU, X, sky):
    """the columns X (pairs of doubles) replaced by the solutions"""
    A, rows, pivots, diagonal = LU
    n = len(A)
    for i, p in enumerate(pivots):
        for c in X:
            c[i], c[p] = c[p], c[i]
    blocks, i = [], 0
    while i < n:
        g = 4 if n - i >= 4 else 2 if n - i >= 2 else 1
        blocks.append((i, i + g, separate if g == 4 or not sky else real_last))
        i += g
    for c in X:
        for low, high, s in blocks:
            if low:
                for t in range(low, high):
                    less(c, t, s(rows[t][:low], c[:low]))
            for k in range(low, high):
                v = c[k]
                for t in range(k + 1, high):
                    less(c, t, mul(v, A[k][t], sky))
        for low, high, s in reversed(blocks):
            if high < n:
                for t in range(low, high):
                    less(c, t, s(rows[t][high:], c[high:]))
            for k in range(high - 1, low - 1, -1):
                v = c[k] = mul(diagonal[k], c[k], sky)
                for t in range(low, k):
                    less(c, t, mul(v, A[k][t], sky))
    return X


def inverse(M, sky):
    n = len(M)
    X = solve(factors(M, sky), [[(1.0 if i == j else 0.0, 0.0) for i in range(n)] for j in range(n)], sky)
    return [[complex(*c[i]) for c in X] for i in range(n)]


def solution(M, v, sky):
    """x with M x = v"""
    return [complex(*t) for t in solve(factors(M, sky), [pairs(v)], sky)[0]]


def size(z):
    """|z| as numpy forms it for arrays"""
    a, b = abs(z.real), abs(z.imag)
    a, b = (a, b) if a >= b else (b, a)
    if a == 0.0:
        return 0.0
    q = b / a
    return a * sqrt(fma(q, q, 1.0))


def minus(M):
    return [[-z for z in r] for r in M]
