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
# NOTICE.  This file was written for these texts, but the order of its operations is that of routines of LAPACK (https://github.com/Reference-LAPACK/lapack), so that the last digits are theirs.
# Changed: written in another language, for small matrices, without the guards against overflow.  The notice of LAPACK:
#
# Copyright (c) 1992-2023 The University of Tennessee and The University
#                         of Tennessee Research Foundation.  All rights
#                         reserved.
# Copyright (c) 2000-2023 The University of California Berkeley. All
#                         rights reserved.
# Copyright (c) 2006-2023 The University of Colorado Denver.  All rights
#                         reserved.
#
# Redistribution and use in source and binary forms, with or without
# modification, are permitted provided that the following conditions are
# met:
#
# - Redistributions of source code must retain the above copyright
#   notice, this list of conditions and the following disclaimer.
#
# - Redistributions in binary form must reproduce the above copyright
#   notice, this list of conditions and the following disclaimer listed
#   in this license in the documentation and/or other materials
#   provided with the distribution.
#
# - Neither the name of the copyright holders nor the names of its
#   contributors may be used to endorse or promote products derived from
#   this software without specific prior written permission.
#
# The copyright holders provide no reassurances that the source code
# provided does not infringe any patent, copyright, or any other
# intellectual property rights of third parties.  The copyright holders
# disclaim any liability to any recipient for claims brought against
# recipient by any third party for infringement of that parties
# intellectual property rights.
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
"""plain_matrices.py: small complex matrices, and one least squares problem, written out in single double precision operations.

The certificates hold the last digits that numpy gave with its linear algebra library (OpenBLAS 0.3.3x, LAPACK).  These digits depend on
the routines that the library takes for a processor.  The two forms that were used are written out here step by step, so that every
processor gives them:
  sky = True    as on processors with AVX-512             (form "a")
  sky = False   as on processors with AVX2 but without it (form "c")
fma(a, b, c) = a b + c with one rounding.  Matrices are lists of rows of pairs (real part, imaginary part).
"""
import json
import os

try:
    from math import fma
except ImportError:                     # Python before 3.13
    fma = None
# three sums whose exact value lies half way between two doubles, which some C libraries round wrongly on processors without the
# instruction, and one that comes out as 0 when the product is rounded first
CASES = (("-0x1.be6c378p+16", "-0x1.1d278p-33", "0x1.3fb35679e624ap-6", "0x1.3ff17ee555a6ap-6"),
         ("-0x1.0cc93dd8p+17", "-0x1.cba8p-22", "0x1.f599a33bcb293p+6", "0x1.f5d5f6e28984ep+6"),
         ("0x1.b82d878p-32", "-0x1.af478p-12", "0x1.8321102ad6f3p-33", "0x1.82c45e37dbf8p-33"),
         ("0x1.999999999999ap-4", "0x1.4p+3", "-0x1p+0", "0x1p-54"))
CASES = [[float.fromhex(z) for z in t] for t in CASES]
if fma is None or any(fma(a, b, c) != r for a, b, c, r in CASES):        # then exact with fractions, slower
    from fractions import Fraction

    def fma(a, b, c):
        if a == 0 or b == 0:
            return a * b + c
        r = Fraction(a) * Fraction(b) + Fraction(c)
        return r.numerator / r.denominator if r else a * b + c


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


def factor(M, sky):
    """the factors L and U by columns, with the row exchanges"""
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
    return A, piv


def solve(M, v, sky):
    """numpy.linalg.solve for one right side (a list of pairs)"""
    A, piv = factor(M, sky)
    c = list(v)
    for i, p in enumerate(piv):
        c[i], c[p] = c[p], c[i]
    return back(A, c, sky)


def back(A, c, sky):
    """L y = c, then U x = y, in blocks of 4, 2 and 1 rows"""
    n = len(c)
    diag = [reciprocal(A[j][j], sky) for j in range(n)]
    blocks = []
    i = 0
    while i < n:
        g = 4 if n - i >= 4 else 2 if n - i >= 2 else 1
        blocks.append((i, i + g))
        i += g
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
    return c


def times(A, x, sky):
    """A @ x for a matrix by rows and one column x"""
    n = len(x)
    m = n - n % 4
    out = []
    for a in A:
        p = [[0.0, 0.0], [0.0, 0.0]]
        q = [[0.0, 0.0], [0.0, 0.0]]
        for i in range(m):
            l = i % 2
            p[l] = [fma(a[i][0], x[i][0], p[l][0]), fma(a[i][1], x[i][0], p[l][1])]
            q[l] = [fma(a[i][1], x[i][1], q[l][0]), fma(a[i][0], x[i][1], q[l][1])]
        r = (p[0][0] - q[0][0]) + (p[1][0] - q[1][0])
        s = (p[0][1] + q[0][1]) + (p[1][1] + q[1][1])
        if m < n:
            u = v = None
            for i in range(m, n):
                w = mul(a[i], x[i], sky)
                u, v = w if u is None else (u + w[0], v + w[1])
            r, s = (r + u, s + v) if m else (u, v)
        out.append((r, s))
    return out


def inverse(M, sky):
    n = len(M)
    A, piv = factor(M, sky)
    X = [[(1.0 if i == j else 0.0, 0.0) for i in range(n)] for j in range(n)]
    for i, p in enumerate(piv):
        for c in X:
            c[i], c[p] = c[p], c[i]
    X = [back(A, c, sky) for c in X]
    return [[X[j][i] for j in range(n)] for i in range(n)]


def conj_mul(a, b, sky):
    """conj(a) b as the library's C code forms it"""
    if sky:
        return fma(a[0], b[0], a[1] * b[1]), fma(a[0], b[1], -(a[1] * b[0]))
    return a[0] * b[0] + a[1] * b[1], a[0] * b[1] - a[1] * b[0]


def conj_dot(c, v, sky):
    """sum of conj(c[i]) v[i]: four products at a time in two lanes, the last n % 4 one after the other"""
    n = len(v)
    m = n - n % 4
    r = s = 0.0
    if m:
        p = [0.0] * 8
        for i in range(m):
            l = 4 * (i % 2)
            a, b = c[i], v[i]
            p[l] = fma(a[0], b[0], p[l])
            p[l + 1] = fma(a[1], b[0], p[l + 1])
            p[l + 2] = fma(a[0], b[1], p[l + 2])
            p[l + 3] = fma(a[1], b[1], p[l + 3])
        r = (p[3] + p[0]) + (p[7] + p[4])
        s = (p[2] - p[1]) + (p[6] - p[5])
    if m < n:
        t = None
        for i in range(m, n):
            w = conj_mul(c[i], v[i], sky)
            t = w if t is None else (t[0] + w[0], t[1] + w[1])
        r, s = (r + t[0], s + t[1])
    return r, s


def reflect(cols, lo, v, tau, sky):
    """C = C - tau (1, v) ((1, v)^H C) for the rows lo, lo + 1, .. of every column; the first row goes by itself"""
    if tau == (0.0, 0.0):
        return
    n = len(v)
    while n and v[n - 1] == (0.0, 0.0):          # the library leaves the zeros at the end out
        n -= 1
    m = n - n % 16
    a, b = -tau[0], -tau[1]
    for c in cols:
        if not n:
            c[lo] = mul((1.0 - tau[0], b), c[lo], False)
            continue
        w = conj_dot(c[lo + 1:lo + 1 + n], v[:n], sky)
        w = (w[0] + c[lo][0], w[1] - c[lo][1])
        u = mul(tau, (w[0], -w[1]), False)
        c[lo] = (c[lo][0] - u[0], c[lo][1] - u[1])
        if sky:
            x, y = fma(a, w[0], b * w[1]), fma(-a, w[1], b * w[0])
        else:
            x, y = a * w[0] + b * w[1], -a * w[1] + b * w[0]
        for i in range(n):
            (p, q), (r, s) = v[i], c[lo + 1 + i]
            if i < m:
                c[lo + 1 + i] = (fma(-y, q, fma(x, p, r)), fma(y, p, fma(x, q, s)))
            else:
                u = mul((x, y), (p, q), sky)
                c[lo + 1 + i] = (r + u[0], s + u[1])


def chain(a, b):
    s = 0.0
    for x, y in zip(a, b):
        s = fma(x, y, s)
    return s


TABLE = {}


def table(form):
    """the factors of the one matrix of the least squares problem (25 points, 9 monomials), as the library finds them"""
    if not TABLE:
        with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "least_squares.json")) as f:
            raw = json.load(f)
        x = float.fromhex
        pair = lambda z: (x(z[0]), x(z[1]))
        for k, d in raw.items():
            t = {q: [([pair(z) for z in v], pair(u)) for v, u in d[q]] for q in ("first", "second", "third")}
            for q in ("left", "right"):
                t[q] = [[x(z) for z in r] for r in d[q]]
            t["inverse"] = [1.0 / x(z) for z in d["values"]]
            t["scale"] = 1.0 / x(d["scale"])
            TABLE[k] = t
    return TABLE[form]


def least_squares(columns, form):
    """numpy.linalg.lstsq for that matrix; columns: the right sides, 25 pairs each; gives 9 pairs for each of them"""
    T = table(form)
    sky = form == "a"
    C = [list(c) for c in columns]
    for i, (v, tau) in enumerate(T["first"]):
        reflect(C, i, v, tau, sky)
    for i, (v, tau) in enumerate(T["second"]):
        reflect(C, i, v, tau, sky)
    out = []
    for c in C:
        parts = []
        for h in (0, 1):
            b = [z[h] for z in c[:9]]
            b = [chain(u, b) * f for u, f in zip(T["left"], T["inverse"])]
            parts.append([chain(u, b) * T["scale"] for u in T["right"]])
        out.append(list(zip(*parts)))
    for i in range(7, -1, -1):
        v, tau = T["third"][i]
        reflect(out, i + 1, v, tau, sky)
    return out
