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
"""The steps of small_steps.c in plain Python, for a computer without a C compiler; the same last digits, slower.

sky = 1: as on processors with AVX-512, sky = 0: as on those without. fma(a, b, c) = a b + c with one rounding.
Complex numbers are pairs (real part, imaginary part), matrices are lists of rows."""
try:
    from math import fma
except ImportError:                     # Python before 3.13: exact, slower
    from fractions import Fraction

    def fma(a, b, c):
        if a == 0 or b == 0:
            return a * b + c
        r = Fraction(a) * Fraction(b) + Fraction(c)
        return r.numerator / r.denominator if r else a * b + c


def mul(a, b, f):
    if f:
        return fma(a[0], b[0], -(a[1] * b[1])), fma(a[0], b[1], a[1] * b[0])
    return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]


def rec(a, f):
    r, i = a
    if abs(r) >= abs(i):
        q = i / r
        d = 1. / (r * (fma(q, q, 1.) if f else 1. + q * q))
        return d, -q * d
    q = r / i
    d = 1. / (i * (fma(q, q, 1.) if f else 1. + q * q))
    return q * d, -d


def dot(a, b, form):
    """sum of a[s] b[s]: form 0 two separate sums, 1 fused steps in turn with b.r first, 2 with b.i first"""
    if form == 0:
        p = q = r = u = 0.
        for x, y in zip(a, b):
            p, q, r, u = fma(x[0], y[0], p), fma(x[1], y[1], q), fma(x[1], y[0], r), fma(x[0], y[1], u)
        return p - q, r + u
    c = d = 0.
    if form == 1:
        for x, y in zip(a, b):
            c = fma(x[1], y[1], -fma(x[0], y[0], -c))
            d = fma(x[0], y[1], fma(x[1], y[0], d))
        return -c, d
    for x, y in zip(a, b):
        c = fma(x[0], y[0], -fma(x[1], y[1], -c))
        d = fma(x[1], y[0], fma(x[0], y[1], d))
    return c, d


def blocks(n, most):
    out, i = [], 0
    while i < n:
        g = most
        while g > n - i:
            g //= 2
        out.append((i, i + g))
        i += g
    return out


def zlu(M, sky):
    n = len(M)
    A = [[M[i][j] for i in range(n)] for j in range(n)]          # columns
    piv = []
    for j in range(n):
        b = A[j]
        for i, p in enumerate(piv):
            b[i], b[p] = b[p], b[i]
        for i in range(j):
            x = (-b[i][0], -b[i][1])
            for t in range(i + 1, j):
                u = mul(x, A[i][t], sky)
                b[t] = (b[t][0] + u[0], b[t][1] + u[1])
        if j:
            for t in range(j, n):
                yr = yi = 0.
                if t < n - (n - j) % 4:
                    s = 0
                    while s < j:
                        g = 4 if j - s >= 4 else 2 if j - s >= 2 else 1
                        u = dot([A[c][t] for c in range(s, s + g)], b[s:s + g], 0)
                        yr, yi, s = yr + u[0], yi + u[1], s + g
                else:
                    for c in range(j):
                        u = mul(A[c][t], b[c], sky)
                        yr, yi = yr + u[0], yi + u[1]
                b[t] = (b[t][0] - yr, b[t][1] - yi)
        p, best = j, -1.
        for t in range(j, n):
            w = abs(b[t][0]) + abs(b[t][1])
            if w > best:
                best, p = w, t
        piv.append(p)
        if b[p] == (0., 0.):
            return None
        if p != j:
            for c in range(j + 1):
                A[c][j], A[c][p] = A[c][p], A[c][j]
        q = rec(b[j], 0)
        for t in range(j + 1, n):
            b[t] = mul(q, b[t], 0)
    return A, piv


def ztri(A, d, c, sky):
    n, B = len(c), blocks(len(c), 4)
    for lo, hi in B:
        f = 2 if sky and hi - lo < 4 else 0
        if lo:
            for t in range(lo, hi):
                u = dot([A[s][t] for s in range(lo)], c[:lo], f)
                c[t] = (c[t][0] - u[0], c[t][1] - u[1])
        for s in range(lo, hi):
            v = c[s] = mul((1., 0.), c[s], sky)
            for t in range(s + 1, hi):
                u = mul(v, A[s][t], sky)
                c[t] = (c[t][0] - u[0], c[t][1] - u[1])
    for lo, hi in reversed(B):
        f = 2 if sky and hi - lo < 4 else 0
        if hi < n:
            for t in range(lo, hi):
                u = dot([A[s][t] for s in range(hi, n)], c[hi:], f)
                c[t] = (c[t][0] - u[0], c[t][1] - u[1])
        for s in range(hi - 1, lo - 1, -1):
            v = c[s] = mul(d[s], c[s], sky)
            for t in range(lo, s):
                u = mul(v, A[s][t], sky)
                c[t] = (c[t][0] - u[0], c[t][1] - u[1])
    return c


def zsolve(M, f, sky):
    """x with M x = f, or None if M is singular"""
    z = zlu(M, sky)
    if z is None:
        return None
    A, piv = z
    d, c = [rec(A[i][i], sky) for i in range(len(M))], list(f)
    for i, p in enumerate(piv):
        c[i], c[p] = c[p], c[i]
    return ztri(A, d, c, sky)


def zinv(M, sky):
    z = zlu(M, sky)
    if z is None:
        return None
    A, piv = z
    n = len(M)
    d, X = [rec(A[i][i], sky) for i in range(n)], []
    for j in range(n):
        c = [(1. if i == j else 0., 0.) for i in range(n)]
        for i, p in enumerate(piv):
            c[i], c[p] = c[p], c[i]
        X.append(ztri(A, d, c, sky))
    return [[X[j][i] for j in range(n)] for i in range(n)]


def zproduct(A, B, sky):
    n, m = len(A), len(B[0])
    C, m4, j = [[None] * m for _ in range(n)], m - m % 4, 0
    cols = [[r[i] for r in B] for i in range(m)]
    while j < n:
        g = 6 if n - j >= 6 else 2 if n - j >= 2 else 1
        for i in range(m):
            f = (0 if i < m4 else 2) if sky else (1 if i < m4 and g >= 4 else 0)
            for h in range(j, j + g):
                C[h][i] = dot(cols[i], A[h], f)
        j += g
    return C


def ztimes(A, x, sky):
    k = len(x)
    m, out = k - k % 4, []
    for a in A:
        p, q = [[0., 0.], [0., 0.]], [[0., 0.], [0., 0.]]
        for i in range(m):
            e = i % 2
            p[e] = [fma(a[i][0], x[i][0], p[e][0]), fma(a[i][1], x[i][0], p[e][1])]
            q[e] = [fma(a[i][1], x[i][1], q[e][0]), fma(a[i][0], x[i][1], q[e][1])]
        r, s = (p[0][0] - q[0][0]) + (p[1][0] - q[1][0]), (p[0][1] + q[0][1]) + (p[1][1] + q[1][1])
        if m < k:
            u = v = 0.
            for i in range(m, k):
                w = mul(a[i], x[i], sky)
                u, v = (w[0], w[1]) if i == m else (u + w[0], v + w[1])
            r, s = (r + u, s + v) if m else (u, v)
        out.append((r, s))
    return out


def dgemv(m, n, A, c0, r0, x, y, y0, sky):
    m1 = m - m % 4
    for i in range(m):
        T = [A[c0 + k][r0 + i] for k in range(n)]
        if i >= m1:
            s = 0.
            for k in range(n):
                s = fma(T[k], x[k], s) if sky else s + T[k] * x[k]
            y[y0 + i] -= s
            continue
        k = 0
        while k + 4 <= n:
            if sky:
                y[y0 + i] -= fma(T[k + 3], x[k + 3], fma(T[k + 2], x[k + 2], fma(T[k], x[k], T[k + 1] * x[k + 1])))
            else:
                y[y0 + i] -= fma(T[k + 2], x[k + 2], T[k] * x[k]) + fma(T[k + 3], x[k + 3], T[k + 1] * x[k + 1])
            k += 4
        if k + 2 <= n:
            y[y0 + i] -= fma(T[k], x[k], T[k + 1] * x[k + 1]) if sky else T[k] * x[k] + T[k + 1] * x[k + 1]
            k += 2
        if k < n:
            y[y0 + i] -= T[k] * x[k]


def ddot(n, A, c0, r, x, sky):
    u = v = 0.
    n4 = n - n % 4
    for s in range(0, n4, 4):
        a, b, c, d = (A[c0 + s + e][r] for e in range(4))
        if sky:
            u += fma(a, x[s], c * x[s + 2])
            v += fma(b, x[s + 1], d * x[s + 3])
        else:
            u += a * x[s] + c * x[s + 2]
            v += b * x[s + 1] + d * x[s + 3]
    for s in range(n4, n):
        u = fma(A[c0 + s][r], x[s], u) if sky else u + A[c0 + s][r] * x[s]
    return u + v


def dgetf2(rows, r0, c0, n, A, piv, sky):
    m = rows - r0
    for j in range(min(n, m)):
        a = A[c0 + j]
        b = a[r0:]
        for i in range(j):
            q = piv[c0 + i] - r0
            b[i], b[q] = b[q], b[i]
        for i in range(1, j):
            b[i] -= ddot(i, A, c0, r0 + i, b, sky)
        if j:
            dgemv(m - j, j, A, c0, r0 + j, b[:j], b, j, sky)
        p, w = j, -1.
        for t in range(j, m):
            if abs(b[t]) > w:
                w, p = abs(b[t]), t
        piv[c0 + j] = p + r0
        a[r0:] = b
        if b[p] == 0:
            return False
        if p != j:
            for c in range(j + 1):
                e = A[c0 + c]
                e[r0 + j], e[r0 + p] = e[r0 + p], e[r0 + j]
        h = 1. / a[r0 + j]
        for t in range(j + 1, m):
            a[r0 + t] *= h
    return True


def dgetrf(rows, r0, c0, n, A, piv, sky):
    bl = (n // 2 + 1) // 2 * 2 if sky else 0
    if bl <= 4:
        return dgetf2(rows, r0, c0, n, A, piv, sky)
    for j in range(0, n, bl):
        jb = min(n - j, bl)
        R, C, B = r0 + j, c0 + j, blocks(jb, 16)
        if not dgetrf(rows, R, C, jb, A, piv, sky):
            return False
        for c in range(c0, c0 + n):
            if c < C or c >= C + jb:
                a = A[c]
                for i in range(jb):
                    a[R + i], a[piv[C + i]] = a[piv[C + i]], a[R + i]
        for c in range(C + jb, c0 + n):
            b = A[c]
            for lo, hi in B:
                if lo:
                    for t in range(lo, hi):
                        u = 0.
                        for s in range(lo):
                            u = fma(A[C + s][R + t], b[R + s], u)
                        b[R + t] -= u
                for s in range(lo, hi):
                    for t in range(s + 1, hi):
                        b[R + t] = fma(-b[R + s], A[C + s][R + t], b[R + t])
            for t in range(jb, rows - R):
                u = 0.
                for s in range(jb):
                    u = fma(A[C + s][R + t], b[R + s], u)
                b[R + t] -= u
    return True


def dsolve(M, f, sky):
    """x with M x = f for a real matrix of up to 14 rows, or None if it is singular"""
    n = len(f)
    A, x, piv = [[M[i][j] for i in range(n)] for j in range(n)], list(f), [0] * n
    if not dgetrf(n, 0, 0, n, A, piv, sky):
        return None
    for i in range(n):
        x[i], x[piv[i]] = x[piv[i]], x[i]
    for i in range(n):
        for t in range(i + 1, n):
            x[t] = fma(-x[i], A[i][t], x[t]) if sky else x[t] + -x[i] * A[i][t]
    for i in range(n - 1, -1, -1):
        x[i] /= A[i][i]
        for t in range(i):
            x[t] = fma(-x[i], A[i][t], x[t]) if sky else x[t] + -x[i] * A[i][t]
    return x
