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
"""homotopy_roots of pole_cert.py in single double-precision operations: the numbers that numpy and OpenBLAS give on a processor with AVX-512, on every processor.

The endpoints only start Newton's method with 50 digits, so their last bits do not change a root. But two mirror solutions have the same size, and which of them the sorting
puts first hangs on the last rounding, and so on these bits. numpy fuses the first product of a complex multiplication where the processor can; OpenBLAS solves small systems in
the steps written out below (n = 4). fma(a, b, c) = a b + c with one rounding. The linear solve is the one of small_matrices.py (made for all sizes from 2 to 8), cut to size 4."""
import math
try:
    from math import fma
except ImportError:                     # Python before 3.13: exact, slower
    from fractions import Fraction

    def fma(a, b, c):
        if a == 0 or b == 0:
            return a * b + c
        r = Fraction(a) * Fraction(b) + Fraction(c)
        return r.numerator / r.denominator if r else a * b + c


def mul(a, b):
    """a b as the library forms it: the products with the real part of a are fused"""
    return fma(a[0], b[0], -(a[1] * b[1])), fma(a[0], b[1], a[1] * b[0])


def low(a, b):
    """a b in plain operations"""
    return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]


def dot0(p, q):
    """sum of p[k] q[k], four separate sums with fused steps"""
    x, y = p[0], q[0]
    a, b, c, d = x[0] * y[0], x[1] * y[1], x[1] * y[0], x[0] * y[1]
    for x, y in zip(p[1:], q[1:]):
        a, b, c, d = fma(x[0], y[0], a), fma(x[1], y[1], b), fma(x[1], y[0], c), fma(x[0], y[1], d)
    return a - b, c + d


def reciprocal(a, fused):
    r, i = a
    if abs(r) >= abs(i):
        q = i / r
        d = 1.0 / (r * (fma(q, q, 1.0) if fused else 1.0 + q * q))
        return d, -q * d
    q = r / i
    d = 1.0 / (i * (fma(q, q, 1.0) if fused else 1.0 + q * q))
    return q * d, -d


def solve(M, v):
    """numpy.linalg.solve for a system of four equations (rows of pairs) and one right side; None where the matrix is singular"""
    A = [[M[i][j] for i in range(4)] for j in range(4)]          # columns
    piv = []
    for j in range(4):
        b = A[j]
        for i, p in enumerate(piv):
            b[i], b[p] = b[p], b[i]
        for i in range(j):
            x = (-b[i][0], -b[i][1])
            for t in range(i + 1, j):
                u = mul(x, A[i][t])
                b[t] = (b[t][0] + u[0], b[t][1] + u[1])
        if j:
            m = 4 - j                                            # fewer than four rows are left: one product after the other
            for t in range(j, 4):
                yr = yi = 0.0
                for c in range(j):
                    u = mul(A[c][t], b[c])
                    yr, yi = yr + u[0], yi + u[1]
                b[t] = (b[t][0] - yr, b[t][1] - yi)
        p = max(range(j, 4), key=lambda t: (abs(b[t][0]) + abs(b[t][1]), -t))
        piv.append(p)
        if p != j:
            for c in range(j + 1):
                A[c][j], A[c][p] = A[c][p], A[c][j]
        if b[j] == (0.0, 0.0):
            return None
        q = reciprocal(b[j], False)
        for t in range(j + 1, 4):
            b[t] = low(q, b[t])
    c = list(v)
    for i, p in enumerate(piv):
        c[i], c[p] = c[p], c[i]
    for s in range(4):                                           # L y = c
        w = mul((1.0, 0.0), c[s])
        c[s] = w
        for t in range(s + 1, 4):
            u = mul(w, A[s][t])
            c[t] = (c[t][0] - u[0], c[t][1] - u[1])
    for s in range(3, -1, -1):                                   # U x = y
        w = mul(reciprocal(A[s][s], True), c[s])
        c[s] = w
        for t in range(s):
            u = mul(w, A[s][t])
            c[t] = (c[t][0] - u[0], c[t][1] - u[1])
    return c


def norm(v):
    return math.sqrt(math.fsum(a * a for z in v for a in z))


def homotopy_roots(m, A, B):
    """as in pole_cert.py: endpoints of the 16 paths of H = (1 - t) g G + t F, a list of lists of four complex numbers"""
    m0, m1, m2 = ((z.real, z.imag) for z in (complex(m[0]), complex(m[1]), complex(m[2])))
    Ac, Bc = ((z.real, z.imag) for z in (complex(A), complex(B)))
    g = (0.7316, 0.6817)
    add = lambda a, b: (a[0] + b[0], a[1] + b[1])
    sub = lambda a, b: (a[0] - b[0], a[1] - b[1])
    neg = lambda a: (-a[0], -a[1])
    sc = lambda t, a: (t * a[0], t * a[1])
    Am2, Bm2, Am0, Bm1 = low(Ac, m2), low(Bc, m2), low(Ac, m0), low(Bc, m1)

    def F(y):
        q = [low(z, z) for z in y]
        return [sub(q[0], add(add(low(m0, y[1]), low(m1, y[2])), low(m2, y[3]))), sub(q[1], add(add(y[0], low(m1, y[2])), low(Am2, y[3]))),
                sub(q[2], add(add(y[0], low(m0, y[1])), low(Bm2, y[3]))), sub(q[3], add(add(y[0], low(Am0, y[1])), low(Bm1, y[2])))]

    one = (-1.0, 0.0)
    J0 = [[None, neg(m0), neg(m1), neg(m2)], [one, None, neg(m1), neg(Am2)], [one, neg(m0), None, neg(Bm2)], [one, neg(Am0), neg(Bm1), None]]

    def H(y, t):
        c, f = sc(1 - t, g), F(y)
        return [add(mul(c, (u[0] - 1, u[1])), sc(t, v)) for u, v in zip([mul(z, z) for z in y], f)]

    def Hy(y, t):
        c = sc(1 - t, g)
        return [[add(mul(c, sc(2.0, y[i])), sc(t, sc(2.0, y[i]))) if i == j else sc(t, J0[i][j]) for j in range(4)] for i in range(4)]

    def Ht(y):
        c, f = neg(g), F(y)
        return [add(mul(c, (u[0] - 1, u[1])), v) for u, v in zip([mul(z, z) for z in y], f)]

    out = []
    for s in range(16):
        y = [(1.0 if (s >> i) & 1 else -1.0, 0.0) for i in range(4)]
        t, dt, ok = 0.0, 0.02, True
        for _ in range(20000):
            if t >= 1.0:
                break
            dt = min(dt, 1.0 - t)
            conv = False
            v = solve(Hy(y, t), [neg(z) for z in Ht(y)])
            if v is not None:
                z0 = [add(a, sc(dt, b)) for a, b in zip(y, v)]
                y1, t1 = z0, t + dt
                for _ in range(4):
                    d = solve(Hy(y1, t1), [neg(z) for z in H(y1, t1)])
                    if d is None:
                        break
                    y1 = [add(a, b) for a, b in zip(y1, d)]
                    if norm(d) < 1e-11 * (1 + norm(y1)):
                        conv = True
                        break
            if conv and norm([sub(a, b) for a, b in zip(y1, z0)]) < 0.1 * (1 + norm(y1)):
                y, t = y1, t1
                dt = min(dt * 1.6, 0.1)
            else:
                dt *= 0.5
                if dt < 1e-12:
                    ok = False
                    break
            if norm(y) > 1e8:
                ok = False
                break
        if ok and t >= 1.0:
            out.append([complex(*z) for z in y])
    return out
