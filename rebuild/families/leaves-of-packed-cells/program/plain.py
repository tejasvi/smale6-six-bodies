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
# The length of a complex number is formed after C. F. Borges, An Improved Algorithm for hypot(a,b), arXiv:1904.09481 (2019), as the GNU C Library does it.
"""plain.py: the numbers of one leaf out of its box and of the solution at its centre, in plain double steps.
The seven equations are followed over a small box in two parameters: a cubic polynomial model of the solution, and an approximate inverse of the matrix of derivatives whose entries are
linear polynomials. The certificates hold the last digits that numpy gave for this with the library OpenBLAS, on two kinds of processors (sky = True: with AVX-512; sky = False: AVX2).
Here every step of numpy and of the library is written out: no numpy, no setting, the same digits on every machine. Complex numbers are pairs (real part, imaginary part).
fma(a, b, c) = a b + c with one rounding (in Python's math since 3.13; before that exact fractions take its place, slower)."""
import math
from small_inverse import fma, inverse, product
def mul(a, b): return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]
def add(a, b): return a[0] + b[0], a[1] + b[1]
def sub(a, b): return a[0] - b[0], a[1] - b[1]
def neg(a): return -a[0], -a[1]
def rl(r, a): return r * a[0], r * a[1]
def ti(a): return -a[1], a[0]                       # i a
def pmul(a, b):
    """product of two polynomials in two parameters, terms 1, u, v, u^2, uv, v^2, u^3, u^2 v, u v^2, v^3, cut off at degree 1, 2 or 3 (3, 6 or 10 terms); each sum from left to right"""
    r = []
    for T in TERMS[:len(a)]:
        i, j = T[0]; x, y = a[i], b[j]; p = x[0] * y[0] - x[1] * y[1]; q = x[0] * y[1] + x[1] * y[0]
        for i, j in T[1:]: x, y = a[i], b[j]; p += x[0] * y[0] - x[1] * y[1]; q += x[0] * y[1] + x[1] * y[0]
        r.append((p, q))
    return r
TERMS = [[(0, 0)], [(0, 1), (1, 0)], [(0, 2), (2, 0)], [(0, 3), (1, 1), (3, 0)], [(0, 4), (1, 2), (2, 1), (4, 0)], [(0, 5), (2, 2), (5, 0)], [(0, 6), (1, 3), (3, 1), (6, 0)],
         [(0, 7), (1, 4), (2, 3), (3, 2), (4, 1), (7, 0)], [(0, 8), (1, 5), (2, 4), (4, 2), (5, 1), (8, 0)], [(0, 9), (2, 5), (5, 2), (9, 0)]]
def padd(a, b): return [(x[0] + y[0], x[1] + y[1]) for x, y in zip(a, b)]
def psub(a, b): return [(x[0] - y[0], x[1] - y[1]) for x, y in zip(a, b)]
def pneg(a): return [(-x[0], -x[1]) for x in a]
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
def centre(z, x2, x3):
    """values of the seven equations and the matrix of their derivatives at one point"""
    W2, W3, v02, v12, v03, v13, v23 = z; X2, X3 = (x2, 0.0), (x3, 0.0); o = (0.0, 0.0)
    I2, M2, I3, M3 = (0.0 - x2, 1.0), (-0.0 - x2, -1.0), (0.0 - x3, 1.0), (-0.0 - x3, -1.0); x23 = x2 - x3; X23 = (x23, 0.0)
    L02 = mul(I2, sub((0.0, 1.0), W2)); L12 = mul(M2, sub((-0.0, -1.0), W2)); L03 = mul(I3, sub((0.0, 1.0), W3)); L13 = mul(M3, sub((-0.0, -1.0), W3)); L23 = mul(X23, sub(W2, W3))
    q02, q12, q03, q13, q23 = mul(v02, v02), mul(v12, v12), mul(v03, v03), mul(v13, v13), mul(v23, v23); a, b, c, d, e = mul(q02, v02), mul(q12, v12), mul(q03, v03), mul(q13, v13), mul(q23, v23)
    A = add(sub(sub(W2, W3), X2), X3); B = sub(mul(X3, W2), mul(X2, W3)); iB = mul((0.0, 1.0), B); d0 = mul((0.5, 0.0), sub(A, iB)); d1 = mul((0.5, 0.0), add(A, iB)); N = sub(mul(d1, a), mul(d0, b))
    S = sub(sub(add(a, d), e), (1.0, 0.0)); g = sub(mul(a, d), e); f = (4.0, 0.0)
    F = [add(mul(q02, L02), f), add(mul(q12, L12), f), add(mul(q03, L03), f), add(mul(q13, L13), f), add(mul(q23, L23), f), sub(mul(d1, sub(a, c)), mul(d0, sub(b, d))), sub(mul(iB, g), mul(N, S))]
    h = lambda p: (0.5 * p[0], 0.5 * p[1]); e02, e03 = h((1.0, -x3)), h((-1.0, x2)); e12, e13 = h((1.0, x3)), h((-1.0, -x2)); k2, k3 = (0.0, x3), (0.0, -x2)
    n2 = sub(mul(e12, a), mul(e02, b)); n3 = sub(mul(e13, a), mul(e03, b)); three = (3.0, 0.0); two = (2.0, 0.0); J = [[o] * 7 for _ in range(7)]
    J[0][0] = mul(neg(q02), I2); J[0][2] = mul(mul(two, v02), L02); J[1][0] = mul(neg(q12), M2); J[1][3] = mul(mul(two, v12), L12)
    J[2][1] = mul(neg(q03), I3); J[2][4] = mul(mul(two, v03), L03); J[3][1] = mul(neg(q13), M3); J[3][5] = mul(mul(two, v13), L13)
    t = mul(q23, X23); J[4][0] = t; J[4][1] = neg(t); J[4][6] = mul(mul(two, v23), L23)
    J[5][0] = sub(mul(e12, sub(a, c)), mul(e02, sub(b, d))); J[5][1] = sub(mul(e13, sub(a, c)), mul(e03, sub(b, d)))
    J[5][2] = mul(mul(d1, three), q02); J[5][3] = mul(mul(neg(d0), three), q12); J[5][4] = mul(mul(neg(d1), three), q03); J[5][5] = mul(mul(d0, three), q13)
    J[6][0] = sub(mul(k2, g), mul(n2, S)); J[6][1] = sub(mul(k3, g), mul(n3, S)); J[6][2] = mul(mul(sub(sub(mul(iB, d), mul(d1, S)), N), three), q02)
    J[6][3] = mul(mul(mul(d0, S), three), q12); J[6][5] = mul(mul(sub(mul(iB, a), N), three), q13); J[6][6] = mul(mul(sub(N, iB), three), q23)
    return F, J
def slopes(z, x2, x3):
    """the matrix of derivatives along the model, terms of degree 1 (coefficients of u and of v)"""
    W2, W3, v02, v12, v03, v13, v23 = [t[:3] for t in z]; x2, x3 = x2[:3], x3[:3]; o = (0.0, 0.0); I, M, one = cst((0.0, 1.0), 3), cst((0.0, -1.0), 3), cst((1.0, 0.0), 3)
    I2, M2, I3, M3, x23 = psub(I, x2), psub(M, x2), psub(I, x3), psub(M, x3), psub(x2, x3)
    L02, L12, L03, L13, L23 = pmul(I2, psub(I, W2)), pmul(M2, psub(M, W2)), pmul(I3, psub(I, W3)), pmul(M3, psub(M, W3)), pmul(x23, psub(W2, W3))
    q02, q12, q03, q13, q23 = pmul(v02, v02), pmul(v12, v12), pmul(v03, v03), pmul(v13, v13), pmul(v23, v23); a, b, c, d, e = pmul(q02, v02), pmul(q12, v12), pmul(q03, v03), pmul(q13, v13), pmul(q23, v23)
    A = padd(psub(psub(W2, W3), x2), x3); iB = pti(psub(pmul(x3, W2), pmul(x2, W3))); d0 = prl(0.5, psub(A, iB)); d1 = prl(0.5, padd(A, iB)); N = psub(pmul(d1, a), pmul(d0, b))
    S = psub(psub(padd(a, d), e), one); g = psub(pmul(a, d), e); ix2, ix3 = pti(x2), pti(x3)
    e12 = prl(0.5, padd(one, ix3)); e02 = prl(0.5, psub(one, ix3)); e13 = prl(0.5, psub(pneg(one), ix2)); e03 = prl(0.5, padd(pneg(one), ix2)); k2, k3 = ix3, pneg(ix2)
    n2 = psub(pmul(e12, a), pmul(e02, b)); n3 = psub(pmul(e13, a), pmul(e03, b)); t02, t12, t03, t13, t23 = [prl(3.0, q) for q in (q02, q12, q03, q13, q23)]; t = pmul(q23, x23)
    J = [[None] * 7 for _ in range(7)]
    J[0][0] = pneg(pmul(q02, I2)); J[0][2] = pmul(prl(2.0, v02), L02); J[1][0] = pneg(pmul(q12, M2)); J[1][3] = pmul(prl(2.0, v12), L12)
    J[2][1] = pneg(pmul(q03, I3)); J[2][4] = pmul(prl(2.0, v03), L03); J[3][1] = pneg(pmul(q13, M3)); J[3][5] = pmul(prl(2.0, v13), L13)
    J[4][0] = t; J[4][1] = pneg(t); J[4][6] = pmul(prl(2.0, v23), L23)
    J[5][0] = psub(pmul(e12, psub(a, c)), pmul(e02, psub(b, d))); J[5][1] = psub(pmul(e13, psub(a, c)), pmul(e03, psub(b, d)))
    J[5][2] = pmul(d1, t02); J[5][3] = pneg(pmul(d0, t12)); J[5][4] = pneg(pmul(d1, t03)); J[5][5] = pmul(d0, t13)
    J[6][0] = psub(pmul(k2, g), pmul(n2, S)); J[6][1] = psub(pmul(k3, g), pmul(n3, S)); J[6][2] = pmul(psub(psub(pmul(iB, d), pmul(d1, S)), N), t02); J[6][3] = pmul(pmul(d0, S), t12)
    J[6][5] = pmul(psub(pmul(iB, a), N), t13); J[6][6] = pmul(psub(N, iB), t23)
    return [[[(J[i][j][k] if J[i][j] else o) for j in range(7)] for i in range(7)] for k in (1, 2)]
def times(Y, v, sky):
    """Y @ v for seven rows and columns: four entries in two lanes with fused steps, the other three one after the other"""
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
def series(zm, x2c, hw2, x3c, hw3, sky, fix=None):
    """zm: seven pairs, the solution at the centre. Returns z (7 rows of 10 terms) and the inverse Y0 + Y1 u + Y2 v.
    fix(name, rows): may change the numbers of one step before the next step uses them; names 0 (Y0), 1 .. 9 (term k), 11, 12 (Y1, Y2)"""
    o = (0.0, 0.0); Y0 = [list(r) for r in inverse(centre(zm, x2c, x3c)[1], sky)]
    if fix: fix(0, Y0)
    x2 = [(x2c, 0.0), (hw2, 0.0)] + [o] * 8; x3 = [(x3c, 0.0), o, (hw3, 0.0)] + [o] * 7; z = [[p] + [o] * 9 for p in zm]
    for n, new in ((3, (1, 2)), (6, (3, 4, 5)), (10, (6, 7, 8, 9))):
        F = equations([r[:n] for r in z], x2[:n], x3[:n])
        for k in new:
            w = [[neg(p)] for p in times(Y0, [f[k] for f in F], sky)]
            if fix: fix(k, w)
            for i in range(7): z[i][k] = w[i][0]
    J1, J2 = slopes(z, x2, x3); Y1, Y2 = [[[neg(p) for p in r] for r in product(product(Y0, J, sky), Y0, sky)] for J in (J1, J2)]
    if fix: fix(11, Y1); fix(12, Y2)
    return z, Y0, Y1, Y2


# ---- a whole file, leaf after leaf (table.py does the same for many leaves at once with numpy)

SMALL = 1 << 44; FINE = {2: 16, 3: 24, 4: 34}; HB = 32; BL = 16; Q = (0, 8, 16, 24, 32)
STEP = {0: 0, 1: 98, 2: 112, 3: 126, 4: 140, 5: 154, 6: 168, 7: 182, 8: 196, 9: 210, 11: 224, 12: 322}


def one80(x):                        # x -> the whole number next to x 2^80 (a half goes up)
    x = math.ldexp(x, 80)
    if abs(x) >= 9007199254740992.0 or x == int(x): return int(x)
    n, d = x.as_integer_ratio(); return (2 * n + d) // (2 * d)


def newton(z, x2, x3):               # five steps, plain, elimination with the largest pivot; z: seven pairs
    for _ in range(5):
        F, J = centre(z, x2, x3); A = [[J[r][c] for c in range(7)] + [F[r]] for r in range(7)]
        for c in range(7):
            best, p = -1.0, c
            for r in range(c, 7):
                x, y = A[r][c]; t = x * x + y * y
                if t > best: best, p = t, r
            A[c], A[p] = A[p], A[c]; a, b = A[c][c]; m = a * a + b * b
            if m == 0: m = 1.0
            q = A[c] = [((x[0] * a + x[1] * b) / m, (x[1] * a - x[0] * b) / m) for x in A[c]]
            for r in range(7):
                if r != c: f = A[r][c]; A[r] = [(x[0] - (f[0] * y[0] - f[1] * y[1]), x[1] - (f[0] * y[1] + f[1] * y[0])) for x, y in zip(A[r], q)]
        z = [(p[0] - A[k][7][0], p[1] - A[k][7][1]) for k, p in enumerate(z)]
    return z


def start(zc, b0, b1):               # the polynomial of the leaf before at the centre of this one
    u = (b1[0] - b0[0]) / b0[1]; v = (b1[2] - b0[2]) / b0[3]; near = 1.0 if max(abs(u), abs(v)) <= 4.0 else 0.0; out = []
    for p in zc:
        w = []
        for q in (0, 1):
            t = [x[q] for x in p]; lin = t[0] + (t[1] * u + t[2] * v); s2 = t[3] * (u * u) + t[4] * (u * v) + t[5] * (v * v); s3 = t[6] * (u * u * u) + t[7] * (u * u * v) + t[8] * (u * v * v) + t[9] * (v * v * v); w.append(lin + near * (s2 + s3))
        out.append((w[0], w[1]))
    return out


def by_signs(W, sg, x2, x3):         # rough W2 and W3 and five signs -> start values
    W2, W3 = (W[0], W[1]), (W[2], W[3]); I, M, X2, X3 = (0.0, 1.0), (0.0, -1.0), (x2, 0.0), (x3, 0.0); z = [W2, W3]
    for k, q in enumerate((mul(sub(I, X2), sub(I, W2)), mul(sub(M, X2), sub(M, W2)), mul(sub(I, X3), sub(I, W3)), mul(sub(M, X3), sub(M, W3)), mul(sub(X2, X3), sub(W2, W3)))):
        m = q[0] * q[0] + q[1] * q[1]
        if m == 0: m = 1.0
        a, b = -4.0 * q[0] / m, 4.0 * q[1] / m; r = math.sqrt(a * a + b * b); t = math.sqrt((r + abs(a)) * 0.5); h = b / (2.0 * (t if t else 1.0)); g = -1.0 if b < 0 else 1.0
        c, d = (t, h) if a >= 0 else (abs(h), g * t); e = -1.0 if (sg >> k) & 1 else 1.0; z.append((e * c, e * d))
    return z


def length(a, b):                    # of (a, b), as the C library finds it on a processor with fused multiply-add
    x, y = abs(a), abs(b)
    if x < y: x, y = y, x
    if y <= x * 2.0 ** -54: return x + y
    t = y + y; d = x - y
    return math.sqrt(fma(t, x, d * d)) if t >= x else math.sqrt(fma(x, x, y * y))


def follow(records, box, sky):
    """records: of every leaf  (way, zero entries, noise bits or None, radii, scales or None, kind, corrections, rough values or None);  box: its four whole numbers.  Gives the 455 numbers of every leaf"""
    ZC = []; out = []; B = [[x * 2.0 ** -80 for x in f] for f in box]
    for i, (way, d, hid, rad, sc, kind, fixes, rough) in enumerate(records):
        b = B[i]
        if way == 0: Z = d
        else:
            if way == 1: j = i - 1 if i % BL else i - BL; s = start(ZC[j], B[j], b)
            else: s = by_signs([x * 2.0 ** -FINE[way] for x in rough[0]], rough[1], b[0], b[2])
            try: p = [one80(x) if math.isfinite(x) else 0 for q in newton(s, b[0], b[2]) for x in q]
            except (OverflowError, ZeroDivisionError): raise SystemExit('a start value does not lead to its zero')
            Z = [q if abs(a) < SMALL else a + (q << max(0, abs(a).bit_length() - 54)) for a, q in zip(p, d)]
        h = [0] * 14
        if hid:
            for c, v in zip([c for c in range(14) if abs(Z[c]) < 1 << 53 and (hid[0] or Z[c])], hid[1]): h[c] = v
        z = [float(k) * 2.0 ** -80 if not e else float((k << HB) + e) * 2.0 ** -(80 + HB) for k, e in zip(Z, h)]; todo = {}; c = 0
        for e, v in fixes: c += e >> 1; name = max(q for q in STEP if STEP[q] <= c); todo.setdefault(name, []).append((c - STEP[name], v, e & 1))

        def fix(name, R):
            for e, v, u in todo.get(name, ()):
                r, k = divmod(e >> 1, len(R[0])); x = list(R[r][k]); t = one80(x[e & 1]); x[e & 1] = float(t + (v << max(0, abs(t).bit_length() - 53) if u else v)) * 2.0 ** -80; R[r][k] = tuple(x)
        zc, Y0, Y1, Y2 = series([(z[2 * k], z[2 * k + 1]) for k in range(7)], b[0], b[1], b[2], b[3], sky, fix if todo else None); ZC.append(zc); f = list(box[i])
        for r in zc: f += [one80(x) for q in r for x in q] + [0]
        for r in range(7):
            for k in range(7): f += [one80(x) for Y in (Y0, Y1, Y2) for x in Y[r][k]]
        out.append(f + list(rad) + (sc or [max(1, one80(max(length(z[2 * k], z[2 * k + 1]), 0.1))) for k in range(7)]) + [kind])
    return out
