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
"""series.py: the floating-point part of a small box of a pair tube, in plain double steps.

The seven equations are followed over a small box in two parameters: a cubic polynomial model of the ordinary zero, and an approximate
inverse of the matrix of derivatives whose entries are linear polynomials. In the seventh equation the factor that vanishes at the
explicit zero is taken out. The certificates hold the last digits that numpy gave for this with the library OpenBLAS, on two kinds of
processors (sky = True: with AVX-512; sky = False: with AVX2). Here every step of numpy and of the library is written out, so the same
digits come on every machine. Complex numbers are pairs (real part, imaginary part); fma(a, b, c) = a b + c with one rounding."""
from small_inverse import fma, inverse, product


def mul(a, b): return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]


def fused(a, b):
    """a product inside a numpy array: the first of the two products of each sum is not rounded"""
    p, q = a[1] * b[1], a[1] * b[0]
    return fma(a[0], b[0], -p), fma(a[0], b[1], q)


def add(a, b): return a[0] + b[0], a[1] + b[1]
def sub(a, b): return a[0] - b[0], a[1] - b[1]
def neg(a): return -a[0], -a[1]
def rl(r, a): return r * a[0], r * a[1]
def ti(r, a): return -r * a[1], r * a[0]                       # i r a for a real number r


# polynomials in the two variables of the box, terms 1, u, v, u^2, uv, v^2, u^3, u^2 v, u v^2, v^3, cut off at degree 1, 2 or 3 (3, 6 or 10 terms); each sum from left to right
TERMS = [[(0, 0)], [(0, 1), (1, 0)], [(0, 2), (2, 0)], [(0, 3), (1, 1), (3, 0)], [(0, 4), (1, 2), (2, 1), (4, 0)], [(0, 5), (2, 2), (5, 0)], [(0, 6), (1, 3), (3, 1), (6, 0)],
         [(0, 7), (1, 4), (2, 3), (3, 2), (4, 1), (7, 0)], [(0, 8), (1, 5), (2, 4), (4, 2), (5, 1), (8, 0)], [(0, 9), (2, 5), (5, 2), (9, 0)]]


def pmul(a, b):
    r = []
    for T in TERMS[:len(a)]:
        i, j = T[0]
        x, y = a[i], b[j]
        p, q = x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0]
        for i, j in T[1:]:
            x, y = a[i], b[j]
            p += x[0] * y[0] - x[1] * y[1]
            q += x[0] * y[1] + x[1] * y[0]
        r.append((p, q))
    return r


def padd(a, b): return [(x[0] + y[0], x[1] + y[1]) for x, y in zip(a, b)]
def psub(a, b): return [(x[0] - y[0], x[1] - y[1]) for x, y in zip(a, b)]
def prl(r, a): return [(r * x[0], r * x[1]) for x in a]
def pti(r, a): return [(-r * x[1], r * x[0]) for x in a]
def cst(c, n): return [c] + [(0.0, 0.0)] * (n - 1)


def equations(z, x2, x3):
    """the seven equations on polynomials of 3, 6 or 10 terms"""
    n = len(x2)
    I, M, four, one = cst((0.0, 1.0), n), cst((0.0, -1.0), n), cst((4.0, 0.0), n), cst((1.0, 0.0), n)
    W2, W3, v02, v12, v03, v13, v23 = z
    q02, q12, q03, q13, q23 = [pmul(v, v) for v in z[2:]]
    a, b, c, d, e = pmul(q02, v02), pmul(q12, v12), pmul(q03, v03), pmul(q13, v13), pmul(q23, v23)
    F0 = padd(pmul(q02, pmul(psub(I, x2), psub(I, W2))), four)
    F1 = padd(pmul(q12, pmul(psub(M, x2), psub(M, W2))), four)
    F2 = padd(pmul(q03, pmul(psub(I, x3), psub(I, W3))), four)
    F3 = padd(pmul(q13, pmul(psub(M, x3), psub(M, W3))), four)
    F4 = padd(pmul(q23, pmul(psub(x2, x3), psub(W2, W3))), four)
    A, iB = padd(psub(psub(W2, W3), x2), x3), pti(1.0, psub(pmul(x3, W2), pmul(x2, W3)))
    d0, d1 = prl(0.5, psub(A, iB)), prl(0.5, padd(A, iB))
    F5 = psub(pmul(d1, psub(a, c)), pmul(d0, psub(b, d)))
    s1, s2 = psub(psub(a, c), psub(b, d)), padd(psub(a, c), psub(b, d))
    P, Q = padd(s1, pti(1.0, pmul(x3, s2))), padd(s1, pti(1.0, pmul(x2, s2)))
    S, g = psub(psub(padd(a, d), e), one), psub(pmul(a, d), e)
    G3, G2 = padd(psub(a, b), pti(1.0, pmul(x3, padd(a, b)))), padd(psub(a, b), pti(1.0, pmul(x2, padd(a, b))))
    R2, T2 = psub(pti(2.0, pmul(x3, g)), pmul(S, G3)), psub(pti(2.0, pmul(x2, g)), pmul(S, G2))
    return F0, F1, F2, F3, F4, F5, psub(pmul(Q, R2), pmul(P, T2))


def derivative(z, x2, x3):
    """the matrix of derivatives at one point"""
    W2, W3, v02, v12, v03, v13, v23 = z
    o, x23 = (0.0, 0.0), x2 - x3
    I2, M2, I3, M3 = (-x2, 1.0), (-x2, -1.0), (-x3, 1.0), (-x3, -1.0)
    J = [[o] * 7 for _ in range(7)]
    # rows 1 to 6: products inside of arrays
    q02, q12, q03, q13, q23 = [fused(v, v) for v in z[2:]]
    a, b, c, d = fused(q02, v02), fused(q12, v12), fused(q03, v03), fused(q13, v13)
    L02, L12 = fused(I2, (0.0 - W2[0], 1.0 - W2[1])), fused(M2, (-W2[0], -1.0 - W2[1]))
    L03, L13 = fused(I3, (0.0 - W3[0], 1.0 - W3[1])), fused(M3, (-W3[0], -1.0 - W3[1]))
    t = sub(rl(x3, W2), rl(x2, W3))
    A, iB = (W2[0] - W3[0] - x2 + x3, W2[1] - W3[1]), (-t[1], t[0])
    d0, d1 = rl(0.5, sub(A, iB)), rl(0.5, add(A, iB))
    J[0][0], J[0][2] = fused(neg(q02), I2), fused(rl(2.0, v02), L02)
    J[1][0], J[1][3] = fused(neg(q12), M2), fused(rl(2.0, v12), L12)
    J[2][1], J[2][4] = fused(neg(q03), I3), fused(rl(2.0, v03), L03)
    J[3][1], J[3][5] = fused(neg(q13), M3), fused(rl(2.0, v13), L13)
    J[4][0] = rl(x23, q23)
    J[4][1], J[4][6] = neg(J[4][0]), fused(rl(2.0, v23), rl(x23, sub(W2, W3)))
    ac, bd = sub(a, c), sub(b, d)
    J[5][0] = sub(fused((0.5, 0.5 * x3), ac), fused((0.5, -0.5 * x3), bd))
    J[5][1] = sub(fused((-0.5, -0.5 * x2), ac), fused((-0.5, 0.5 * x2), bd))
    J[5][2], J[5][3] = fused(rl(3.0, d1), q02), fused(rl(3.0, neg(d0)), q12)
    J[5][4], J[5][5] = fused(rl(3.0, neg(d1)), q03), fused(rl(3.0, d0), q13)
    # row 7: single numbers, every product rounded
    q02, q12, q03, q13, q23 = [mul(v, v) for v in z[2:]]
    a, b, c, d, e = mul(v02, q02), mul(v12, q12), mul(v03, q03), mul(v13, q13), mul(v23, q23)
    al, alb, be, beb = (1.0, x3), (1.0, -x3), (1.0, x2), (1.0, -x2)
    s1, s2 = add(sub(sub(a, c), b), d), sub(add(sub(a, c), b), d)
    P, Q = add(s1, ti(x3, s2)), add(s1, ti(x2, s2))
    S = sub(sub(add(a, d), e), (1.0, 0.0))
    g = sub(mul(a, d), e)
    G3, G2 = add(sub(a, b), ti(x3, add(a, b))), add(sub(a, b), ti(x2, add(a, b)))
    R2, T2 = sub(ti(2.0 * x3, g), mul(S, G3)), sub(ti(2.0 * x2, g), mul(S, G2))
    Ra, Rb, Rd, Re = sub(sub(ti(2.0 * x3, d), G3), mul(S, al)), mul(S, alb), sub(ti(2.0 * x3, a), G3), add((0.0, -2.0 * x3), G3)
    Ta, Tb, Td, Te = sub(sub(ti(2.0 * x2, d), G2), mul(S, be)), mul(S, beb), sub(ti(2.0 * x2, a), G2), add((0.0, -2.0 * x2), G2)
    Da = sub(sub(add(mul(be, R2), mul(Q, Ra)), mul(al, T2)), mul(P, Ta))
    Db = sub(add(add(mul(neg(beb), R2), mul(Q, Rb)), mul(alb, T2)), mul(P, Tb))
    Dc = add(mul(neg(be), R2), mul(al, T2))
    Dd = sub(sub(add(mul(beb, R2), mul(Q, Rd)), mul(alb, T2)), mul(P, Td))
    De = sub(mul(Q, Re), mul(P, Te))
    J[6][2:7] = [mul(rl(3.0, D), q) for D, q in ((Da, q02), (Db, q12), (Dc, q03), (Dd, q13), (De, q23))]
    return J


def times(Y, v, sky):
    """Y @ v for seven rows and columns: four entries in two lanes with fused steps, the other three one after the other"""
    out = []
    v0, v1, v2, v3, v4, v5, v6 = v
    for r in Y:
        a, b, c, d = r[0], r[1], r[2], r[3]
        p = fma(c[0], v2[0], a[0] * v0[0]) - fma(c[1], v2[1], a[1] * v0[1])
        q = fma(c[0], v2[1], a[0] * v0[1]) + fma(c[1], v2[0], a[1] * v0[0])
        p += fma(d[0], v3[0], b[0] * v1[0]) - fma(d[1], v3[1], b[1] * v1[1])
        q += fma(d[0], v3[1], b[0] * v1[1]) + fma(d[1], v3[0], b[1] * v1[0])
        s = t = 0.0
        for x, y in ((r[4], v4), (r[5], v5), (r[6], v6)):
            if sky:
                s += fma(x[0], y[0], -(x[1] * y[1]))
                t += fma(x[0], y[1], x[1] * y[0])
            else:
                s += x[0] * y[0] - x[1] * y[1]
                t += x[0] * y[1] + x[1] * y[0]
        out.append((p + s, q + t))
    return out


def series(zm, x2c, hw2, x3c, hw3, sky):
    """zm: seven pairs, the zero at the centre. Returns the polynomials (7 rows of 10 terms) and the inverse Y0 + Y1 u + Y2 v"""
    o, h = (0.0, 0.0), 1e-6
    Y0 = inverse(derivative(zm, x2c, x3c), sky)
    x2, x3 = [(x2c, 0.0), (hw2, 0.0)] + [o] * 8, [(x3c, 0.0), o, (hw3, 0.0)] + [o] * 7
    z = [[p] + [o] * 9 for p in zm]
    for n, new in ((3, (1, 2)), (6, (3, 4, 5)), (10, (6, 7, 8, 9))):
        F = equations([r[:n] for r in z], x2[:n], x3[:n])
        for k in new:
            for r, w in zip(z, times(Y0, [f[k] for f in F], sky)):
                r[k] = neg(w)

    def at(k, u):
        """the derivative a small step along the model: k = 1 in x2, k = 2 in x3"""
        return derivative([add(r[0], rl(u, r[k])) for r in z], x2c + hw2 * u if k == 1 else x2c, x3c + hw3 * u if k == 2 else x3c)
    Y, s = [Y0], 1.0 / (2 * h)
    for k in (1, 2):
        J = [[rl(s, sub(p, q)) for p, q in zip(r, t)] for r, t in zip(at(k, h), at(k, -h))]
        Y.append([[neg(p) for p in r] for r in product(product(Y0, J, sky), Y0, sky)])
    return [z] + Y
