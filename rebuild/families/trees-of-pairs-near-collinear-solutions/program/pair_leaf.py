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
"""pair_leaf.py: all numbers of one leaf of a tree of pairs, out of its box, one zero, two radii and seven scales, in plain Python.

A tree of pairs follows two zeros of the equations of a central configuration of four bodies over a box of parameters (x2, x3):
an ordinary zero, found by a search, and one of the explicit collinear zeros, known by a formula. The box is cut into leaves.
A leaf holds 521 whole numbers, all scaled by 2^80: its box, a polynomial of order 3 for the ordinary zero, an approximate
inverse of the derivative that is linear in the box, two radii with seven scales, and polynomials of order 2 for the explicit
zero. Lean tests these numbers exactly; how they were found is of no account for the proof. The table keeps of a leaf only the
zero at the centre of its box, the radii and the scales. The rest is made here.

The numbers were first made with numpy, and the texts hold its last digits. Here its steps are written out one by one (some
products there were fused with the sum behind them, fma), so that every machine gives the same digits without numpy."""
from fit import fit
from polynomials import padd, pmul, prl, psub, pti, equations, times, cst
from small_inverse import fma, inverse, product
from zeros import SC, add, i80, mul, neg, sub

C_ZERO, C_I, C_NEGI, C_2I = (0, 0), (0, SC), (0, -SC), (0, 2 * SC)


# ---------------- Exact arithmetic with whole numbers k standing for k / 2^80: polynomials of order 2 in the two variables of the box, with an error

def ce(a: int, b: int) -> int:
    return -((-a) // b)


def c_add(a, b): return (a[0] + b[0], a[1] + b[1])


def c_sub(a, b): return (a[0] - b[0], a[1] - b[1])


def c_neg(a): return (-a[0], -a[1])


def c_n1(a): return abs(a[0]) + abs(a[1])


def tm2_varU(c, hw): return ([(c, 0), (hw, 0), C_ZERO, C_ZERO, C_ZERO, C_ZERO], 0)


def tm2_varV(c, hw): return ([(c, 0), C_ZERO, (hw, 0), C_ZERO, C_ZERO, C_ZERO], 0)


def tm2_rad1(p): return c_n1(p[0][1]) + c_n1(p[0][2])


def tm2_rad2(p): return c_n1(p[0][3]) + c_n1(p[0][4]) + c_n1(p[0][5])


def tm2_absUb(p): return c_n1(p[0][0]) + tm2_rad1(p) + tm2_rad2(p) + p[1]


def tm2_sub(p, q): return ([c_sub(p[0][k], q[0][k]) for k in range(6)], p[1] + q[1])


def tm2_subFromC(c, p):
    a = [c_neg(p[0][k]) for k in range(6)]; a[0] = c_sub(c, p[0][0]); return (a, p[1])


def tm2_mul(p, q):
    pa, pe = p; qa, qe = q
    def mR(x, y): return x[0] * y[0] - x[1] * y[1]
    def mI(x, y): return x[0] * y[1] + x[1] * y[0]
    def mk(r, im): return (r >> 80, im >> 80)
    c0 = mk(mR(pa[0], qa[0]), mI(pa[0], qa[0]))
    c1 = mk(mR(pa[0], qa[1]) + mR(pa[1], qa[0]), mI(pa[0], qa[1]) + mI(pa[1], qa[0]))
    c2 = mk(mR(pa[0], qa[2]) + mR(pa[2], qa[0]), mI(pa[0], qa[2]) + mI(pa[2], qa[0]))
    c3 = mk(mR(pa[0], qa[3]) + mR(pa[3], qa[0]) + mR(pa[1], qa[1]),
            mI(pa[0], qa[3]) + mI(pa[3], qa[0]) + mI(pa[1], qa[1]))
    c4 = mk(mR(pa[0], qa[4]) + mR(pa[4], qa[0]) + mR(pa[1], qa[2]) + mR(pa[2], qa[1]),
            mI(pa[0], qa[4]) + mI(pa[4], qa[0]) + mI(pa[1], qa[2]) + mI(pa[2], qa[1]))
    c5 = mk(mR(pa[0], qa[5]) + mR(pa[5], qa[0]) + mR(pa[2], qa[2]),
            mI(pa[0], qa[5]) + mI(pa[5], qa[0]) + mI(pa[2], qa[2]))
    r1p = tm2_rad1(p); r2p = tm2_rad2(p)
    r1q = tm2_rad1(q); r2q = tm2_rad2(q)
    rap = c_n1(pa[0]) + r1p + r2p
    raq = c_n1(qa[0]) + r1q + r2q
    err = r1p * r2q + r2p * (r1q + r2q) + rap * qe + raq * pe + pe * qe
    return ([c0, c1, c2, c3, c4, c5], ce(err, SC) + 12)


# ---------------- Double precision: the system in which the collinear zeros are divided out (its last equation is another one)

def mulf(a, b): return fma(a[0], b[0], -(a[1] * b[1])), fma(a[0], b[1], a[1] * b[0])      # a product with fused steps
def rl(r, a): return r * a[0], r * a[1]


def derivative(z, x2, x3):
    """the 7 x 7 matrix of derivatives of the deflated system at a point"""
    W2, W3, v02, v12, v03, v13, v23 = z; o = (0.0, 0.0)
    I2, M2, I3, M3, x23 = (0.0 - x2, 1.0), (-0.0 - x2, -1.0), (0.0 - x3, 1.0), (-0.0 - x3, -1.0), x2 - x3
    L02 = mulf(I2, (0.0 - W2[0], 1.0 - W2[1])); L12 = mulf(M2, (-0.0 - W2[0], -1.0 - W2[1])); L03 = mulf(I3, (0.0 - W3[0], 1.0 - W3[1])); L13 = mulf(M3, (-0.0 - W3[0], -1.0 - W3[1])); L23 = rl(x23, sub(W2, W3))
    q02, q12, q03, q13, q23 = mulf(v02, v02), mulf(v12, v12), mulf(v03, v03), mulf(v13, v13), mulf(v23, v23)
    a, b, c, d = mulf(q02, v02), mulf(q12, v12), mulf(q03, v03), mulf(q13, v13); t = sub(W2, W3)
    A = (t[0] - x2 + x3, t[1]); B = sub(rl(x3, W2), rl(x2, W3)); iB = (-B[1], B[0]); d0, d1 = rl(0.5, sub(A, iB)), rl(0.5, add(A, iB))
    e02, e03, e12, e13 = (0.5, 0.5 * -x3), (-0.5, 0.5 * x2), (0.5, 0.5 * x3), (-0.5, 0.5 * -x2); ac, bd = sub(a, c), sub(b, d); J = [[o] * 7 for _ in range(7)]
    J[0][0] = mulf(neg(q02), I2); J[0][2] = mulf(rl(2.0, v02), L02); J[1][0] = mulf(neg(q12), M2); J[1][3] = mulf(rl(2.0, v12), L12)
    J[2][1] = mulf(neg(q03), I3); J[2][4] = mulf(rl(2.0, v03), L03); J[3][1] = mulf(neg(q13), M3); J[3][5] = mulf(rl(2.0, v13), L13)
    J[4][0] = rl(x23, q23); J[4][1] = neg(J[4][0]); J[4][6] = mulf(rl(2.0, v23), L23)
    J[5][0] = sub(mulf(e12, ac), mulf(e02, bd)); J[5][1] = sub(mulf(e13, ac), mulf(e03, bd))
    J[5][2] = mulf(rl(3.0, d1), q02); J[5][3] = mulf(rl(3.0, neg(d0)), q12); J[5][4] = mulf(rl(3.0, neg(d1)), q03); J[5][5] = mulf(rl(3.0, d0), q13)
    a, b, c, d, e = [mul(v, mul(v, v)) for v in (v02, v12, v03, v13, v23)]; al, alb, be, beb = (1.0, x3), (1.0, -x3), (1.0, x2), (1.0, -x2); i2, i3, j2, j3 = (0.0, x2), (0.0, x3), (0.0, 2.0 * x2), (0.0, 2.0 * x3)
    s1 = add(sub(sub(a, c), b), d); s2 = sub(add(sub(a, c), b), d); P = add(s1, mul(i3, s2)); Q = add(s1, mul(i2, s2)); S = sub(sub(add(a, d), e), (1.0, 0.0)); g = sub(mul(a, d), e)
    G3 = add(sub(a, b), mul(i3, add(a, b))); G2 = add(sub(a, b), mul(i2, add(a, b))); R2 = sub(mul(j3, g), mul(S, G3)); T2 = sub(mul(j2, g), mul(S, G2))
    ra, rb, rd, re = sub(sub(mul(j3, d), G3), mul(S, al)), mul(S, alb), sub(mul(j3, a), G3), add(neg(j3), G3); ta, tb, td, te = sub(sub(mul(j2, d), G2), mul(S, be)), mul(S, beb), sub(mul(j2, a), G2), add(neg(j2), G2)
    D = (sub(sub(add(mul(be, R2), mul(Q, ra)), mul(al, T2)), mul(P, ta)), sub(add(add(mul(neg(beb), R2), mul(Q, rb)), mul(alb, T2)), mul(P, tb)), add(mul(neg(be), R2), mul(al, T2)),
         sub(sub(add(mul(beb, R2), mul(Q, rd)), mul(alb, T2)), mul(P, td)), sub(mul(Q, re), mul(P, te)))
    for k, (x, v) in enumerate(zip(D, (v02, v12, v03, v13, v23))): J[6][2 + k] = mul(rl(3.0, x), mul(v, v))
    return J


def deflated(z, x2, x3):
    """the equations on polynomials of 3, 6 or 10 terms"""
    F = list(equations(z, x2, x3)); n = len(x2); a, b, c, d, e = [pmul(pmul(v, v), v) for v in z[2:]]; ac, bd = psub(a, c), psub(b, d); s1, s2 = psub(ac, bd), padd(ac, bd)
    P = padd(s1, pti(pmul(x3, s2))); Q = padd(s1, pti(pmul(x2, s2))); S = psub(psub(padd(a, d), e), cst((1.0, 0.0), n)); g = psub(pmul(a, d), e)
    G3 = padd(psub(a, b), pti(pmul(x3, padd(a, b)))); G2 = padd(psub(a, b), pti(pmul(x2, padd(a, b))))
    R2 = psub(prl(2.0, pti(pmul(x3, g))), pmul(S, G3)); T2 = psub(prl(2.0, pti(pmul(x2, g))), pmul(S, G2)); F[6] = psub(pmul(Q, R2), pmul(P, T2)); return F


def model(zm, x2c, hw2, x3c, hw3, sky=False):
    """polynomial of order 3 of the zero over the box and an approximate inverse of the derivative, linear in the box, out of the zero zm at its centre; sky: the matrix routines as with AVX-512"""
    o = (0.0, 0.0); Y0 = inverse(derivative(zm, x2c, x3c), sky); x2 = [(x2c, 0.0), (hw2, 0.0)] + [o] * 8; x3 = [(x3c, 0.0), o, (hw3, 0.0)] + [o] * 7; z = [[p] + [o] * 9 for p in zm]
    for n, new in ((3, (1, 2)), (6, (3, 4, 5)), (10, (6, 7, 8, 9))):
        F = deflated([r[:n] for r in z], x2[:n], x3[:n])
        for k in new:
            w = times(Y0, [f[k] for f in F], sky)
            for i in range(7): z[i][k] = neg(w[i])

    def at(u, v): return derivative([add(add(r[0], rl(u, r[1])), rl(v, r[2])) for r in z], x2c + hw2 * u, x3c + hw3 * v)
    h = 1e-6; m = 1.0 / (2 * h); Y = [Y0]           # the parts of the derivative that are linear in the box, by differences
    for p, q in ((at(h, 0.0), at(-h, 0.0)), (at(0.0, h), at(0.0, -h))):
        J = [[rl(m, sub(x, y)) for x, y in zip(r, s)] for r, s in zip(p, q)]; Y.append([[neg(x) for x in r] for r in product(product(Y0, J, sky), Y0, sky)])
    return z, Y


# ---------------- The explicit collinear zero

def div(a, b):                       # a quotient of complex numbers as Python forms it
    if abs(b[0]) >= abs(b[1]): r = b[1] / b[0]; d = b[0] + b[1] * r; return (a[0] + a[1] * r) / d, (a[1] - a[0] * r) / d
    r = b[0] / b[1]; d = b[0] * r + b[1]; return (a[0] * r + a[1]) / d, (a[1] * r - a[0]) / d


GRID = [(u, v) for u in (-1.0, -0.5, 0.0, 0.5, 1.0) for v in (-1.0, -0.5, 0.0, 0.5, 1.0)]


def explicit(eps, x2c_i, hw2_i, x3c_i, hw3_i):
    """polynomials of order 2 for the coordinates 2 I e / L of the explicit collinear zero, with proved errors"""
    x2c, hw2, x3c, hw3 = x2c_i / SC, hw2_i / SC, x3c_i / SC, hw3_i / SC; x2T, x3T = tm2_varU(x2c_i, hw2_i), tm2_varV(x3c_i, hw3_i); out = []
    Ls = [tm2_subFromC(C_I, x2T), tm2_subFromC(C_NEGI, x2T), tm2_subFromC(C_I, x3T), tm2_subFromC(C_NEGI, x3T), tm2_sub(x2T, x3T)]
    delta = (x3c_i - hw3_i) - (x2c_i + hw2_i)       # the smallest x3 - x2 on the leaf
    at = [(x2c + hw2 * u, x3c + hw3 * v) for u, v in GRID]
    under = [lambda x, y: (0.0 - x, 1.0), lambda x, y: (-0.0 - x, -1.0), lambda x, y: (0.0 - y, 1.0), lambda x, y: (-0.0 - y, -1.0), lambda x, y: (x - y, 0.0)]
    for j in range(5):
        b = [div((0.0, 2.0 * eps[j]), under[j](x, y)) for x, y in at]; re, im = fit([p[0] for p in b]), fit([p[1] for p in b]); P = ([(i80(x), i80(y)) for x, y in zip(re, im)], 0)
        g = tm2_absUb(tm2_subFromC((eps[j] * C_2I[0], eps[j] * C_2I[1]), tm2_mul(P, Ls[j]))); out.append((P[0], (g if j < 4 else ce(g * SC, delta)) + 2))
    return out


# ---------------- one leaf

def leaf(z, eps, box, kind, rcert, rtube, sc, sky=False):
    """The 521 whole numbers of the leaf over the box (centre x2, half width, centre x3, half width), scaled by 2^80.
    z: the zero at the centre, 14 real numbers; eps: the five signs of the explicit zero;
    kind: 0 the explicit zero lies outside of the tube, 1 inside; rcert, rtube, sc: radii and scales."""
    p, Y = model([(z[2 * k], z[2 * k + 1]) for k in range(7)], *[v / SC for v in box], sky); f = list(box)
    for r in p:
        for c in r: f += (i80(c[0]), i80(c[1]))
        f.append(0)
    for r in range(7):
        for c in range(7):
            for A in Y: f += (i80(A[r][c][0]), i80(A[r][c][1]))
    f += [rcert, rtube] + list(sc) + [6, kind]
    for co, e in explicit(eps, *box):
        for c in co: f += c
        f.append(e)
    return f
