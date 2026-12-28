# The length of a complex number is formed after C. F. Borges, An Improved Algorithm for hypot(a,b), arXiv:1904.09481 (2019), as the GNU C Library does it.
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
"""cert_numbers.py: the numbers of one certificate, from the box and (for a tile) the solution at its centre.

tile(box, root, form)            455 whole numbers in units of 2^-80: centre, half widths, a cubic centre curve for the seven unknowns, an
                                 approximate inverse with its linear terms, the two radii, seven weights, the kind
fold(box, radius, signs, form)   210 whole numbers: the same for a leaf in which two solutions meet; box, radius and signs are enough
box: (x0, x1, y0, y1) in units of 2^-80; root: 14 whole numbers (real and imaginary parts of the seven unknowns).

The certificates were made with numpy, on processors for which its linear algebra library takes one of two forms ("a" and "c").  Their
last digits depend on it.  Here both forms are written out in single steps (plain_matrices.py), so that every processor gives the same
digits; numpy is not used.
"""
import math

import plain_matrices as PM
import plain_tile as PT

SC = 1 << 80

MONS5 = [(d - b, b) for d in range(6) for b in range(d + 1)]


IDX5 = {m: k for k, m in enumerate(MONS5)}


MUL53 = [[] for _ in range(21)]


MUL33 = [[] for _ in range(21)]


MUL55 = [[] for _ in range(21)]


MULLIN5 = [[] for _ in range(21)]


for i, (ai, bi) in enumerate(MONS5):
    for j, (aj, bj) in enumerate(MONS5):
        if ai + bi + aj + bj <= 5:
            k = IDX5[ai + aj, bi + bj]
            MUL55[k].append((i, j))
            if j < 10:
                MUL53[k].append((i, j))
            if i < 10 and j < 10:
                MUL33[k].append((i, j))
            if i < 3:
                MULLIN5[k].append((i, j))


C_FOUR = (4 * SC, 0)


C_I = (0, SC)


C_NEGI = (0, -SC)


C_ZERO = (0, 0)


C_M1 = (-SC, 0)


C_ONE = (SC, 0)


COL_ROWS = {0: (0, 1, 4, 5, 6), 1: (2, 3, 4, 5, 6), 2: (0, 5, 6), 3: (1, 5, 6), 4: (2, 5), 5: (3, 5, 6), 6: (4, 6)}


C80_ZERO = (0, 0)


C80_FOUR = (4 * SC, 0)


C80_NEG1 = (-SC, 0)


C80_I = (0, SC)


C80_NEGI = (0, -SC)


def f64_to_i80(x: float) -> int:
    if x == 0.0:
        return 0
    m, e = math.frexp(x)
    mi = int(round(m * (1 << 53)))
    sh = e + 27
    if sh >= 0:
        return mi << sh
    else:
        return mi + (1 << -sh - 1) >> -sh


def c_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def tm3_addC(p, c):
    a = list(p[0])
    a[0] = c_add(a[0], c)
    return (a, p[1])


def norm1(c):
    return abs(c[0]) + abs(c[1])


def tm5_rads(p):
    a = p[0]
    r1 = norm1(a[1]) + norm1(a[2])
    r2 = norm1(a[3]) + norm1(a[4]) + norm1(a[5])
    r3 = norm1(a[6]) + norm1(a[7]) + norm1(a[8]) + norm1(a[9])
    r4 = norm1(a[10]) + norm1(a[11]) + norm1(a[12]) + norm1(a[13]) + norm1(a[14])
    r5 = norm1(a[15]) + norm1(a[16]) + norm1(a[17]) + norm1(a[18]) + norm1(a[19]) + norm1(a[20])
    return (r1, r2, r3, r4, r5)


def ce(a: int, b: int) -> int:
    return -(-a // b)


def fl(a: int, b: int) -> int:
    return a // b


def tm5_mul53(p, q):
    pa, qa = (p[0], q[0])
    cs = []
    for terms in MUL53:
        sr = 0
        si = 0
        for i, j in terms:
            xr, xi = pa[i]
            yr, yi = qa[j]
            sr += xr * yr - xi * yi
            si += xr * yi + xi * yr
        cs.append((fl(sr, SC), fl(si, SC)))
    r1p, r2p, r3p, r4p, r5p = tm5_rads(p)
    r1q = norm1(qa[1]) + norm1(qa[2])
    r2q = norm1(qa[3]) + norm1(qa[4]) + norm1(qa[5])
    r3q = norm1(qa[6]) + norm1(qa[7]) + norm1(qa[8]) + norm1(qa[9])
    rap = norm1(pa[0]) + r1p + r2p + r3p + r4p + r5p
    raq = norm1(qa[0]) + r1q + r2q + r3q
    tail = r3p * r3q + r4p * (r2q + r3q) + r5p * (r1q + r2q + r3q)
    err = tail + rap * q[1] + raq * p[1] + p[1] * q[1]
    return (cs, ce(err, SC) + 42)


def tm5_of_tm3(p):
    return (p[0] + [(0, 0)] * 11, p[1])


def tm5_muli(p):
    return ([(-c[1], c[0]) for c in p[0]], p[1])


def tm5_half(p):
    return ([(fl(c[0], 2), fl(c[1], 2)) for c in p[0]], ce(p[1], 2) + 21)


def tm5_sub(p, q):
    pa, qa = (p[0], q[0])
    return ([(pa[k][0] - qa[k][0], pa[k][1] - qa[k][1]) for k in range(21)], p[1] + q[1])


def c_n1(a):
    return abs(a[0]) + abs(a[1])


def tm3_rad1(p):
    return c_n1(p[0][1]) + c_n1(p[0][2])


def tm3_rad2(p):
    return c_n1(p[0][3]) + c_n1(p[0][4]) + c_n1(p[0][5])


def tm3_rad3(p):
    return c_n1(p[0][6]) + c_n1(p[0][7]) + c_n1(p[0][8]) + c_n1(p[0][9])


def tm3_mul(p, q):
    pa, pe = p
    qa, qe = q

    def mR(x, y):
        return x[0] * y[0] - x[1] * y[1]

    def mI(x, y):
        return x[0] * y[1] + x[1] * y[0]

    def mk(r, im):
        return (r >> 80, im >> 80)
    c0 = mk(mR(pa[0], qa[0]), mI(pa[0], qa[0]))
    c1 = mk(mR(pa[0], qa[1]) + mR(pa[1], qa[0]), mI(pa[0], qa[1]) + mI(pa[1], qa[0]))
    c2 = mk(mR(pa[0], qa[2]) + mR(pa[2], qa[0]), mI(pa[0], qa[2]) + mI(pa[2], qa[0]))
    c3 = mk(mR(pa[0], qa[3]) + mR(pa[3], qa[0]) + mR(pa[1], qa[1]), mI(pa[0], qa[3]) + mI(pa[3], qa[0]) + mI(pa[1], qa[1]))
    c4 = mk(mR(pa[0], qa[4]) + mR(pa[4], qa[0]) + mR(pa[1], qa[2]) + mR(pa[2], qa[1]), mI(pa[0], qa[4]) + mI(pa[4], qa[0]) + mI(pa[1], qa[2]) + mI(pa[2], qa[1]))
    c5 = mk(mR(pa[0], qa[5]) + mR(pa[5], qa[0]) + mR(pa[2], qa[2]), mI(pa[0], qa[5]) + mI(pa[5], qa[0]) + mI(pa[2], qa[2]))
    c6 = mk(mR(pa[0], qa[6]) + mR(pa[6], qa[0]) + mR(pa[1], qa[3]) + mR(pa[3], qa[1]), mI(pa[0], qa[6]) + mI(pa[6], qa[0]) + mI(pa[1], qa[3]) + mI(pa[3], qa[1]))
    c7 = mk(mR(pa[0], qa[7]) + mR(pa[7], qa[0]) + mR(pa[1], qa[4]) + mR(pa[4], qa[1]) + mR(pa[2], qa[3]) + mR(pa[3], qa[2]), mI(pa[0], qa[7]) + mI(pa[7], qa[0]) + mI(pa[1], qa[4]) + mI(pa[4], qa[1]) + mI(pa[2], qa[3]) + mI(pa[3], qa[2]))
    c8 = mk(mR(pa[0], qa[8]) + mR(pa[8], qa[0]) + mR(pa[1], qa[5]) + mR(pa[5], qa[1]) + mR(pa[2], qa[4]) + mR(pa[4], qa[2]), mI(pa[0], qa[8]) + mI(pa[8], qa[0]) + mI(pa[1], qa[5]) + mI(pa[5], qa[1]) + mI(pa[2], qa[4]) + mI(pa[4], qa[2]))
    c9 = mk(mR(pa[0], qa[9]) + mR(pa[9], qa[0]) + mR(pa[2], qa[5]) + mR(pa[5], qa[2]), mI(pa[0], qa[9]) + mI(pa[9], qa[0]) + mI(pa[2], qa[5]) + mI(pa[5], qa[2]))
    r1p = tm3_rad1(p)
    r2p = tm3_rad2(p)
    r3p = tm3_rad3(p)
    r1q = tm3_rad1(q)
    r2q = tm3_rad2(q)
    r3q = tm3_rad3(q)
    rap = c_n1(pa[0]) + r1p + r2p + r3p
    raq = c_n1(qa[0]) + r1q + r2q + r3q
    err = r1p * r3q + r2p * (r2q + r3q) + r3p * (r1q + r2q + r3q) + rap * qe + raq * pe + pe * qe
    return ([c0, c1, c2, c3, c4, c5, c6, c7, c8, c9], ce(err, SC) + 20)


def tm5_mul33(p, q):
    pa, qa = (p[0], q[0])
    cs = []
    for terms in MUL33:
        sr = 0
        si = 0
        for i, j in terms:
            xr, xi = pa[i]
            yr, yi = qa[j]
            sr += xr * yr - xi * yi
            si += xr * yi + xi * yr
        cs.append((fl(sr, SC), fl(si, SC)))
    r1p = norm1(pa[1]) + norm1(pa[2])
    r2p = norm1(pa[3]) + norm1(pa[4]) + norm1(pa[5])
    r3p = norm1(pa[6]) + norm1(pa[7]) + norm1(pa[8]) + norm1(pa[9])
    r1q = norm1(qa[1]) + norm1(qa[2])
    r2q = norm1(qa[3]) + norm1(qa[4]) + norm1(qa[5])
    r3q = norm1(qa[6]) + norm1(qa[7]) + norm1(qa[8]) + norm1(qa[9])
    rap = norm1(pa[0]) + r1p + r2p + r3p
    raq = norm1(qa[0]) + r1q + r2q + r3q
    err = r3p * r3q + rap * q[1] + raq * p[1] + p[1] * q[1]
    return (cs, ce(err, SC) + 42)


def tm3_add(p, q):
    return ([c_add(p[0][k], q[0][k]) for k in range(10)], p[1] + q[1])


def tm5_add(p, q):
    pa, qa = (p[0], q[0])
    return ([(pa[k][0] + qa[k][0], pa[k][1] + qa[k][1]) for k in range(21)], p[1] + q[1])


def tm5_mul(p, q):
    pa, qa = (p[0], q[0])
    cs = []
    for terms in MUL55:
        sr = 0
        si = 0
        for i, j in terms:
            xr, xi = pa[i]
            yr, yi = qa[j]
            sr += xr * yr - xi * yi
            si += xr * yi + xi * yr
        cs.append((fl(sr, SC), fl(si, SC)))
    r1p, r2p, r3p, r4p, r5p = tm5_rads(p)
    r1q, r2q, r3q, r4q, r5q = tm5_rads(q)
    rap = norm1(pa[0]) + r1p + r2p + r3p + r4p + r5p
    raq = norm1(qa[0]) + r1q + r2q + r3q + r4q + r5q
    tail = r1p * r5q + r2p * (r4q + r5q) + r3p * (r3q + r4q + r5q) + r4p * (r2q + r3q + r4q + r5q) + r5p * (r1q + r2q + r3q + r4q + r5q)
    err = tail + rap * q[1] + raq * p[1] + p[1] * q[1]
    return (cs, ce(err, SC) + 42)


def c_sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def tm3_sub(p, q):
    return ([c_sub(p[0][k], q[0][k]) for k in range(10)], p[1] + q[1])


def tm5_addC(p, c):
    a = list(p[0])
    a[0] = (a[0][0] + c[0], a[0][1] + c[1])
    return (a, p[1])


def c_neg(a):
    return (-a[0], -a[1])


def tm3_subFromC(c, p):
    a = [c_neg(p[0][k]) for k in range(10)]
    a[0] = c_sub(c, p[0][0])
    return (a, p[1])


def evalF7_Hyb(z_cub_i, x2_3, x3_3):
    W2, W3, v02, v12, v03, v13, v23 = z_cub_i
    f0 = tm3_addC(tm3_mul(tm3_mul(v02, v02), tm3_mul(tm3_subFromC(C_I, x2_3), tm3_subFromC(C_I, W2))), C_FOUR)
    f1 = tm3_addC(tm3_mul(tm3_mul(v12, v12), tm3_mul(tm3_subFromC(C_NEGI, x2_3), tm3_subFromC(C_NEGI, W2))), C_FOUR)
    f2 = tm3_addC(tm3_mul(tm3_mul(v03, v03), tm3_mul(tm3_subFromC(C_I, x3_3), tm3_subFromC(C_I, W3))), C_FOUR)
    f3 = tm3_addC(tm3_mul(tm3_mul(v13, v13), tm3_mul(tm3_subFromC(C_NEGI, x3_3), tm3_subFromC(C_NEGI, W3))), C_FOUR)
    f4 = tm3_addC(tm3_mul(tm3_mul(v23, v23), tm3_mul(tm3_sub(x2_3, x3_3), tm3_sub(W2, W3))), C_FOUR)
    a = tm5_mul53(tm5_mul33(v02, v02), v02)
    b = tm5_mul53(tm5_mul33(v12, v12), v12)
    c = tm5_mul53(tm5_mul33(v03, v03), v03)
    d = tm5_mul53(tm5_mul33(v13, v13), v13)
    e = tm5_mul53(tm5_mul33(v23, v23), v23)
    A = tm5_of_tm3(tm3_add(tm3_sub(tm3_sub(W2, W3), x2_3), x3_3))
    iB = tm5_muli(tm5_sub(tm5_mul33(x3_3, W2), tm5_mul33(x2_3, W3)))
    d0 = tm5_half(tm5_sub(A, iB))
    d1 = tm5_half(tm5_add(A, iB))
    N = tm5_sub(tm5_mul(d1, a), tm5_mul(d0, b))
    f5 = tm5_sub(tm5_mul(d1, tm5_sub(a, c)), tm5_mul(d0, tm5_sub(b, d)))
    f6 = tm5_sub(tm5_mul(iB, tm5_sub(tm5_mul(a, d), e)), tm5_mul(N, tm5_addC(tm5_sub(tm5_add(a, d), e), (-SC, 0))))
    return (f0, f1, f2, f3, f4, f5, f6)


def tm3_varU(c, hw):
    return ([(c, 0), (hw, 0)] + [C_ZERO] * 8, 0)


def tm3_varV(c, hw):
    return ([(c, 0), C_ZERO, (hw, 0)] + [C_ZERO] * 7, 0)


def tm2_varU(c, hw):
    return ([(c, 0), (hw, 0), C_ZERO, C_ZERO, C_ZERO, C_ZERO], 0)


def tm2_varV(c, hw):
    return ([(c, 0), C_ZERO, (hw, 0), C_ZERO, C_ZERO, C_ZERO], 0)


def tm5_absUb(p):
    r1, r2, r3, r4, r5 = tm5_rads(p)
    return norm1(p[0][0]) + r1 + r2 + r3 + r4 + r5 + p[1]


def tm3_mulLin(p, q):
    pa0, pa1, pa2 = p
    qa, qe = q

    def mR(x, y):
        return x[0] * y[0] - x[1] * y[1]

    def mI(x, y):
        return x[0] * y[1] + x[1] * y[0]

    def mk(r, im):
        return (r >> 80, im >> 80)
    c0 = mk(mR(pa0, qa[0]), mI(pa0, qa[0]))
    c1 = mk(mR(pa0, qa[1]) + mR(pa1, qa[0]), mI(pa0, qa[1]) + mI(pa1, qa[0]))
    c2 = mk(mR(pa0, qa[2]) + mR(pa2, qa[0]), mI(pa0, qa[2]) + mI(pa2, qa[0]))
    c3 = mk(mR(pa0, qa[3]) + mR(pa1, qa[1]), mI(pa0, qa[3]) + mI(pa1, qa[1]))
    c4 = mk(mR(pa0, qa[4]) + mR(pa1, qa[2]) + mR(pa2, qa[1]), mI(pa0, qa[4]) + mI(pa1, qa[2]) + mI(pa2, qa[1]))
    c5 = mk(mR(pa0, qa[5]) + mR(pa2, qa[2]), mI(pa0, qa[5]) + mI(pa2, qa[2]))
    c6 = mk(mR(pa0, qa[6]) + mR(pa1, qa[3]), mI(pa0, qa[6]) + mI(pa1, qa[3]))
    c7 = mk(mR(pa0, qa[7]) + mR(pa1, qa[4]) + mR(pa2, qa[3]), mI(pa0, qa[7]) + mI(pa1, qa[4]) + mI(pa2, qa[3]))
    c8 = mk(mR(pa0, qa[8]) + mR(pa1, qa[5]) + mR(pa2, qa[4]), mI(pa0, qa[8]) + mI(pa1, qa[5]) + mI(pa2, qa[4]))
    c9 = mk(mR(pa0, qa[9]) + mR(pa2, qa[5]), mI(pa0, qa[9]) + mI(pa2, qa[5]))
    r1p = c_n1(pa1) + c_n1(pa2)
    rap = c_n1(pa0) + r1p
    err = r1p * tm3_rad3(q) + rap * qe
    return ([c0, c1, c2, c3, c4, c5, c6, c7, c8, c9], ce(err, SC) + 20)


def tm5_mulLin(L, q):
    qa = q[0]
    cs = []
    for terms in MULLIN5:
        sr = 0
        si = 0
        for i, j in terms:
            xr, xi = L[i]
            yr, yi = qa[j]
            sr += xr * yr - xi * yi
            si += xr * yi + xi * yr
        cs.append((fl(sr, SC), fl(si, SC)))
    r1p = norm1(L[1]) + norm1(L[2])
    rap = norm1(L[0]) + r1p
    r5q = norm1(qa[15]) + norm1(qa[16]) + norm1(qa[17]) + norm1(qa[18]) + norm1(qa[19]) + norm1(qa[20])
    err = r1p * r5q + rap * q[1]
    return (cs, ce(err, SC) + 42)


def rowDotF_Hyb(r, f0, f1, f2, f3, f4, f5, f6):
    s3 = tm3_add(tm3_add(tm3_mulLin(r[0], f0), tm3_mulLin(r[1], f1)), tm3_add(tm3_add(tm3_mulLin(r[2], f2), tm3_mulLin(r[3], f3)), tm3_mulLin(r[4], f4)))
    s5 = tm5_add(tm5_of_tm3(s3), tm5_add(tm5_mulLin(r[5], f5), tm5_mulLin(r[6], f6)))
    return tm5_absUb(s5)


def tm2_subFromC(c, p):
    a = [c_neg(p[0][k]) for k in range(6)]
    a[0] = c_sub(c, p[0][0])
    return (a, p[1])


def tm2_sub(p, q):
    return ([c_sub(p[0][k], q[0][k]) for k in range(6)], p[1] + q[1])


def tm2_rad1(p):
    return c_n1(p[0][1]) + c_n1(p[0][2])


def tm2_rad2(p):
    return c_n1(p[0][3]) + c_n1(p[0][4]) + c_n1(p[0][5])


def tm2_mul(p, q):
    pa, pe = p
    qa, qe = q

    def mR(x, y):
        return x[0] * y[0] - x[1] * y[1]

    def mI(x, y):
        return x[0] * y[1] + x[1] * y[0]

    def mk(r, im):
        return (r >> 80, im >> 80)
    c0 = mk(mR(pa[0], qa[0]), mI(pa[0], qa[0]))
    c1 = mk(mR(pa[0], qa[1]) + mR(pa[1], qa[0]), mI(pa[0], qa[1]) + mI(pa[1], qa[0]))
    c2 = mk(mR(pa[0], qa[2]) + mR(pa[2], qa[0]), mI(pa[0], qa[2]) + mI(pa[2], qa[0]))
    c3 = mk(mR(pa[0], qa[3]) + mR(pa[3], qa[0]) + mR(pa[1], qa[1]), mI(pa[0], qa[3]) + mI(pa[3], qa[0]) + mI(pa[1], qa[1]))
    c4 = mk(mR(pa[0], qa[4]) + mR(pa[4], qa[0]) + mR(pa[1], qa[2]) + mR(pa[2], qa[1]), mI(pa[0], qa[4]) + mI(pa[4], qa[0]) + mI(pa[1], qa[2]) + mI(pa[2], qa[1]))
    c5 = mk(mR(pa[0], qa[5]) + mR(pa[5], qa[0]) + mR(pa[2], qa[2]), mI(pa[0], qa[5]) + mI(pa[5], qa[0]) + mI(pa[2], qa[2]))
    r1p = tm2_rad1(p)
    r2p = tm2_rad2(p)
    r1q = tm2_rad1(q)
    r2q = tm2_rad2(q)
    rap = c_n1(pa[0]) + r1p + r2p
    raq = c_n1(qa[0]) + r1q + r2q
    err = r1p * r2q + r2p * (r1q + r2q) + rap * qe + raq * pe + pe * qe
    return ([c0, c1, c2, c3, c4, c5], ce(err, SC) + 12)


def tm2_add(p, q):
    return ([c_add(p[0][k], q[0][k]) for k in range(6)], p[1] + q[1])


def c_muli(a):
    return (-a[1], a[0])


def tm2_muli(p):
    return ([c_muli(p[0][k]) for k in range(6)], p[1])


def c_half(a):
    return (a[0] // 2, a[1] // 2)


def tm2_half(p):
    return ([c_half(p[0][k]) for k in range(6)], ce(p[1], 2) + 6)


def tm2_addC(p, c):
    a = list(p[0])
    a[0] = c_add(a[0], c)
    return (a, p[1])


def tm2_neg(p):
    return ([c_neg(p[0][k]) for k in range(6)], p[1])


def c_sc(k, a):
    return (k * a[0], k * a[1])


def tm2_sc(k, p):
    return ([c_sc(k, p[0][i]) for i in range(6)], abs(k) * p[1])


def evalJ7Sparse_TM2(z, x2, x3):
    W2, W3, v02, v12, v03, v13, v23 = z
    Ix2 = tm2_subFromC(C_I, x2)
    mIx2 = tm2_subFromC(C_NEGI, x2)
    Ix3 = tm2_subFromC(C_I, x3)
    mIx3 = tm2_subFromC(C_NEGI, x3)
    x23 = tm2_sub(x2, x3)
    L02 = tm2_mul(Ix2, tm2_subFromC(C_I, W2))
    L12 = tm2_mul(mIx2, tm2_subFromC(C_NEGI, W2))
    L03 = tm2_mul(Ix3, tm2_subFromC(C_I, W3))
    L13 = tm2_mul(mIx3, tm2_subFromC(C_NEGI, W3))
    L23 = tm2_mul(x23, tm2_sub(W2, W3))
    v02_2 = tm2_mul(v02, v02)
    v12_2 = tm2_mul(v12, v12)
    v03_2 = tm2_mul(v03, v03)
    v13_2 = tm2_mul(v13, v13)
    v23_2 = tm2_mul(v23, v23)
    a = tm2_mul(v02_2, v02)
    b = tm2_mul(v12_2, v12)
    c = tm2_mul(v03_2, v03)
    d = tm2_mul(v13_2, v13)
    e = tm2_mul(v23_2, v23)
    A = tm2_add(tm2_sub(tm2_sub(W2, W3), x2), x3)
    B = tm2_sub(tm2_mul(x3, W2), tm2_mul(x2, W3))
    iB = tm2_muli(B)
    d0 = tm2_half(tm2_sub(A, iB))
    d1 = tm2_half(tm2_add(A, iB))
    N = tm2_sub(tm2_mul(d1, a), tm2_mul(d0, b))
    S = tm2_addC(tm2_sub(tm2_add(a, d), e), C_M1)
    dd02 = tm2_half(tm2_subFromC(C_ONE, tm2_muli(x3)))
    dd03 = tm2_half(tm2_addC(tm2_muli(x2), C_M1))
    dd12 = tm2_half(tm2_addC(tm2_muli(x3), C_ONE))
    dd13 = tm2_half(tm2_subFromC(C_M1, tm2_muli(x2)))
    dd102 = tm2_muli(x3)
    dd103 = tm2_neg(tm2_muli(x2))
    dN2 = tm2_sub(tm2_mul(dd12, a), tm2_mul(dd02, b))
    dN3 = tm2_sub(tm2_mul(dd13, a), tm2_mul(dd03, b))
    adme = tm2_sub(tm2_mul(a, d), e)
    t02 = tm2_sc(3, v02_2)
    t12 = tm2_sc(3, v12_2)
    t03 = tm2_sc(3, v03_2)
    t13 = tm2_sc(3, v13_2)
    t23 = tm2_sc(3, v23_2)
    j40 = tm2_mul(v23_2, x23)
    return {(0, 0): tm2_neg(tm2_mul(v02_2, Ix2)), (0, 2): tm2_mul(tm2_sc(2, v02), L02), (1, 0): tm2_neg(tm2_mul(v12_2, mIx2)), (1, 3): tm2_mul(tm2_sc(2, v12), L12), (2, 1): tm2_neg(tm2_mul(v03_2, Ix3)), (2, 4): tm2_mul(tm2_sc(2, v03), L03), (3, 1): tm2_neg(tm2_mul(v13_2, mIx3)), (3, 5): tm2_mul(tm2_sc(2, v13), L13), (4, 0): j40, (4, 1): tm2_neg(j40), (4, 6): tm2_mul(tm2_sc(2, v23), L23), (5, 0): tm2_sub(tm2_mul(dd12, tm2_sub(a, c)), tm2_mul(dd02, tm2_sub(b, d))), (5, 1): tm2_sub(tm2_mul(dd13, tm2_sub(a, c)), tm2_mul(dd03, tm2_sub(b, d))), (5, 2): tm2_mul(d1, t02), (5, 3): tm2_neg(tm2_mul(d0, t12)), (5, 4): tm2_neg(tm2_mul(d1, t03)), (5, 5): tm2_mul(d0, t13), (6, 0): tm2_sub(tm2_mul(dd102, adme), tm2_mul(dN2, S)), (6, 1): tm2_sub(tm2_mul(dd103, adme), tm2_mul(dN3, S)), (6, 2): tm2_mul(tm2_sub(tm2_sub(tm2_mul(iB, d), tm2_mul(d1, S)), N), t02), (6, 3): tm2_mul(tm2_mul(d0, S), t12), (6, 5): tm2_mul(tm2_mul(tm2_sub(tm2_mul(iB, a), N), t13) if False else tm2_sub(tm2_mul(iB, a), N), t13), (6, 6): tm2_mul(tm2_sub(N, iB), t23)}


def tm3_toTM2(p, extra=0):
    return (p[0][:6], tm3_rad3(p) + p[1] + extra)


def tm2_mulLin(p, q):
    pa0, pa1, pa2 = p
    qa, qe = q

    def mR(x, y):
        return x[0] * y[0] - x[1] * y[1]

    def mI(x, y):
        return x[0] * y[1] + x[1] * y[0]

    def mk(r, im):
        return (r >> 80, im >> 80)
    c0 = mk(mR(pa0, qa[0]), mI(pa0, qa[0]))
    c1 = mk(mR(pa0, qa[1]) + mR(pa1, qa[0]), mI(pa0, qa[1]) + mI(pa1, qa[0]))
    c2 = mk(mR(pa0, qa[2]) + mR(pa2, qa[0]), mI(pa0, qa[2]) + mI(pa2, qa[0]))
    c3 = mk(mR(pa0, qa[3]) + mR(pa1, qa[1]), mI(pa0, qa[3]) + mI(pa1, qa[1]))
    c4 = mk(mR(pa0, qa[4]) + mR(pa1, qa[2]) + mR(pa2, qa[1]), mI(pa0, qa[4]) + mI(pa1, qa[2]) + mI(pa2, qa[1]))
    c5 = mk(mR(pa0, qa[5]) + mR(pa2, qa[2]), mI(pa0, qa[5]) + mI(pa2, qa[2]))
    r1p = c_n1(pa1) + c_n1(pa2)
    rap = c_n1(pa0) + r1p
    err = r1p * tm2_rad2(q) + rap * qe
    return ([c0, c1, c2, c3, c4, c5], ce(err, SC) + 12)


def tm2_absUb(p):
    return c_n1(p[0][0]) + tm2_rad1(p) + tm2_rad2(p) + p[1]


def tm3_absUb(p):
    return c_n1(p[0][0]) + tm3_rad1(p) + tm3_rad2(p) + tm3_rad3(p) + p[1]


def tm2_absLb(p):
    return max(abs(p[0][0][0]), abs(p[0][0][1])) - (tm2_rad1(p) + tm2_rad2(p) + p[1])


def m9_varUx(c: int, hw: int):
    return ([(c, 0), (hw, 0)] + [C80_ZERO] * 7, 0)


def m9_varVy(c: int, hw: int):
    return ([(c, 0), C80_ZERO, (hw, 0)] + [C80_ZERO] * 6, 0)


def m9_varTauAff(w0, w0u, w0v, rT: int):
    return ([w0, w0u, w0v, (rT, 0)] + [C80_ZERO] * 5, 0)


def c80_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def m9_addC(p, c):
    a = list(p[0])
    a[0] = c80_add(a[0], c)
    return (a, p[1])


def m9_add(p, q):
    return ([c80_add(p[0][i], q[0][i]) for i in range(9)], p[1] + q[1])


def c80_mulI(x):
    return (-x[1], x[0])


def m9_mulI(p):
    return ([c80_mulI(c) for c in p[0]], p[1])


def c80_halfFl(x):
    return (fl(x[0], 2), fl(x[1], 2))


def m9_half(p):
    return ([c80_halfFl(c) for c in p[0]], ce(p[1], 2) + 9)


def c80_sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def m9_sub(p, q):
    return ([c80_sub(p[0][i], q[0][i]) for i in range(9)], p[1] + q[1])


def c80_norm1(x) -> int:
    return abs(x[0]) + abs(x[1])


def m9_mul(p, q):
    pa, pe = p
    qa, qe = q
    mRe = lambda x, y: x[0] * y[0] - x[1] * y[1]
    mIm = lambda x, y: x[0] * y[1] + x[1] * y[0]
    mk = lambda r, im: (fl(r, SC), fl(im, SC))
    c0 = mk(mRe(pa[0], qa[0]), mIm(pa[0], qa[0]))
    c1 = mk(mRe(pa[0], qa[1]) + mRe(pa[1], qa[0]), mIm(pa[0], qa[1]) + mIm(pa[1], qa[0]))
    c2 = mk(mRe(pa[0], qa[2]) + mRe(pa[2], qa[0]), mIm(pa[0], qa[2]) + mIm(pa[2], qa[0]))
    c3 = mk(mRe(pa[0], qa[3]) + mRe(pa[3], qa[0]), mIm(pa[0], qa[3]) + mIm(pa[3], qa[0]))
    c4 = mk(mRe(pa[0], qa[4]) + mRe(pa[3], qa[3]) + mRe(pa[4], qa[0]), mIm(pa[0], qa[4]) + mIm(pa[3], qa[3]) + mIm(pa[4], qa[0]))
    c5 = mk(mRe(pa[0], qa[5]) + mRe(pa[3], qa[4]) + mRe(pa[4], qa[3]) + mRe(pa[5], qa[0]), mIm(pa[0], qa[5]) + mIm(pa[3], qa[4]) + mIm(pa[4], qa[3]) + mIm(pa[5], qa[0]))
    c6 = mk(mRe(pa[0], qa[6]) + mRe(pa[3], qa[5]) + mRe(pa[4], qa[4]) + mRe(pa[5], qa[3]) + mRe(pa[6], qa[0]), mIm(pa[0], qa[6]) + mIm(pa[3], qa[5]) + mIm(pa[4], qa[4]) + mIm(pa[5], qa[3]) + mIm(pa[6], qa[0]))
    c7 = mk(mRe(pa[0], qa[7]) + mRe(pa[1], qa[3]) + mRe(pa[3], qa[1]) + mRe(pa[7], qa[0]), mIm(pa[0], qa[7]) + mIm(pa[1], qa[3]) + mIm(pa[3], qa[1]) + mIm(pa[7], qa[0]))
    c8 = mk(mRe(pa[0], qa[8]) + mRe(pa[2], qa[3]) + mRe(pa[3], qa[2]) + mRe(pa[8], qa[0]), mIm(pa[0], qa[8]) + mIm(pa[2], qa[3]) + mIm(pa[3], qa[2]) + mIm(pa[8], qa[0]))
    np_ = [c80_norm1(x) for x in pa]
    nq_ = [c80_norm1(x) for x in qa]
    s_1245678 = nq_[1] + nq_[2] + nq_[4] + nq_[5] + nq_[6] + nq_[7] + nq_[8]
    s_12345678 = s_1245678 + nq_[3]
    tail = np_[1] * s_1245678 + np_[2] * s_1245678 + np_[3] * (nq_[6] + nq_[7] + nq_[8]) + np_[4] * (nq_[1] + nq_[2] + nq_[5] + nq_[6] + nq_[7] + nq_[8]) + np_[5] * s_1245678 + np_[6] * s_12345678 + np_[7] * s_12345678 + np_[8] * s_12345678
    bp = sum(np_)
    bq = sum(nq_)
    errNum = tail + bp * qe + bq * pe + pe * qe
    return ([c0, c1, c2, c3, c4, c5, c6, c7, c8], ce(errNum, SC) + 18)


def m9_sq(p):
    return m9_mul(p, p)


def c80_neg(x):
    return (-x[0], -x[1])


def m9_subFromC(c, p):
    a = [c80_neg(x) for x in p[0]]
    a[0] = c80_sub(c, p[0][0])
    return (a, p[1])


def evalF7_M9(W2, W3, v02, v12, v03, v13, v23, x2, x3):
    v02_2, v12_2, v03_2, v13_2, v23_2 = (m9_sq(v02), m9_sq(v12), m9_sq(v03), m9_sq(v13), m9_sq(v23))
    a, b, c, d, e = (m9_mul(v02_2, v02), m9_mul(v12_2, v12), m9_mul(v03_2, v03), m9_mul(v13_2, v13), m9_mul(v23_2, v23))
    f0 = m9_addC(m9_mul(v02_2, m9_mul(m9_subFromC(C80_I, x2), m9_subFromC(C80_I, W2))), C80_FOUR)
    f1 = m9_addC(m9_mul(v12_2, m9_mul(m9_subFromC(C80_NEGI, x2), m9_subFromC(C80_NEGI, W2))), C80_FOUR)
    f2 = m9_addC(m9_mul(v03_2, m9_mul(m9_subFromC(C80_I, x3), m9_subFromC(C80_I, W3))), C80_FOUR)
    f3 = m9_addC(m9_mul(v13_2, m9_mul(m9_subFromC(C80_NEGI, x3), m9_subFromC(C80_NEGI, W3))), C80_FOUR)
    f4 = m9_addC(m9_mul(v23_2, m9_mul(m9_sub(x2, x3), m9_sub(W2, W3))), C80_FOUR)
    A = m9_add(m9_sub(m9_sub(W2, W3), x2), x3)
    iB = m9_mulI(m9_sub(m9_mul(x3, W2), m9_mul(x2, W3)))
    d0 = m9_half(m9_sub(A, iB))
    d1 = m9_half(m9_add(A, iB))
    N = m9_sub(m9_mul(d1, a), m9_mul(d0, b))
    f5 = m9_sub(m9_mul(d1, m9_sub(a, c)), m9_mul(d0, m9_sub(b, d)))
    f6 = m9_sub(m9_mul(iB, m9_sub(m9_mul(a, d), e)), m9_mul(N, m9_addC(m9_sub(m9_add(a, d), e), C80_NEG1)))
    return (f0, f1, f2, f3, f4, f5, f6)


def m9_absUb(p) -> int:
    return sum((c80_norm1(c) for c in p[0])) + p[1]


def m9_mulC80(c, p):
    cr, ci = c
    sc = lambda x: (fl(cr * x[0] - ci * x[1], SC), fl(cr * x[1] + ci * x[0], SC))
    return ([sc(x) for x in p[0]], ce(c80_norm1(c) * p[1], SC) + 18)


def dotRow6(row, vs):
    return m9_add(m9_add(m9_mulC80(row[0], vs[0]), m9_mulC80(row[1], vs[1])), m9_add(m9_add(m9_mulC80(row[2], vs[2]), m9_mulC80(row[3], vs[3])), m9_add(m9_mulC80(row[4], vs[4]), m9_mulC80(row[5], vs[5]))))


def m9_neg(p):
    return ([c80_neg(c) for c in p[0]], p[1])


def m9_addErr(p, dr: int):
    return (p[0], p[1] + dr)


def c80_scale(k: int, x):
    return (k * x[0], k * x[1])


def m9_scaleInt(k: int, p):
    return ([c80_scale(k, c) for c in p[0]], abs(k) * p[1])


def m9_toBall(p):
    return (p[0][0], sum((c80_norm1(c) for c in p[0][1:])) + p[1])


def ballNZ(b):
    (cre, cim), r = b
    return 0 < cre - r or cre + r < 0 or 0 < cim - r or (cim + r < 0)


def d0d1_ok(F):
    up = F['uPoly']
    sc = F['sc']
    x2 = m9_varUx(F['x2c'], F['hw2'])
    x3 = m9_varVy(F['x3c'], F['hw3'])
    wt = m9_varTauAff(F['w0'], F['w0u'], F['w0v'], F['rT'])
    uCert = [m9_addErr(up[k], ce(F['rCert'] * sc[k], SC)) for k in range(6)]
    W2c, W3c = (wt, uCert[0]) if not F['useW3'] else (uCert[0], wt)
    Ac = m9_add(m9_sub(m9_sub(W2c, W3c), x2), x3)
    iBc = m9_mulI(m9_sub(m9_mul(x3, W2c), m9_mul(x2, W3c)))
    d0c = m9_half(m9_sub(Ac, iBc))
    d1c = m9_half(m9_add(Ac, iBc))
    return F['killMode'] == 1 and ballNZ(m9_toBall(d0c)) and ballNZ(m9_toBall(d1c))


def sqrtResSum(m0, mt, mw, xi0, xi1):
    S2 = SC * SC + xi0 * xi0
    T1 = 2 * xi0 * xi1
    T2 = xi1 * xi1
    return abs(4 * SC * SC * SC * SC - m0 * m0 * S2) + abs(m0 * m0 * T1 + 2 * m0 * mt * S2) + abs(m0 * m0 * T2 + 2 * m0 * mt * T1 + mt * mt * S2) + abs(2 * m0 * mt * T2 + mt * mt * T1) + abs(mt * mt * T2) + abs(2 * m0 * mw * S2) + abs(2 * m0 * mw * T1 + 2 * mt * mw * S2) + abs(2 * m0 * mw * T2 + 2 * mt * mw * T1) + abs(2 * mt * mw * T2) + abs(mw * mw * S2) + abs(mw * mw * T1) + abs(mw * mw * T2)


def imSum(p):
    a = p[0]
    return abs(a[0][1]) + abs(a[1][1]) + abs(a[2][1])


def sqrtSlotOk(p, s, xi0, xi1, R, onU):
    a = p[0]
    m0 = s * a[0][0]
    mt = s * a[1][0] if onU else s * a[2][0]
    mw = s * a[2][0] if onU else s * a[1][0]
    mmin = m0 - abs(mt) - abs(mw)
    lhs = sqrtResSum(m0, mt, mw, xi0, xi1)
    rhs = (R - imSum(p)) * SC * SC * (2 * SC + mmin)
    return (0 < mmin and imSum(p) < R and (lhs <= rhs), lhs / max(rhs, 1) if rhs > 0 else float('inf'))


def recipResSum(m0, mu, mv, d0, du, dv):
    return abs(2 * SC * SC - m0 * d0) + abs(m0 * du + mu * d0) + abs(m0 * dv + mv * d0) + abs(mu * du) + abs(mu * dv + mv * du) + abs(mv * dv)


def recipSlotOk(p, s, d0, du, dv, R):
    a = p[0]
    dmin = d0 - abs(du) - abs(dv)
    lhs = recipResSum(s * a[0][0], s * a[1][0], s * a[2][0], d0, du, dv)
    rhs = (R - imSum(p)) * dmin
    return (0 < dmin and imSum(p) < R and (lhs <= rhs), lhs / max(rhs, 1) if rhs > 0 else float('inf'))


def anchor_ok(F, s):
    s02, s03, s23 = s
    up = F['uPoly']
    sc = F['sc']
    R = [fl(F['rTube'] * sc[k], SC) for k in range(6)]
    if F['useW3']:
        centred = F['w0'] == (-F['x3c'], 0) and F['w0u'] == (0, 0) and (F['w0v'] == (-F['hw3'], 0))
        a = up[0][0]
        linL = abs(F['x2c'] + a[0][0]) + abs(F['hw2'] + a[1][0]) + abs(a[2][0]) + imSum(up[0])
    else:
        centred = F['w0'] == (-F['x2c'], 0) and F['w0u'] == (-F['hw2'], 0) and (F['w0v'] == (0, 0))
        a = up[0][0]
        linL = abs(F['x3c'] + a[0][0]) + abs(a[1][0]) + abs(F['hw3'] + a[2][0]) + imSum(up[0])
    lin0 = linL <= R[0]
    q1 = sqrtSlotOk(up[1], s02, F['x2c'], F['hw2'], R[1], True)
    q2 = sqrtSlotOk(up[2], s02, F['x2c'], F['hw2'], R[2], True)
    q3 = sqrtSlotOk(up[3], s03, F['x3c'], F['hw3'], R[3], False)
    q4 = sqrtSlotOk(up[4], s03, F['x3c'], F['hw3'], R[4], False)
    rc = recipSlotOk(up[5], s23, F['x3c'] - F['x2c'], -F['hw2'], F['hw3'], R[5])
    signs = all((v in (1, -1) for v in s))
    ok = signs and centred and lin0 and q1[0] and q2[0] and q3[0] and q4[0] and rc[0]
    return ok


def pack(vals):
    """whole numbers of any sign -> one natural number: 8 bits for the width w, then w bits for each"""
    zs = [2 * v if v >= 0 else -2 * v - 1 for v in vals]
    w = max(1, max(z.bit_length() for z in zs))
    return w | sum(z << (8 + w * i) for i, z in enumerate(zs))


def unpack(n, count):
    w = n & 255
    m = (1 << w) - 1
    out = []
    for i in range(count):
        z = (n >> (8 + w * i)) & m
        out.append(z >> 1 if z % 2 == 0 else -(z >> 1) - 1)
    return out


def modulus(x, y):
    """the absolute value of x + iy in the very steps of the C library with which the certificates were made"""
    x, y = abs(x), abs(y)
    if x < y:
        x, y = y, x
    if y <= x * 2.0 ** -54:
        return x + y
    if y + y >= x:
        return math.sqrt(fused(y + y, x, (x - y) * (x - y)))
    return math.sqrt(fused(x, x, y * y))


def tile_radii(x2c_i, hw2_i, x3c_i, hw3_i, z_cub_i, Y_lin_i, weights):
    """the exact test of a tile in whole numbers, as Lean makes it; gives the two radii that pass, or None"""
    if not (hw2_i > 0 and hw3_i > 0 and all((p[1] >= 0 for p in z_cub_i))):
        return None
    x2_3, x3_3 = (tm3_varU(x2c_i, hw2_i), tm3_varV(x3c_i, hw3_i))
    x2_2, x3_2 = (tm2_varU(x2c_i, hw2_i), tm2_varV(x3c_i, hw3_i))
    f0, f1, f2, f3, f4, f5, f6 = evalF7_Hyb(z_cub_i, x2_3, x3_3)
    yf_ubs = [rowDotF_Hyb(Y_lin_i[i], f0, f1, f2, f3, f4, f5, f6) for i in range(7)]

    def contraction(sc_cur, mult_num):
        alpha_i = max((ce(yf_ubs[i] * SC, sc_cur[i]) for i in range(7)))
        r_tube_i = max(alpha_i * mult_num // 10 + (1 << 24), 1 << 28)
        uTube = [tm3_toTM2(z_cub_i[i], fl(r_tube_i * sc_cur[i], SC)) for i in range(7)]
        J = evalJ7Sparse_TM2(uTube, x2_2, x3_2)
        rho_nums = []
        for i in range(7):
            r = Y_lin_i[i]
            rn = 0
            for c in range(7):
                ms = COL_ROWS[c]
                acc = tm2_mulLin(r[ms[0]], J[ms[0], c])
                for m in ms[1:]:
                    acc = tm2_add(acc, tm2_mulLin(r[m], J[m, c]))
                q = tm2_subFromC(C_ONE, acc) if c == i else acc
                u_qc = tm2_absUb(q)
                rn += ce(u_qc * sc_cur[c], sc_cur[i])
            rho_nums.append(rn)
        return rho_nums, r_tube_i, uTube

    def radii(sc_cur, mult_list):
        best = None
        for idx_m, mult_num in enumerate(mult_list):
            rho_nums, r_tube_i, uTube = contraction(sc_cur, mult_num)
            if any((100 * rn >= 60 * SC for rn in rho_nums)):
                if idx_m == 0:
                    return None
                break
            r_cert_req = 1 << 22
            for i in range(7):
                rc_lo_need = ce((yf_ubs[i] + 2) * SC, SC - rho_nums[i]) + 4
                r_cert_req = max(r_cert_req, ce((rc_lo_need + 2) * SC, sc_cur[i]))
            r_cert_i = max(r_cert_req + r_cert_req // 20 + 64, 1 << 24)
            ok_k = all((10 < fl(r_tube_i * sc_cur[i], SC) and 0 < fl(r_cert_i * sc_cur[i], SC) and (100 * ce(r_cert_i * sc_cur[i], SC) < 70 * fl(r_tube_i * sc_cur[i], SC)) and (100 * rho_nums[i] < 60 * SC) and (100 * (yf_ubs[i] + ce(rho_nums[i] * fl(r_tube_i * sc_cur[i], SC), SC)) < 85 * fl(r_tube_i * sc_cur[i], SC)) and (yf_ubs[i] + ce(rho_nums[i] * fl(r_cert_i * sc_cur[i], SC), SC) < fl(r_cert_i * sc_cur[i], SC)) for i in range(7)))
            if not ok_k:
                if idx_m == 0:
                    return None
                break
            best = (r_cert_i, r_tube_i, uTube, rho_nums)
        if best is None:
            return None
        r_cert_i, r_tube_i, uTube, rho_nums = best
        A = tm2_add(tm2_sub(tm2_sub(uTube[0], uTube[1]), x2_2), x3_2)
        iB = tm2_muli(tm2_sub(tm2_mul(x3_2, uTube[0]), tm2_mul(x2_2, uTube[1])))
        d0 = tm2_half(tm2_sub(A, iB))
        d1 = tm2_half(tm2_add(A, iB))
        if not (0 < tm2_absLb(d0) and 0 < tm2_absLb(d1)):
            return None

        def ok_pair(p, q, scp, scq):
            rcp = ce(r_cert_i * scp, SC)
            rtq = fl(r_tube_i * scq, SC)
            pc = ([(c[0], -c[1]) for c in p[0]], p[1])
            return tm3_absUb(tm3_sub(pc, q)) + rcp < rtq
        if not (ok_pair(z_cub_i[0], z_cub_i[0], sc_cur[0], sc_cur[0]) and ok_pair(z_cub_i[1], z_cub_i[1], sc_cur[1], sc_cur[1]) and ok_pair(z_cub_i[2], z_cub_i[3], sc_cur[2], sc_cur[3]) and ok_pair(z_cub_i[3], z_cub_i[2], sc_cur[3], sc_cur[2]) and ok_pair(z_cub_i[4], z_cub_i[5], sc_cur[4], sc_cur[5]) and ok_pair(z_cub_i[5], z_cub_i[4], sc_cur[5], sc_cur[4]) and ok_pair(z_cub_i[6], z_cub_i[6], sc_cur[6], sc_cur[6])):
            return None
        return r_cert_i, r_tube_i
    return radii(weights, (23, 50, 120))


def fold_passes(F):
    """the exact test of a fold certificate in whole numbers, as Lean makes it"""
    up = F['uPoly']
    sc = F['sc']
    if not (F['hw2'] > 0 and F['hw3'] > 0 and (F['rT'] > 0) and (F['rCert'] > 0) and (F['rTube'] > 0) and all((s > 0 for s in sc)) and all((p[1] >= 0 for p in up))):
        return False
    def is_real_m9(p):
        return all((c[1] == 0 for c in p[0]))

    def is_conj_m9(p, q):
        return p[1] == q[1] and all((p[0][k][0] == q[0][k][0] and p[0][k][1] == -q[0][k][1] for k in range(9)))
    if not (F['w0'][1] == 0 and F['w0u'][1] == 0 and (F['w0v'][1] == 0) and (sc[1] == sc[2]) and (sc[3] == sc[4]) and is_real_m9(up[0]) and is_conj_m9(up[1], up[2]) and is_conj_m9(up[3], up[4]) and is_real_m9(up[5])):
        return False
    x2 = m9_varUx(F['x2c'], F['hw2'])
    x3 = m9_varVy(F['x3c'], F['hw3'])
    wt = m9_varTauAff(F['w0'], F['w0u'], F['w0v'], F['rT'])
    useW3 = F['useW3']
    W2p, W3p = (wt, up[0]) if not useW3 else (up[0], wt)
    fs = evalF7_M9(W2p, W3p, up[1], up[2], up[3], up[4], up[5], x2, x3)
    Y6 = F['Y6']
    yfs = [m9_absUb(dotRow6(Y6[i], fs[:6])) for i in range(6)]
    uTube = [m9_addErr(up[k], fl(F['rTube'] * sc[k], SC)) for k in range(6)]
    W2, W3 = (wt, uTube[0]) if not useW3 else (uTube[0], wt)
    v02, v12, v03, v13, v23 = (uTube[1], uTube[2], uTube[3], uTube[4], uTube[5])
    Ix2 = m9_subFromC((0, SC), x2)
    mIx2 = m9_subFromC((0, -SC), x2)
    Ix3 = m9_subFromC((0, SC), x3)
    mIx3 = m9_subFromC((0, -SC), x3)
    x23 = m9_sub(x2, x3)
    L02 = m9_mul(Ix2, m9_subFromC((0, SC), W2))
    L12 = m9_mul(mIx2, m9_subFromC((0, -SC), W2))
    L03 = m9_mul(Ix3, m9_subFromC((0, SC), W3))
    L13 = m9_mul(mIx3, m9_subFromC((0, -SC), W3))
    L23 = m9_mul(x23, m9_sub(W2, W3))
    v02_2 = m9_sq(v02)
    v12_2 = m9_sq(v12)
    v03_2 = m9_sq(v03)
    v13_2 = m9_sq(v13)
    v23_2 = m9_sq(v23)
    a = m9_mul(v02_2, v02)
    b = m9_mul(v12_2, v12)
    c = m9_mul(v03_2, v03)
    d = m9_mul(v13_2, v13)
    A = m9_add(m9_sub(m9_sub(W2, W3), x2), x3)
    iB = m9_mulI(m9_sub(m9_mul(x3, W2), m9_mul(x2, W3)))
    d0 = m9_half(m9_sub(A, iB))
    d1 = m9_half(m9_add(A, iB))
    dd12 = m9_half(m9_addC(m9_mulI(x3), (SC, 0)))
    dd02 = m9_half(m9_subFromC((SC, 0), m9_mulI(x3)))
    dd13 = m9_half(m9_subFromC((-SC, 0), m9_mulI(x2)))
    dd03 = m9_half(m9_addC(m9_mulI(x2), (-SC, 0)))
    j00 = m9_neg(m9_mul(v02_2, Ix2))
    j02 = m9_mul(m9_scaleInt(2, v02), L02)
    j10 = m9_neg(m9_mul(v12_2, mIx2))
    j13 = m9_mul(m9_scaleInt(2, v12), L12)
    j21 = m9_neg(m9_mul(v03_2, Ix3))
    j24 = m9_mul(m9_scaleInt(2, v03), L03)
    j31 = m9_neg(m9_mul(v13_2, mIx3))
    j35 = m9_mul(m9_scaleInt(2, v13), L13)
    j40 = m9_mul(v23_2, x23)
    j41 = m9_neg(j40)
    j46 = m9_mul(m9_scaleInt(2, v23), L23)
    j50 = m9_sub(m9_mul(dd12, m9_sub(a, c)), m9_mul(dd02, m9_sub(b, d)))
    j51 = m9_sub(m9_mul(dd13, m9_sub(a, c)), m9_mul(dd03, m9_sub(b, d)))
    j52 = m9_mul(d1, m9_scaleInt(3, v02_2))
    j53 = m9_neg(m9_mul(d0, m9_scaleInt(3, v12_2)))
    j54 = m9_neg(m9_mul(d1, m9_scaleInt(3, v03_2)))
    j55 = m9_mul(d0, m9_scaleInt(3, v13_2))
    rhos = []
    for i in range(6):
        r = Y6[i]
        if not useW3:
            c0 = m9_add(m9_add(m9_mulC80(r[2], j21), m9_mulC80(r[3], j31)), m9_add(m9_mulC80(r[4], j41), m9_mulC80(r[5], j51)))
        else:
            c0 = m9_add(m9_add(m9_mulC80(r[0], j00), m9_mulC80(r[1], j10)), m9_add(m9_mulC80(r[4], j40), m9_mulC80(r[5], j50)))
        cols = [c0, m9_add(m9_mulC80(r[0], j02), m9_mulC80(r[5], j52)), m9_add(m9_mulC80(r[1], j13), m9_mulC80(r[5], j53)), m9_add(m9_mulC80(r[2], j24), m9_mulC80(r[5], j54)), m9_add(m9_mulC80(r[3], j35), m9_mulC80(r[5], j55)), m9_mulC80(r[4], j46)]
        rho_i = 0
        for k in range(6):
            p = m9_subFromC((SC, 0), cols[k]) if k == i else cols[k]
            ab = m9_absUb(p)
            rho_i += ce(ab * sc[k], sc[i])
        rhos.append(rho_i)
    rhoMax = max(rhos)
    for i in range(6):
        rtI = fl(F['rTube'] * sc[i], SC)
        rcLoI = fl(F['rCert'] * sc[i], SC)
        rcI = ce(F['rCert'] * sc[i], SC)
        if not (10 < rtI and 0 < rcLoI and (100 * rcI < 70 * rtI)):
            return False
        if not 100 * rhos[i] < 60 * SC:
            return False
        if not 100 * (yfs[i] + ce(rhos[i] * rtI, SC)) < 85 * rtI:
            return False
        if not yfs[i] + ce(rhos[i] * rcLoI, SC) < rcLoI:
            return False
    uCert = [m9_addErr(up[k], ce(F['rCert'] * sc[k], SC)) for k in range(6)]
    W2c, W3c = (wt, uCert[0]) if not useW3 else (uCert[0], wt)
    f6 = evalF7_M9(W2c, W3c, uCert[1], uCert[2], uCert[3], uCert[4], uCert[5], x2, x3)[6]
    f6Rest = c80_norm1(f6[0][0]) + c80_norm1(f6[0][1]) + c80_norm1(f6[0][2]) + c80_norm1(f6[0][3]) + c80_norm1(f6[0][5]) + c80_norm1(f6[0][6]) + c80_norm1(f6[0][7]) + c80_norm1(f6[0][8]) + f6[1]
    f6C2Lb = max(abs(f6[0][4][0]), abs(f6[0][4][1]))
    if not f6Rest < f6C2Lb:
        return False
    return True


CIRCLE = [(1.0, 0.0),
          (0.7071067811865476, 0.7071067811865475),
          (6.123233995736766e-17, 1.0),
          (-0.7071067811865475, 0.7071067811865476),
          (-1.0, 1.2246467991473532e-16),
          (-0.7071067811865477, -0.7071067811865475),
          (-1.8369701987210297e-16, -1.0),
          (0.7071067811865474, -0.7071067811865477)]


def bits(v):
    """a pair of doubles as whole numbers in units of 2^-80"""
    return f64_to_i80(v[0]), f64_to_i80(v[1])


def even(v):
    """the same for the numbers of a fold certificate: halves go to the even number"""
    return int(round(v[0] * SC)), int(round(v[1] * SC))


def fused(a, b, c):
    """a * b + c, rounded once"""
    return PM.fma(a, b, c)


def closed_form(x, y, signs):
    """the solution in which all bodies lie on a line; x, y: the parameters"""
    a = signs[0] * 2 / math.sqrt(1 + x * x)
    b = signs[1] * 2 / math.sqrt(1 + y * y)
    return [complex(v) for v in (-x, -y, a, a, b, b, signs[2] * 2 / (y - x))]


def tile(box, root, form, weights=None, corrections=()):
    """root: 14 whole numbers, or the three signs of the solution with a closed form; form: "a" or "c"; weights: where the plain
    ones do not pass, for each unknown 0 (plain), 1 or 2 (0.35 or 2.8 times the plain one) or the number itself;
    corrections: pairs of field and difference"""
    x0, x1, y0, y1 = box
    c2, h2, c3, h3 = (x0 + x1) // 2, (x1 - x0) // 2, (y0 + y1) // 2, (y1 - y0) // 2
    sky = form == "a"
    x, y = c2 / SC, c3 / SC
    if len(root) == 3:
        z = PT.newton(closed_form(x, y, root), x, y, sky)
        if z is None:
            return None
    else:
        z = [complex(root[2 * i] / SC, root[2 * i + 1] / SC) for i in range(7)]
    curve, inverse = PT.witness(z, x, y, h2 / SC, h3 / SC, sky)
    v = [c2, h2, c3, h3]
    for r in curve:
        for q in r:
            v += [f64_to_i80(q.real), f64_to_i80(q.imag)]
        v.append(0)
    for i in range(7):
        for j in range(7):
            for m in range(3):
                v += bits(inverse[m][i][j])
    for f, d in corrections:
        v[f] += d
    C = [([(v[k], v[k + 1]) for k in range(4 + 21 * i, 24 + 21 * i, 2)], 0) for i in range(7)]
    Y = [[tuple((v[k], v[k + 1]) for k in range(151 + 42 * i + 6 * j, 157 + 42 * i + 6 * j, 2)) for j in range(7)] for i in range(7)]
    w = []
    for q, k in zip(z, weights or (0,) * 7):
        b = max(modulus(q.real, q.imag), 0.1)
        w.append(k if k > 2 else f64_to_i80((b, 0.35 * b, 2.8 * b)[k]))
    r = tile_radii(c2, h2, c3, h3, C, Y, w)
    if r is None:
        return None
    return v + list(r) + w + [3]


def six(w, x2, x3, u, sky):
    """the first six equations solved for the last six unknowns, the first one given"""
    for _ in range(18):
        F, J = PT.values([w] + u, x2, x3)
        J = [r[1:] for r in J[:6]]
        if PT.largest(F[:6]) < 1e-14:
            return u, J
        d = PT.cx(PM.solve(PT.pairs(J), PT.vec(F[:6]), sky))
        u = [a - b for a, b in zip(u, d)]
        if PT.largest(d) > 5.0:
            return None, None
    F, J = PT.values([w] + u, x2, x3)
    if PT.largest(F[:6]) > 1e-11:
        return None, None
    return u, [r[1:] for r in J[:6]]


POINTS = [(0.0, 0.0, 0j)] + [(0.0, 0.0, 0.85 * complex(*c)) for c in CIRCLE]


for q in (-1.0, 1.0):
    POINTS += [(q, 0.0, 0j), (q, 0.0, 0.5 + 0j), (q, 0.0, -0.5 + 0j)]


for q in (-1.0, 1.0):
    POINTS += [(0.0, q, 0j), (0.0, q, 0.5 + 0j), (0.0, q, -0.5 + 0j)]


POINTS += [(p, q, 0j) for p in (-1.0, 1.0) for q in (-1.0, 1.0)]


def fold(box, radius, signs, form, weights=None):
    """box, radius and signs are enough; weights only where the plain ones do not pass"""
    x0, x1, y0, y1 = box
    c2, h2, c3, h3 = (x0 + x1) // 2, (x1 - x0) // 2, (y0 + y1) // 2, (y1 - y0) // 2
    sky = form == "a"
    x, hx, y, hy, rT = c2 / SC, h2 / SC, c3 / SC, h3 / SC, radius / SC
    a = signs[0] * 2 / math.sqrt(1 + x * x)
    b = signs[1] * 2 / math.sqrt(1 + y * y)
    start = [complex(v) for v in (-y, a, a, b, b, signs[2] * 2 / (y - x))]
    w0, w1 = complex(-c2 / SC), complex(-h2 / SC)
    u0, J0 = six(w0, x, y, start, sky)
    if u0 is None:
        return None
    Y6 = [[even(q) for q in r] for r in PM.inverse(PT.pairs(J0), sky)]
    U = []
    for p, q, t in POINTS:
        u = u0
        if abs(t) > 0.3:
            m, _ = six(w0 + w1 * p + 0j * q + 0.5 * rT * t, x + hx * p, y + hy * q, u0, sky)
            if m is not None:
                u = m
        u, _ = six(w0 + w1 * p + 0j * q + rT * t, x + hx * p, y + hy * q, u, sky)
        if u is None:
            return None
        U.append(PT.vec(u))
    K = PM.least_squares([[r[j] for r in U] for j in range(6)], form)
    up = [([even(c) for c in k], 0) for k in K]
    up[0] = ([(c[0], 0) for c in up[0][0]], 0)
    up[5] = ([(c[0], 0) for c in up[5][0]], 0)
    for i, j in ((1, 2), (3, 4)):
        m = [((p[0] + q[0]) // 2, (p[1] - q[1]) // 2) for p, q in zip(up[i][0], up[j][0])]
        up[i], up[j] = (m, 0), ([(c[0], -c[1]) for c in m], 0)
    F = dict(x2c=c2, hw2=h2, x3c=c3, hw3=h3, useW3=0, w0=(-c2, 0), w0u=(-h2, 0), w0v=(0, 0), rT=radius, uPoly=up, Y6=Y6, killMode=1)
    X, Z, T = m9_varUx(c2, h2), m9_varVy(c3, h3), m9_varTauAff(F["w0"], F["w0u"], F["w0v"], radius)
    f = evalF7_M9(T, up[0], up[1], up[2], up[3], up[4], up[5], X, Z)
    size = [m9_absUb(dotRow6(Y6[i], f[:6])) for i in range(6)]
    top = max(max(q, 1) for q in size)
    w = list(weights) if weights else [max(1 << 40, int(round((max(q, 1) / top) * SC))) for q in size]
    if not weights:
        w[1] = w[2] = max(w[1], w[2])
        w[3] = w[4] = max(w[3], w[4])
    need = max(ce(size[i] * SC, w[i]) for i in range(6))
    for p, q in ((1.30, 2.2), (1.55, 2.2), (2.10, 2.2), (1.30, 3.2), (1.30, 5.0)):
        r = max(int(need * p) + (1 << 24), 1 << 28)
        F.update(rCert=r, rTube=max(int(r * q), r * 16 // 10 + 64), sc=w)
        if fold_passes(F) and d0d1_ok(F) and anchor_ok(F, signs):
            break
    else:
        return None
    v = [c2, h2, c3, h3, 0, -c2, 0, -h2, 0, 0, 0, radius]
    for c9, e in up:
        for c in c9:
            v += c
        v.append(e)
    for r6 in Y6:
        for c in r6:
            v += c
    return v + [F["rCert"], F["rTube"]] + w + [1] + [int(q) for q in signs]
