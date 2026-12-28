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
"""fit.py: the polynomial of degree 2 in two variables that comes closest to 25 values on 5 x 5 points, in plain double steps.

The points are (u, v) with u and v in -1, -1/2, 0, 1/2, 1, u outside; the six terms are 1, u, v, u^2, u v, v^2. The certificates hold the last
digits that numpy.linalg.lstsq gave for this (the routine gelsd of LAPACK with the library OpenBLAS, the same on all processors). As the
points never change, everything that the routine makes out of them is a constant: six reflections that bring the matrix of the terms to a
triangle (Q), reflections from the left and from the right that bring the triangle to two diagonals (LEFT, RIGHT), a fifth of the singular
values (S) and the singular vectors (U, V). Only their work on the 25 values is done here, in the order of the library.
A line of Q, LEFT and RIGHT is one reflection 1 - tau w w^T on the last places of the column: tau, then w without its leading 1.
All numbers are doubles in hexadecimal digits; fma(a, b, c) = a b + c with one rounding."""
from small_inverse import fma


def rows(text):
    return [[float.fromhex(x) for x in line.split()] for line in text.split("\n") if line]


Q = rows("""
1.3333333333333p+0 1.5555555555555p-3 1.5555555555555p-3 1.5555555555555p-3 1.5555555555555p-3 1.5555555555555p-3 1.5555555555555p-3 1.5555555555555p-3 1.5555555555555p-3 1.5555555555555p-3 1.5555555555555p-3 1.5555555555555p-3 1.5555555555555p-3 1.5555555555555p-3 1.5555555555555p-3 1.5555555555555p-3 1.5555555555555p-3 1.5555555555555p-3 1.5555555555555p-3 1.5555555555555p-3 1.5555555555555p-3 1.5555555555555p-3 1.5555555555555p-3 1.5555555555555p-3 1.5555555555555p-3
1.3c56fbbbfdf4dp+0 1.86a49092c182fp-3 1.86a49092c182fp-3 1.86a49092c182fp-3 1.3883a6dbce026p-4 1.3883a6dbce026p-4 1.3883a6dbce026p-4 1.3883a6dbce026p-4 1.3883a6dbce026p-4 -1.3883a6dbce025p-5 -1.3883a6dbce025p-5 -1.3883a6dbce025p-5 -1.3883a6dbce025p-5 -1.3883a6dbce025p-5 -1.3883a6dbce025p-3 -1.3883a6dbce025p-3 -1.3883a6dbce025p-3 -1.3883a6dbce025p-3 -1.3883a6dbce025p-3 -1.1173320054421p-2 -1.1173320054421p-2 -1.1173320054421p-2 -1.1173320054421p-2 -1.1173320054421p-2
1.10abf63641e5fp+0 1.8d242ec57eba3p-3 1.4e8824fae1ba1p-2 -1.b75f5c4e64818p-3 -1.4ee6823c3f8f6p-4 1.a1e3684893c89p-5 1.7864f54269abfp-3 1.442888395732ep-2 -1.cc1e95d1798fcp-3 -1.7864f54269ac0p-4 1.4ee6823c3f8f5p-5 1.63a5bbbf549dbp-3 1.39c8eb77ccabcp-2 -1.e0ddcf548e9e2p-3 -1.a1e3684893c89p-4 1.f7d3385fd6ac6p-6 1.4ee6823c3f8f5p-3 1.2f694eb64224ap-2 -1.f59d08d7a3ac6p-3 -1.cb61db4ebde52p-4 1.51d96c472e3a0p-6 1.3a2748b92a811p-3 1.2509b1f4b79d7p-2
1.214432bc14111p+0 1.89761b94d1507p-4 -1.fb695717dc820p-4 -1.24801e9e2bb3ep-3 -1.4b4b91b06926dp-3 -1.721704c2a699ap-3 -1.98e277d4e40c9p-3 -1.aa0e881ee97a0p-3 -1.d0d9fb3126ecfp-3 -1.f7a56e43645fdp-3 -1.0f3870aad0e95p-2 -1.229e2a33efa2cp-2 -1.4a49774b266dcp-4 -1.97e05d6fa1539p-4 -1.e57743941c398p-4 -1.198714dc4b8fap-3 -1.405287ee89029p-3 1.08845cf00a43fp-2 1.ea3d46cdd7150p-3 1.c371d3bb99a21p-3 1.9ca660a95c2f3p-3 1.75daed971ebc4p-3
1.6f87ebaae9c0cp+0 -1.8c2a49c24f0c8p-5 1.0c9ce1d6c3fe8p-6 1.4c6395cc89859p-4 1.2acff991b105bp-3 1.af6e283d1d48ap-3 1.8d7e623bea649p-4 1.796d3c60b03cap-4 1.655c16857614ap-4 1.514af0aa3becap-4 1.3d39cacf01c4ap-4 1.9dc5f99f67133p-3 1.0516a518c0a84p-3 1.b19d424868f55p-5 -1.62401fa4616cfp-6 -1.89eeb0f665313p-4 1.1104e389e0efep-2 1.f56761e8243b6p-4 -1.6513295ced215p-6 -1.53f87b4b4d661p-3 -1.3da748b57e93fp-2
1.29d7f17f49b8ap+0 -1.44631b8925d26p-3 -1.01da7bc783ab3p-2 -1.1e3d40ac358d1p-3 1.6c04091f4f89cp-3 1.3b5f31b40eb20p-4 -1.9f5d5dddff864p-3 -1.1bd060d6a98c0p-2 -1.2b1a9293f35cap-3 1.86352f6e1fac4p-3 1.4192b67eaf031p-5 -1.c599d0e1cd2c6p-3 -1.1b675e3d49661p-2 -1.033a152aa51e8p-3 1.d524250dfbdc8p-3 1.bebc8db2e1b0dp-6 -1.b71874948ec4fp-3 -1.009f73fb63393p-2 -1.4d3790e095a59p-4 1.2c6874ff720d3p-2
""")
LEFT = rows("""
1.0000000000001p+0 -1.857273df710dep-53 -1.6a09e667f3bccp-1 -1.5a2cd8c69d61ap-53 -1.6a09e667f3bcbp-1
1.7c2619b770ef5p+0 -1.2b7d7d87532dbp-2 1.10fb94b56f13bp-2 -1.bea0599c13983p-2
1.7b73d24a6070dp+0 1.2a8698e491c98p-1 -1.8c30bf0dd881ap-4
1.ceb5ea59e9f15p+0 1.4e3641ca1d56dp-2
""")
U = rows("""
-1.aadcc96a32c08p-3 1.f4c1554c5ac5dp-1 0.0p+0 0.0p+0 0.0p+0 0.0p+0
0.0p+0 0.0p+0 -1.34fe1ddf51f89p-3 -1.ad85c5d01f083p-2 1.ca511bc227ecdp-1 0.0p+0
0.0p+0 0.0p+0 1.955e11819199cp-2 1.9bb392b5c5c5ep-1 1.c628d618843b1p-2 0.0p+0
0.0p+0 0.0p+0 1.cfc8d29505b78p-1 -1.af62db67f1c03p-2 -1.6e6b7b6ed65c3p-5 0.0p+0
0.0p+0 0.0p+0 0.0p+0 0.0p+0 0.0p+0 1.0000000000000p+0
1.f4c1554c5ac5dp-1 1.aadcc96a32c08p-3 0.0p+0 0.0p+0 0.0p+0 0.0p+0
""")
S = rows("""
1.56a30bc8c7807p-2 1.ac5eb3f7ab2f4p-2 1.0000000000000p-1 1.6a09e667f3bcdp-1 1.6a09e667f3bcdp-1 1.400e1e2015b77p+0
""")
V = rows("""
1.3eedc81c053e0p-1 0.0p+0 -0.0p+0 -0.0p+0 0.0p+0 -1.9088fef02087dp-1
-1.9088fef02087dp-1 0.0p+0 -0.0p+0 -0.0p+0 0.0p+0 -1.3eedc81c053e0p-1
-0.0p+0 1.dcfcdb8584877p-3 -1.05c636e077e2ap-1 -1.a78df278ab915p-1 0.0p+0 -0.0p+0
-0.0p+0 1.d474b5f06017dp-2 -1.62d79429e1c2cp-1 1.1d405a3c07acep-1 0.0p+0 -0.0p+0
-0.0p+0 1.b76337c7c59a5p-1 1.0433d31e4ac9ep-1 -1.28e414611d144p-4 0.0p+0 -0.0p+0
-0.0p+0 0.0p+0 -0.0p+0 -0.0p+0 1.0000000000000p+0 -0.0p+0
""")
RIGHT = rows("""
1.f85e4ec0404cbp+0 -1.f7d77b054fb2bp-4
1.207e15725acf2p+0 -1.6ae5508d17e34p-1 -1.0b359751c5c1bp-1
1.71613b12be168p+0 1.d3820a0734a44p-2 -1.6ad8e20fc50bap-2 1.d3820a0734a44p-3
1.0000000000000p+0 0.0p+0 -1.6a09e667f3bcdp-1 0.0p+0 -1.6a09e667f3bcbp-1
""")


def reflect(c, line):
    tau, w = line[0], line[1:]
    m = len(w)
    at, k = len(c) - m, m - m % 4
    p = q = t = 0.0
    for j in range(0, k, 2):                            # the sum runs in two lanes, its last m % 4 terms alone
        p, q = fma(c[at + j], w[j], p), fma(c[at + j + 1], w[j + 1], q)
    for j in range(k, m):
        t += c[at + j] * w[j]
    s = (p + q + t if k else t) + c[at - 1]
    c[at - 1] -= tau * s
    s, k = -tau * s, m - m % 16
    for j in range(m):                                  # blocks of 16 with fused steps
        c[at + j] = fma(s, w[j], c[at + j]) if j < k else c[at + j] + s * w[j]


def turn(M, c):
    out = []
    for row in M:
        s = 0.0
        for x, y in zip(row, c):
            s = fma(x, y, s)
        out.append(s)
    return out


def fit(values):
    """25 real values -> the six coefficients"""
    c = list(values)
    for line in Q:
        reflect(c, line)
    c = c[:6]
    for line in LEFT:
        reflect(c, line)
    c = [x * (1.0 / s) for x, s in zip(turn(U, c), S[0])]
    c = [x * 0.2 for x in turn(V, c)]
    for line in RIGHT:
        reflect(c, line)
    return c
