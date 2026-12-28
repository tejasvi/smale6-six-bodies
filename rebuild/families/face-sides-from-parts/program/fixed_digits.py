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
"""The floating point of a certificate, written so that its last digits do not hang on the processor.

They would do so in four places: the constant matrices of the fit, which numpy computes a little differently on different
processors; the length of the pieces in which its library adds up long products; the steps in which it solves small linear
systems; and the product of complex arrays, which numpy fuses where the processor can. Here data/digits holds the matrices
as an AMD processor with AVX-512 computed them (the 8 bytes of each number as hexadecimal digits), product.c adds up in pieces of fixed length, fixed_solve.c writes out the
solves step by step as they go with AVX-512, and equations.c the equations of a chart with their derivatives.
"""
import ctypes, lzma, os
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), 'data', 'digits')
PIECE = 256
READ = {}
LIB, SOL, EQU = (ctypes.CDLL(os.path.join(HERE, n + '.so')) for n in ('product', 'fixed_solve', 'equations'))


def at(A):
    return ctypes.c_void_p(A.ctypes.data)


def matrix(name):
    if name not in READ:
        with lzma.open(os.path.join(DATA, name + '.txt.xz'), 'rt') as f:
            rows, columns = map(int, f.readline().split())
            READ[name] = np.frombuffer(bytes.fromhex(f.read().replace('\n', '')), '<f8').reshape(rows, columns)
    return READ[name]


def product(A, B, piece=PIECE):
    """A B for a real matrix A and a complex matrix B, added up in pieces of fixed length"""
    k, cut = A.shape[1], [0]
    while cut[-1] < k:
        m = k - cut[-1]
        cut.append(cut[-1] + (piece if m >= 2 * piece else (m // 2 + 3) // 4 * 4 if m > piece else m))
    A, B = np.ascontiguousarray(A, float), np.ascontiguousarray(B, complex)
    C = np.empty((A.shape[0], B.shape[1]), complex)
    LIB.product(A.shape[0], k, B.shape[1], at(A), at(B), len(cut), (ctypes.c_int * len(cut))(*cut), at(C))
    return C


def solve(J, f):
    """x with J x = f for many complex systems at once; J: count x n x n, f: count x n"""
    J, f = np.ascontiguousarray(J, complex), np.ascontiguousarray(f, complex)
    x = np.empty_like(f)
    if SOL.fixed_zsolve(1, J.shape[1], len(J), at(J), at(f), at(x)):
        raise np.linalg.LinAlgError('Singular matrix')
    return x


def inverse(J):
    J = np.ascontiguousarray(J, complex)
    X = np.empty_like(J)
    if SOL.fixed_zinv(1, J.shape[1], len(J), at(J), at(X)):
        raise np.linalg.LinAlgError('Singular matrix')
    return X


def solve_real(A, f):
    A, f = np.ascontiguousarray(A, float), np.ascontiguousarray(f, float)
    x = np.empty_like(f)
    if SOL.fixed_dsolve(1, len(f), at(A), at(f), at(x)):
        raise np.linalg.LinAlgError('Singular matrix')
    return x


class Equations:
    """values and derivatives of a straight-line program at many points; what follows from constants alone is worked out here"""
    CODE = {'var': 0, 'add': 2, 'sub': 3, 'mul': 4, 'neg': 5, 'kmul': 6}

    def __init__(s, prog, N, out):
        op, a, b, k, c = [], [], [], [], []     # c = the value of a register that hangs on constants only, else None
        for t in prog:
            o = t[0]
            x = c[t[1]] if o in ('add', 'sub', 'mul', 'neg', 'kmul') else None
            y = c[t[2]] if o in ('add', 'sub', 'mul') else None
            w = None
            if o == 'cst':
                w = complex(t[1], t[2])
            elif o == 'cstD':
                w = complex(t[1], t[2]) / 2.0 ** t[3]
            elif o == 'neg' and x is not None:
                w = -x
            elif o == 'kmul' and x is not None:
                w = complex(t[2], t[3]) * x
            elif x is not None and y is not None:
                w = x + y if o == 'add' else x - y if o == 'sub' else x * y
            c.append(w)
            op.append(s.CODE[o] if w is None else 1)
            a.append(t[1] if w is None else 0)
            b.append(t[2] if w is None and o in ('add', 'sub', 'mul') else 0)
            k.append(complex(t[2], t[3]) if w is None and o == 'kmul' else w or 0j)
        s.n, s.N = len(op), N
        s.op, s.a, s.b = (np.array(v, np.intc) for v in (op, a, b))
        s.k, s.out = np.array(k, complex), np.array(out, np.intc)

    def __call__(s, X, P):
        X, P = np.ascontiguousarray(X, complex), np.ascontiguousarray(P, float)
        F, J = np.empty((len(X), s.N), complex), np.empty((len(X), s.N, s.N), complex)
        if EQU.equations(s.n, at(s.op), at(s.a), at(s.b), at(s.k), s.N, ctypes.c_long(len(X)), at(X), at(P), at(s.out), at(F), at(J)):
            raise MemoryError
        return F, J
