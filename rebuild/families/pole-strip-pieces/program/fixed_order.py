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
"""Every step in double precision whose last digits would depend on the processor or on a library, in a fixed order: numbers.c for the tube, plain steps here for the leaf.

The texts were written with one matrix library on three kinds of processors: a (AMD with AVX-512), b (Intel with AVX-512), c (without AVX-512). The kind says in which
order the library adds a long sum and which products it rounds alone; the constant matrices of the fit stand in data/fit.xz for each kind.

Sources. numbers.c carries its own notice. length: C. F. Borges, An Improved Algorithm for hypot(a,b), arXiv:1904.09481 (2019). root: the steps of cmath.sqrt of
CPython 3.14 (Modules/cmathmodule.c, Copyright (c) 2001 Python Software Foundation; All Rights Reserved; SPDX-License-Identifier: PSF-2.0, its text: LICENSE_PSF-2.0.txt beside this file),
written anew in Python without the special values. The rest was written for these texts."""
import ctypes, lzma, math, os
import numpy as np
KIND = {'a': (0, 256), 'b': (0, 128), 'c': (1, 192)}
OPS = dict(var=0, cst=1, add=2, sub=3, mul=4, neg=5, kmul=6)
LIB = ctypes.CDLL(os.environ['NUMBERS_LIB'])
FIT = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data', 'fit.xz')
_t = {}
ptr = lambda a: a.ctypes.data_as(ctypes.POINTER(ctypes.c_double))
ints = lambda v: (ctypes.c_int * len(v))(*v)
doubles = lambda v: (ctypes.c_double * len(v))(*v)

def table(name, kind):
    if not _t:
        with lzma.open(FIT, 'rt') as h:
            for l in h:
                n, z, m, k, x = l.split()
                for q in z:
                    _t[n, q] = np.frombuffer(bytes.fromhex(x), dtype='<f8').reshape(int(m), int(k)).astype(float)
    return _t[name, kind]

def product(A, B, piece=1 << 20):
    B = np.ascontiguousarray(B, dtype=complex)
    A = np.ascontiguousarray(A, dtype=float)
    m, k = A.shape
    n = B.shape[1]
    cut = [0]
    while cut[-1] < k:
        r = k - cut[-1]
        cut.append(cut[-1] + (piece if r >= 2 * piece else (r // 2 + 3) // 4 * 4 if r > piece else r))
    C = np.empty((m, n), complex)
    if LIB.product(m, k, n, ptr(A), ptr(B), len(cut), ints(cut), ptr(C)):
        raise MemoryError
    return C

def prepare(s, kind):
    s.form, s.piece = KIND[kind]
    s.U, s.Q, s.U27, s.PC, s.PY, s.P27 = (table(n, kind) for n in ('U', 'Q', 'U27', 'PC', 'PY', 'P27'))
    K, e = ({}, [])
    for i, t in enumerate(s.cprog):
        o, v = (t[0], None)
        if o == 'cst':
            v = complex(t[1], t[2])
        elif o == 'cstD':
            v = complex(t[1], t[2]) / 2.0 ** t[3]
        elif o in ('add', 'sub', 'mul') and t[1] in K and (t[2] in K):
            v = K[t[1]] + K[t[2]] if o == 'add' else K[t[1]] - K[t[2]] if o == 'sub' else K[t[1]] * K[t[2]]
        elif o == 'neg' and t[1] in K:
            v = -K[t[1]]
        elif o == 'kmul' and t[1] in K:
            v = complex(t[2], t[3]) * K[t[1]]
        if v is not None:
            K[i] = v
            e.append((1, 0, 0, v.real, v.imag))
        else:
            e.append((OPS[o], t[1], t[2] if o in ('add', 'sub', 'mul') else 0, float(t[2]) if o == 'kmul' else 0.0, float(t[3]) if o == 'kmul' else 0.0))
    e = list(zip(*e))
    s.eq = (len(e[0]), ints(e[0]), ints(e[1]), ints(e[2]), doubles(e[3]), doubles(e[4]), s.N)
    s.eo = ints(s.outB)

def newton(s, X, P, its, tol):
    X = np.array(X, dtype=complex, order='C')
    P = np.ascontiguousarray(P, dtype=float)
    n = len(X)
    res = np.empty(n)
    J = np.empty((n, s.N, s.N), complex)
    bad = LIB.newton(*s.eq, n, ptr(X), ptr(P), s.eo, its, ctypes.c_double(tol), ptr(res), ptr(J), s.form)
    if bad > 1:
        raise ValueError('newton')
    return (X, np.full(n, np.inf) if bad else res, J)

def inverse(s, J):
    J = np.ascontiguousarray(J, dtype=complex)
    Y = np.empty_like(J)
    if LIB.inverse(len(J), s.N, ptr(J), ptr(Y), s.form):
        raise ValueError('inverse')
    return Y

def solution(s, A, b):
    A = np.ascontiguousarray(A, dtype=float)
    x = np.array(b, dtype=float)
    if LIB.solution(len(x), ptr(A), ptr(x), s.form):
        raise ValueError('solution')
    return x

def largest(b):
    b = [[float(v) for v in r] for r in b]
    x = [1.0] * len(b)
    for _ in range(100000):
        y = [sum((u * v for u, v in zip(r, x))) for r in b]
        q = [u / v for u, v in zip(y, x)]
        if max(q) < 1:
            return 0.0
        if min(q) >= 1:
            return 2.0
        m = max(y)
        x = [u / m + 1e-09 * v for u, v in zip(y, x)]
    return 0.0 if max(q) < 1 else 2.0

def times(a, b):
    a = np.asarray(a, complex)
    b = np.asarray(b, complex)
    a, b = np.broadcast_arrays(a, b)
    a, b = (np.array(a, order='C'), np.array(b, order='C'))
    c = np.empty_like(a)
    LIB.times(a.size, ptr(a), ptr(b), ptr(c))
    return c
if hasattr(math, 'fma'):
    fma = math.fma
else:
    from fractions import Fraction

    def fma(x, y, z):
        return float(Fraction(x) * Fraction(y) + Fraction(z))

def length(z):
    a, b = (abs(float(z.real)), abs(float(z.imag)))
    if a < b:
        a, b = (b, a)
    if b <= a * 2.0 ** (-54):
        return a + b
    t, u = (b + b, a - b)
    return math.sqrt(fma(t, a, u * u)) if t >= a else math.sqrt(fma(a, a, b * b))

def root(z):
    x, y = (float(z.real), float(z.imag))
    a, b = (abs(x) / 8.0, abs(y))
    s = 2.0 * math.sqrt(a + length(complex(a, b / 8.0)))
    d = b / (2.0 * s)
    return complex(s, math.copysign(d, y)) if x >= 0 else complex(d, math.copysign(s, y))
CH = [[1], [0, 1]]
for _n in range(2, 7):
    CH.append([(2 * CH[-1][i - 1] if i else 0) - (CH[-2][i] if i < len(CH[-2]) else 0) for i in range(_n + 1)])

def powers(TS):
    o = []
    for r in table('U', 'a').tolist():
        w = [[1.0] for _ in r]
        for q, x in zip(w, r):
            for _ in range(6):
                q.append(q[-1] * x)
        o.append([w[0][e[0]] * w[1][e[1]] * w[2][e[2]] for e in TS])
    return np.array(o)

def values(MM, c):
    v = product(MM, np.asarray(c, complex).reshape(-1, 1))[:, 0]
    return (v.real.tolist(), v.imag.tolist())

def small_root(T, P, w):
    zr, zi = ([], [])
    for a, b, c, d in zip(T[0], T[1], P[0], P[1]):
        x = a * a - b * b - 4.0 * c
        y = 2.0 * (a * b) - 4.0 * d
        r = math.sqrt(x * x + y * y)
        if x >= 0:
            u = math.sqrt((r + x) / 2.0)
            v = y / (2.0 * u) if u else 0.0
        else:
            v = math.copysign(math.sqrt((r - x) / 2.0), y)
            u = y / (2.0 * v)
        if u * w.real - v * w.imag > 0:
            u, v = (-u, -v)
        zr.append(u)
        zi.append(v)
    return (zr, zi)
_c = {}

def pw(x):
    o = [1.0]
    for _ in range(6):
        o.append(o[-1] * x)
    return o

def fit(z, dg, TS):
    if not _c:
        x = sorted({r[0] for r in table('U', 'a').tolist()}, reverse=True)
        at = {v: i for i, v in enumerate(x)}
        V = [[math.fsum((k * w for k, w in zip(q, pw(v)))) for v in x] for q in CH]
        _c['V'] = V
        _c['I'] = [tuple((at[v] for v in r)) for r in table('U', 'a').tolist()]
        for a in range(7):
            for b in range(7 - a):
                for c in range(7 - a - b):
                    _c[a, b, c] = [V[a][i] * V[b][j] * V[c][k] for i, j, k in _c['I']]
    out = []
    for v in z:
        o = {t: [] for t in TS}
        for a in range(dg + 1):
            for b in range(dg + 1 - a):
                for c in range(dg + 1 - a - b):
                    q = math.fsum(map(float.__mul__, v, _c[a, b, c])) / 729.0 * (2.0 if a else 1.0) * (2.0 if b else 1.0) * (2.0 if c else 1.0)
                    for i, x in enumerate(CH[a]):
                        for j, y in enumerate(CH[b]):
                            for k, w in enumerate(CH[c]):
                                if x and y and w:
                                    o[i, j, k].append(q * (x * y * w))
        out.append([int(round(math.fsum(o[t]) * 2 ** 40)) for t in TS])
    return out
