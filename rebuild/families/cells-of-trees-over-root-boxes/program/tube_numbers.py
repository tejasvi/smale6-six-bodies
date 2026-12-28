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
"""tube_numbers.py: the numbers of one cell, from its box and a start root, bit for bit as they stand in the Lean text.

A chart is a system of ten polynomial equations in ten complex unknowns and three real parameters, given as a list of simple operations.  Newton steps carry the zero from the centre of the box
to 9 x 9 x 9 nodes; the ten unknowns are fitted by polynomials of degree 6 in the three directions, the inverse of the derivative by polynomials of degree 3; all coefficients are rounded to
whole multiples of 2^-64.  Plain double precision.  Nothing here has to be believed: the theorem in the Lean text tests these numbers exactly.

The last digits depend on the order in which a matrix library takes its sums.  numbers.c repeats that order in fixed steps, so the digits are the same on every processor and with every
library.  Three orders were met when the texts were made, the kinds of a cell: 'a' and 'b' (pieces of 256 or 128 numbers, form 0 of the solver) and 'c' (pieces of 192, other matrices of the
fit, form 1)."""
import ctypes, os
import numpy as np

PIECE, FORM = {'a': 256, 'b': 128, 'c': 192}, {'a': 0, 'b': 0, 'c': 1}
_lib = None


def at(A): return ctypes.c_void_p(A.ctypes.data)


def product(A, B, piece):
    """A B for a real A and a complex B, summed in pieces"""
    k, cut = A.shape[1], [0]
    while cut[-1] < k:
        m = k - cut[-1]
        cut.append(cut[-1] + (piece if m >= 2 * piece else (m // 2 + 3) // 4 * 4 if m > piece else m))
    A, B = np.ascontiguousarray(A, float), np.ascontiguousarray(B, complex)
    C = np.empty((A.shape[0], B.shape[1]), complex)
    if _lib.product(A.shape[0], k, B.shape[1], at(A), at(B), len(cut), (ctypes.c_int * len(cut))(*cut), at(C)): raise MemoryError
    return C


def newton(ch, X, P, steps, tol, form):
    """Newton's method at the points P (B, 3) from X (B, 10): the zeros, the largest value of an equation at each point, the derivatives there (B, 10, 10)"""
    X, P = np.array(X, complex, order='C'), np.ascontiguousarray(P, float)
    r, J = np.empty(len(X)), np.empty((len(X), 10, 10), complex)
    bad = _lib.newton(*ch[0], 10, len(X), at(X), at(P), ch[1], steps, ctypes.c_double(tol), at(r), at(J), form)
    if bad > 1: raise MemoryError
    return X, np.full(len(X), np.inf) if bad else r, J


def matrices(path):
    """'name rows columns', then the rows, all numbers with enough digits to give back every bit"""
    R = {}
    with open(path) as f:
        for l in f:
            n, r, _ = l.split()
            R[n] = np.array([[float(x) for x in next(f).split()] for _ in range(int(r))])
    return R


class Fit:
    """the nodes and the matrices of the fit (data/fit_ab.txt, data/fit_c.txt); compiled: the file made from numbers.c"""
    def __init__(s, folder, compiled):
        global _lib
        _lib = ctypes.CDLL(compiled)
        ab, c = (matrices(os.path.join(folder, 'fit_%s.txt' % k)) for k in ('ab', 'c'))
        s.t = {'a': ab, 'b': ab, 'c': c}

    def at_nodes(s, ch, p, h, x, kind, first):
        """the zero and the derivative at the nodes; two steps out from the centre, eight where two are not enough (first = the first edition: the two steps are taken without a look at the first)"""
        t, q, f, p, h = s.t[kind], PIECE[kind], FORM[kind], np.array(p, float), np.array(h, float)
        for n in (2, 8):
            Z, bad = np.tile(x, (27, 1)), False
            for k in range(1, n + 1):
                Y, r, _ = newton(ch, Z, p + h * (k / n) * t['U27'], 12, 1e-12, f)
                if (not np.all(np.isfinite(Y)) or np.max(r) > 1e-6) and not (first and k == 1):
                    bad = True
                    break
                Z = Y
            if bad and not first: continue
            if bad: break
            Z0 = product(t['Q'], product(t['P27'], Z, q), q)
            A = newton(ch, Z0, p + h * t['U'], 8, 1e-14, f)
            if first: return A
            if not np.all(np.isfinite(A[0])) or np.max(A[1]) > 1e-6 * max(1., np.max(np.abs(A[0]))): continue
            if n == 8 or np.max(np.abs(A[0] - Z0)) <= .1 * np.max(np.abs(Z0 - x)) + 1e-9: return A
        return None

    def numbers(s, ch, p, h, x, kind='a', first=False):
        """5,680 whole numbers at 2^-64: for each unknown the real, then the imaginary parts of its 84 coefficients; then the same for the 10 x 10 entries of the inverse, 20 coefficients each; None if Newton's method does not settle"""
        x, r, _ = newton(ch, np.asarray(x, complex)[None], np.array([p], float), 30, 1e-15, FORM[kind])
        if not r[0] < 1e-9: return None
        A = s.at_nodes(ch, p, h, x[0], kind, first)
        if A is None or not np.all(np.isfinite(A[0])): return None
        Z, _, J = A
        Y = np.empty_like(J)
        if _lib.inverse(len(J), 10, at(J), at(Y), FORM[kind]): raise MemoryError
        c = product(s.t[kind]['PC'], Z, PIECE[kind])[ORDER6]
        y = product(s.t[kind]['PY'], Y.reshape(len(Z), 100), PIECE[kind])[ORDER3]
        o = np.concatenate([np.stack([c.real.T, c.imag.T], 1).ravel(), np.stack([y.real.T, y.imag.T], 1).ravel()])
        return [int(v) for v in np.rint(o * 2. ** 64)]


def _fitted(d): return [(i, j, g - i - j) for g in range(d + 1) for i in range(g + 1) for j in range(g - i + 1)]
def _printed(d): return [(g - i, i - j, j) for g in range(d + 1) for i in range(g + 1) for j in range(i + 1)]
ORDER6 = [_fitted(6).index(m) for m in _printed(6)]
ORDER3 = [_fitted(3).index(m) for m in _printed(3)]


def compiled(ops, results):
    """a chart as numbers.c reads it: ((count, codes, operands, operands, constants), results); what is made of constants alone is worked out beforehand"""
    R, K = [(0, i, 0, 0., 0.) for i in range(13)], {}
    for i, t in enumerate(ops, 13):
        o, v = t[0], None
        if o == 'c': v = complex(t[1], t[2])
        elif o == 'd': v = complex(t[1], t[2]) / 2. ** t[3]
        elif t[1] in K and (o in 'nk' or t[2] in K):
            x, y = K[t[1]], K.get(t[2])
            v = -x if o == 'n' else complex(t[2], t[3]) * x if o == 'k' else x + y if o == 'a' else x - y if o == 's' else x * y
        if v is not None:
            K[i] = v
            R.append((1, 0, 0, v.real, v.imag))
        elif o == 'k': R.append((6, t[1], 0, float(t[2]), float(t[3])))
        else: R.append((dict(a=2, s=3, m=4, n=5)[o], t[1], 0 if o == 'n' else t[2], 0., 0.))
    n, C = len(R), list(zip(*R))
    ints = lambda v: (ctypes.c_int * len(v))(*v)
    reals = lambda v: (ctypes.c_double * len(v))(*v)
    return (n, ints(C[0]), ints(C[1]), ints(C[2]), reals(C[3]), reals(C[4])), ints(results)


class Charts(dict):
    """data/charts.txt: 'P name count 10', the operations (the first thirteen are the ten unknowns and the three parameters), 'O ten results'"""
    def __init__(s, path):
        with open(path) as f: t = f.read()
        s.t = {b.split(' ', 1)[0]: b.split('\n') for b in ('\n' + t).split('\nP ')[1:]}

    def __missing__(s, name):
        L = s.t[name]
        n = int(L[0].split()[1])
        s[name] = compiled([tuple([q[0]] + [int(z) for z in q[1:]]) for q in (l.split() for l in L[14:1 + n])], [int(z) for z in L[1 + n].split()[1:]])
        return s[name]
