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
"""digits.py: the steps in double precision whose last digits would depend on the processor or on the version of a library, in the fixed order of digits.c, and the constant matrices of the fits (data/fit.xz).
The files were made with numpy 2.5.3 and glibc 2.43 on processors of three kinds: a = AMD with AVX-512, b = Intel with AVX-512, c = with AVX2 only.  KIND (environment) names the kind of a job; every machine writes its digits then.
DIGITS (environment) = digits.c compiled as in program/cells.py.   python3 digits.py : do they keep the order of the operations on this machine?"""
import ctypes, lzma, math, os, struct, sys
from fractions import Fraction
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); KIND = os.environ.get('KIND', 'a'); FORM, PIECE = {'a': (0, 256), 'b': (0, 128), 'c': (1, 192)}[KIND]      # form of the linear algebra, numbers added up in one piece
lib = ctypes.CDLL(os.environ.get('DIGITS') or HERE + '/digits.so'); vp = ctypes.c_void_p; at = lambda a: vp(a.ctypes.data); FIT = {}
D = lambda a: np.ascontiguousarray(a, float); Z = lambda a: np.ascontiguousarray(a, complex); I = lambda v: (ctypes.c_int * len(v))(*v); R = lambda v: (ctypes.c_double * len(v))(*v)


def place(f):
    """the table f beside this file or in the folder data of the package"""
    return next((p for p in [HERE + '/' + f] + [HERE + '/' + '../' * k + 'data/' + f for k in (1, 2, 3)] if os.path.exists(p)), None)


def fit(name):
    """a constant matrix of the fits as this kind of processor computed it"""
    if not FIT:
        for l in lzma.open(place('fit.xz'), 'rt'):
            n, kinds, m, k, x = l.split()
            if KIND in kinds: FIT[n] = np.array(struct.unpack('<%dd' % (int(m) * int(k)), bytes.fromhex(x))).reshape(int(m), int(k))
    return FIT[name]


def product(A, B, piece=1 << 20):
    """A B, A real, B complex; the inner sum in pieces of a fixed length, as the library cuts it"""
    A, B = D(A), Z(B); (m, k), n = A.shape, B.shape[1]; cut = [0]; C = np.empty((m, n), complex)
    while cut[-1] < k: r = k - cut[-1]; cut.append(cut[-1] + (piece if r >= 2 * piece else (r // 2 + 3) // 4 * 4 if r > piece else r))
    if lib.product(m, k, n, at(A), at(B), len(cut), I(cut), at(C)): raise MemoryError
    return C


class Equations:
    """a straight-line program with its values, derivatives and Newton's method at many points; constants are worked out beforehand"""
    OPS = dict(var=0, cst=1, add=2, sub=3, mul=4, neg=5, kmul=6)
    def __init__(s, prog, outs, N):
        K, e = {}, []
        for i, t in enumerate(prog):
            o, v = t[0], None
            if o == 'cst': v = complex(t[1], t[2])
            elif o == 'cstD': v = complex(t[1], t[2]) / 2.0 ** t[3]
            elif o in ('add', 'sub', 'mul') and t[1] in K and t[2] in K: v = K[t[1]] + K[t[2]] if o == 'add' else K[t[1]] - K[t[2]] if o == 'sub' else K[t[1]] * K[t[2]]
            elif o == 'neg' and t[1] in K: v = -K[t[1]]
            elif o == 'kmul' and t[1] in K: v = complex(t[2], t[3]) * K[t[1]]
            if v is not None: K[i] = v; e.append((1, 0, 0, v.real, v.imag))
            else: e.append((s.OPS[o], t[1], t[2] if o in ('add', 'sub', 'mul') else 0, float(t[2]) if o == 'kmul' else 0., float(t[3]) if o == 'kmul' else 0.))
        e = list(zip(*e)); s.N, s.o, s.e = N, I(outs), (len(e[0]), I(e[0]), I(e[1]), I(e[2]), R(e[3]), R(e[4]), N)

    def values(s, X, P):
        """X: B x N points, P: B x 3 parameters: values of the equations and their derivatives"""
        X, P = Z(X), D(P); B = len(X); F = np.empty((B, s.N), complex); J = np.empty((B, s.N, s.N), complex)
        if lib.values(*s.e[:6], s.N, B, at(X), at(P), s.o, at(F), at(J)): raise ValueError('values')
        return F, J

    def newton(s, X, P, its, tol):
        """X: B x N start values, P: B x 3 parameters; the new points, the largest value of an equation at each, the derivatives"""
        X = np.array(X, complex); P = D(P); B = len(X); r = np.empty(B); J = np.empty((B, s.N, s.N), complex)
        if lib.newton(*s.e, B, at(X), at(P), s.o, its, ctypes.c_double(tol), at(r), at(J), FORM) > 1: raise ValueError('newton')
        return X, r, J


def inverse(A):
    A = Z(A); C = np.empty(A.shape, complex)
    if lib.inverse(len(A), A.shape[1], at(A), at(C), FORM): raise ValueError('inverse')
    return C


def solve(A, b):
    """one right side; real or complex"""
    if np.iscomplexobj(A) or np.iscomplexobj(b): A, x = Z(A), np.array(b, complex); bad = lib.one_system(len(A), at(A), at(x), FORM)
    else: A, x = D(A), np.array(b, float); bad = lib.solution(len(A), at(A), at(x), FORM)
    if bad: raise ValueError('system')
    return x


def solves(A, b):
    """many complex systems with one right side each: A: B x N x N, b: B x N"""
    A, x = Z(A), np.array(b, complex)
    if lib.systems(len(A), A.shape[1], at(A), at(x), FORM): raise ValueError('systems')
    return x


def cube(v, sign):
    """v ** 3 of a real number, rounded once; sign + or -: the number one unit of the last place above or below, where the library that made the files gave that"""
    r = float(Fraction(float(v)) ** 3); return r if sign == '0' else math.nextafter(r, math.inf if sign == '+' else -math.inf)


def power(x, n):
    """x ** n, rounded once.  The C library that made the files gives the neighbour now and then: these numbers stand in data/powers.tsv"""
    if not POW: POW.update({(float.fromhex(b), int(e)): float.fromhex(v) for b, e, v in (l.split() for l in (open(place('powers.tsv')) if place('powers.tsv') else ()))} or {None: 0.})
    v = POW.get((x, n)); return float(Fraction(x) ** n) if v is None else v


def below(b, bound):
    """is the largest eigenvalue of the matrix b, all numbers >= 0, below the bound?  (least and greatest quotient of b x and x for a positive x enclose it)"""
    x = [1.] * len(b); b = [[float(v) for v in r] for r in b]
    for _ in range(100000):
        y = [sum(u * v for u, v in zip(r, x)) for r in b]; q = [u / v for u, v in zip(y, x)]
        if max(q) < bound: return True
        if min(q) >= bound: return False
        m = max(y); x = [u / m + 1e-9 * v for u, v in zip(y, x)]
    return max(q) < bound


NEAR = {}


def centre(A, M, q):
    """A: .. x n coefficients, M: n x 3 exponents (np.intc), q: 3 numbers: the polynomials at q.  The powers of q are rounded once; the few where numpy's loop with AVX-512 (kinds a, b) gave the neighbour and
    a file hangs on it stand in data/array_powers.tsv, if the package has any"""
    if not NEAR:
        f = place('array_powers.tsv')
        for l in (open(f) if f else ()): b, e, v = l.split(); NEAR.setdefault(float.fromhex(b), []).append((int(e), float.fromhex(v)))
        NEAR[None] = ()
    A = D(A); q = D(q); y = np.empty(A.shape[:-1]); w = np.empty((3, 9)); lib.powers(at(q), at(w))
    if KIND != 'c':
        for k in range(3):
            for e, v in NEAR.get(float(q[k]), ()): w[k, e] = v
    lib.centre(y.size, A.shape[-1], at(A), at(M), at(w), at(y)); return y


def sizes(a):
    """the lengths of an array of complex numbers"""
    a = Z(a); y = np.empty(a.shape); lib.sizes(a.size, at(a), at(y)); return y


def trial():
    """small systems and sums of both forms, all numbers of the results in one sum"""
    import hashlib
    h = hashlib.sha256(); a = np.array([((k * k * 7919 + 31 * k + 13) % 10007) / 10007 - .5 for k in range(6000)]); M = np.array([(i, j - i, 8 - j) for j in range(9) for i in range(j + 1)] * 2, np.intc)
    for form in (0, 1):
        for n in (7, 10):
            A = a[:6 * n * n].view(complex).reshape(3, n, n).copy(); C = np.empty_like(A); lib.inverse(3, n, at(A), at(C), form); h.update(C.tobytes()); x = a[-2 * n:].copy(); lib.one_system(n, at(A), at(x), form); h.update(x.tobytes())
        for n in (14, 20): A = a[:n * n].copy(); x = a[-n:].copy(); lib.solution(n, at(A), at(x), form); h.update(x.tobytes())
    for piece in (128, 192, 256): C = np.empty((3, 2), complex); cut = [0, piece, 2 * piece, 700]; lib.product(3, 700, 2, at(a[:2100].copy()), at(a[2100:4900].copy()), 4, I(cut), at(C)); h.update(C.tobytes())
    y = np.empty(4); w = np.empty((3, 9)); lib.powers(at(a[50:53].copy()), at(w)); lib.centre(4, len(M), at(a[:4 * len(M)].copy()), at(M), at(w), at(y)); h.update(y.tobytes()); h.update(sizes(a[:400].view(complex)).tobytes());
    return h.hexdigest()


if __name__ == '__main__' and trial() != 'da1f771b3214db2036c73bb133f6a7918a12518b54a5b3c8ea277c1c6f8e1bc5':
    print('digits.c came out with another order of the operations on this machine (compiler, option -ffp-contract=off?): the last digits would be other ones, nothing is written', file=sys.stderr); sys.exit(3)
