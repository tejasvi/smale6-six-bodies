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
"""The numbers of a tube that holds two zeros of the 24 equations over a box of the three parameters, computed from the box and a start.
Over 9 x 9 x 9 (8 x 8 x 8) Chebyshev nodes of the box the zero and the inverse of the Jacobian are computed in double precision; polynomials of degree DC and DY
are fitted through them, and their coefficients are rounded to whole numbers of the unit 2^-64.
The texts were made with a matrix library whose last digits depend on the processor. numbers.c does every such step in the order of each kind of processor, and data/fit.txt.xz
holds the constant matrices of the fit; so the numbers come out the same on every machine with ordinary double precision. Python's standard library and a C compiler are enough."""
import ctypes
import hashlib
import json
import lzma
import os
import shutil
import struct
import subprocess
import sys
import tempfile

N, SD = 24, 64
BITS = 96                               # width of a place in the long numbers of the text
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), 'data')
OPS = dict(var=0, cst=1, add=2, sub=3, mul=4, neg=5, kmul=6)


def doubles(v):
    return (ctypes.c_double * len(v))(*v)


def ints(v):
    return (ctypes.c_int * len(v))(*v)


def monomials(D):
    return [(a, b, d - a - b) for d in range(D + 1) for a in range(d, -1, -1) for b in range(d - a, -1, -1)]


def fit_order(D):
    """the same monomials in the order of the rows of the matrices of the fit"""
    return [(a, b, d - a - b) for d in range(D + 1) for a in range(d + 1) for b in range(d - a + 1)]


def library():
    """numbers.c, compiled at the first call; PAIR_TUBE_LIB = a folder that holds numbers.so already"""
    folder = os.environ.get('PAIR_TUBE_LIB') or os.path.join(tempfile.gettempdir(), 'pair_tube_%d' % os.getuid())
    with open(os.path.join(HERE, 'numbers.c'), 'rb') as f:
        so = os.path.join(folder, 'numbers_%s.so' % hashlib.sha256(f.read()).hexdigest()[:12])
    if not os.path.exists(so):
        cc = shutil.which(os.environ.get('CC', 'cc')) or shutil.which('gcc') or shutil.which('clang')
        if not cc:
            sys.exit('a C compiler (cc, gcc or clang) is needed for program/numbers.c')
        os.makedirs(folder, exist_ok=True)
        new = '%s.%d' % (so, os.getpid())
        for own in (['-march=native'], []):                     # the processor's own instructions: speed, not digits
            r = subprocess.run([cc, '-O3', '-ffp-contract=off'] + own + ['-shared', '-fPIC', '-o', new, os.path.join(HERE, 'numbers.c'), '-lm'], stderr=subprocess.PIPE)
            if r.returncode == 0:
                break
        else:
            sys.exit(r.stderr.decode())
        os.replace(new, so)
    lib = ctypes.CDLL(so)
    a, h = [((k * k * 7919 + 31 * k + 13) % 10007) / 10007 - .5 for k in range(2 * N * N)], hashlib.sha256()
    for form in (0, 1):                                         # a small trial: does the compiled program keep the order of the operations?
        o = (ctypes.c_double * (2 * N * N))()
        lib.inverse(1, N, doubles(a), o, form)
        h.update(struct.pack('<%dd' % len(o), *o))
    if h.hexdigest()[:16] != TRIAL:
        sys.exit('numbers.c gives other last digits on this machine than it should (compiler or its options)')
    return lib


TRIAL = '941d441b055f7e85'


class Equations:
    """the equations and their slopes, a straight-line program over 24 unknowns and 3 parameters; constants are worked out beforehand"""

    def __init__(self, path):
        with open(path) as f:
            q = json.load(f)
        self.lib, known, e = library(), {}, []
        for i, t in enumerate([('var', i) for i in range(N + 3)] + [tuple(t) for t in q['body']]):
            op, v = t[0], None
            if op == 'cst':
                v = complex(t[1], t[2])
            elif op in ('add', 'sub', 'mul') and t[1] in known and t[2] in known:
                x, y = known[t[1]], known[t[2]]
                v = x + y if op == 'add' else x - y if op == 'sub' else x * y
            elif op == 'neg' and t[1] in known:
                v = -known[t[1]]
            elif op == 'kmul' and t[1] in known:
                v = complex(t[2], t[3]) * known[t[1]]
            if v is not None:
                known[i] = v
                e.append((OPS['cst'], 0, 0, v.real, v.imag))
            else:
                e.append((OPS[op], t[1], t[2] if op in ('add', 'sub', 'mul') else 0, float(t[2]) if op == 'kmul' else 0., float(t[3]) if op == 'kmul' else 0.))
        e = list(zip(*e))
        self.e, self.out = (len(e[0]), ints(e[0]), ints(e[1]), ints(e[2]), doubles(e[3]), doubles(e[4]), N), ints(q['out'])

    def newton(self, X, points, its, tol, form):
        """X: starts, changed in place; the slopes at the end"""
        n = len(points)
        res, J = (ctypes.c_double * n)(), (ctypes.c_double * (2 * n * N * N))()
        if self.lib.newton(*self.e, n, X, doubles([v for p in points for v in p]), self.out, its, ctypes.c_double(tol), res, J, form):
            sys.exit("Newton's method did not end")
        return J


class Fit:
    """nodes and constant matrices for the degrees DC (zero) and DY (inverse); form 0: as on a processor with AVX-512, form 1: without"""

    def __init__(self, DC, DY, form):
        M = {}
        with lzma.open(os.path.join(DATA, 'fit.txt.xz'), 'rt') as f:
            for line in f:
                name, forms, m, k, x = line.split()
                if name.endswith('_%d' % DC) and str(form) in forms:
                    M[name.split('_')[0]] = int(m), int(k), doubles(struct.unpack('<%dd' % (int(m) * int(k)), bytes.fromhex(x)))
        self.PC, self.PY, self.P27, self.Q, U = (M[k] for k in ('PC', 'PY', 'P27', 'Q', 'U'))
        self.U = [U[2][3 * i:3 * i + 3] for i in range(U[0])]
        self.U27 = [(u, v, w) for u in (-.9, 0., .9) for v in (-.9, 0., .9) for w in (-.9, 0., .9)]
        C, Y = fit_order(DC), fit_order(DY)
        self.iC, self.iY, self.form = [C.index(m) for m in monomials(DC)], [Y.index(m) for m in monomials(DY)], form


def product(lib, A, B, n, piece=1 << 20):
    """A B for a constant matrix A and a complex matrix B with n columns, added up in pieces of a given length"""
    m, k, a = A
    cut = [0]
    while cut[-1] < k:
        r = k - cut[-1]
        cut.append(cut[-1] + (piece if r >= 2 * piece else (r // 2 + 3) // 4 * 4 if r > piece else r))
    C = (ctypes.c_double * (2 * m * n))()
    if lib.product(m, k, n, a, B, len(cut), ints(cut), C):
        raise MemoryError
    return C


def tube(eq, fit, p0, H, x0, piece):
    """coefficients of the zero and of the inverse, rounded to whole numbers of the unit 2^-64: two lists, for every polynomial the real parts and then the imaginary parts,
    monomials in the order of the text. x0: 24 real and 24 imaginary parts, or 24 real ones"""
    x0 = list(x0) + [0.] * (2 * N - len(x0))
    x = doubles([v for i in range(N) for v in (x0[i], x0[N + i])])
    eq.newton(x, [p0], 30, 1e-15, fit.form)
    Z = doubles(list(x) * 27)
    for t in (.5, 1.):
        eq.newton(Z, [[p0[b] + H[b] * t * u[b] for b in range(3)] for u in fit.U27], 12, 1e-12, fit.form)
    Z = product(eq.lib, fit.Q, product(eq.lib, fit.P27, Z, N), N)
    J = eq.newton(Z, [[p0[b] + H[b] * u[b] for b in range(3)] for u in fit.U], 8, 1e-14, fit.form)
    n = len(fit.U)
    Y = (ctypes.c_double * (2 * n * N * N))()
    if eq.lib.inverse(n, N, J, Y, fit.form):
        raise ValueError

    def whole(c, order, columns):
        return [int(round(c[2 * (r * columns + j) + q] * 2. ** SD)) for j in range(columns) for q in (0, 1) for r in order]
    return whole(product(eq.lib, fit.PC, Z, N, piece), fit.iC, N), whole(product(eq.lib, fit.PY, Y, N * N, piece), fit.iY, N * N)


def places(values):
    """one long number: value i stands in place i as 2 v or 2 |v| + 1"""
    s = 0
    for i, v in enumerate(values):
        s |= (2 * v if v >= 0 else -2 * v + 1) << (BITS * i)
    return s


def long_numbers(DC, DY, zero, inverse):
    """the two lists of tube as long numbers: 24 pairs and 24 x 24 pairs"""
    a, b = len(monomials(DC)), len(monomials(DY))
    z = [places(zero[i:i + a]) for i in range(0, len(zero), a)]
    y = [places(inverse[i:i + b]) for i in range(0, len(inverse), b)]
    return list(zip(z[::2], z[1::2])), [[(y[2 * (N * i + j)], y[2 * (N * i + j) + 1]) for j in range(N)] for i in range(N)]
