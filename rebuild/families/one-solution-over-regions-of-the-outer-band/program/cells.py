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
"""cells.py: the long numbers of one certified cell.  A cell is a small box of the three parameters of a chart; over it a solution of the ten equations is given as polynomials (degree 6 or 8), with an approximate inverse of the
derivative (polynomials of degree 3).  Both follow from the box, a start point and the kind of digits: Newton steps at the centre, at 27 points and at the 9^3 or 11^3 nodes, inverses at the nodes, a least-squares fit, rounding to whole
multiples of 2^-64; the inverse is then rounded to 24 bits an entry with a shift for each polynomial.
The cells were first made with a matrix library on three kinds of processors, and its last digits depend on the processor: in which pieces a long sum is added, which products are rounded alone.  numbers.c does every such step in the
order of each kind (a: AMD with AVX-512, b: Intel with AVX-512, c: without AVX-512), and matrices.xz holds the constant matrices of the fit for each kind.  So the same input gives the same digits on every machine."""
import ctypes, hashlib, lzma, struct, sys
import charts
getattr(sys, 'set_int_max_str_digits', lambda n: None)(0)
UNIT = 1 << 64; N = 10; KINDS = {'a': (0, 256), 'b': (0, 128), 'c': (1, 192)}      # form of the linear algebra, numbers added up in one piece
OPC = dict(var=0, cst=1, add=2, sub=3, mul=4, neg=5, kmul=6); C = None; MATRIX = {}
doubles = lambda v: (ctypes.c_double * len(v))(*v); ints = lambda v: (ctypes.c_int * len(v))(*v)


def load(library, matrices):
    """the compiled C part and the constant matrices"""
    global C
    C = ctypes.CDLL(library)
    with lzma.open(matrices, 'rt') as f:
        for l in f:
            name, kinds, m, k, x = l.split()
            for q in kinds: MATRIX[name, q] = int(m), int(k), doubles(struct.unpack('<%dd' % (int(m) * int(k)), bytes.fromhex(x)))


def trial():
    """does numbers.c, as this machine's compiler built it, keep the order of the operations?  Some small systems of both forms, all numbers of the results in one sum"""
    h, a = hashlib.sha256(), [((k * k * 7919 + 31 * k + 13) % 10007) / 10007 - .5 for k in range(1100)]
    for form in (0, 1):
        for n in (6, 10):
            o = (ctypes.c_double * (2 * n * n))(); C.inverse(1, n, doubles(a[:2 * n * n]), o, form); h.update(struct.pack('<%dd' % len(o), *o))
    return h.hexdigest()


class Reg:
    """a register: arithmetic on it writes instructions"""
    __slots__ = ('P', 'i')
    def __init__(s, P, i): s.P, s.i = P, i
    def _do(s, op, a, b): s.P.append((op, a, b)); return Reg(s.P, len(s.P) - 1)
    def _of(s, o):
        if isinstance(o, Reg): return o.i
        if ('cst', o, 0) not in s.P: s.P.append(('cst', o, 0))
        return s.P.index(('cst', o, 0))
    def __add__(s, o): b = s._of(o); return s._do('add', s.i, b)
    def __radd__(s, o): b = s._of(o); return s._do('add', b, s.i)
    def __sub__(s, o): b = s._of(o); return s._do('sub', s.i, b)
    def __rsub__(s, o): b = s._of(o); return s._do('sub', b, s.i)
    def __mul__(s, o): return s._do('mul', s.i, o.i) if isinstance(o, Reg) else s if o == 1 else s._do('kmul', s.i, o)
    __rmul__ = __mul__
    def __neg__(s): return s._do('neg', s.i, 0)


monos = lambda D: [(d - i, i - j, j) for d in range(D + 1) for i in range(d + 1) for j in range(i + 1)]                            # order of the coefficients in the text
monos_fit = lambda D: [(a, b, g - a - b) for g in range(D + 1) for a in range(g + 1) for b in range(g - a + 1)]                    # order in which they are fitted
def places(D): at = {m: i for i, m in enumerate(monos_fit(D))}; return [at[m] for m in monos(D)]
PLACES = {D: places(D) for D in (3, 6, 8)}
whole = lambda v: int(round(v * 2 ** 64))


def product(A, B, n, piece=1 << 20):
    """A B for a constant matrix A and a complex matrix B with n columns, added up in pieces of a fixed length"""
    m, k, a = A; cut = [0]
    while cut[-1] < k: r = k - cut[-1]; cut.append(cut[-1] + (piece if r >= 2 * piece else (r // 2 + 3) // 4 * 4 if r > piece else r))
    O = (ctypes.c_double * (2 * m * n))()
    if C.product(m, k, n, a, B, len(cut), ints(cut), O): raise MemoryError
    return O


class Chart:
    """one chart, one degree of the centre and one kind of digits"""
    def __init__(s, name, kind, D):
        P = [('var', i, 0) for i in range(N + 3)]; out = [r.i for r in charts.ROWS[name]([Reg(P, i) for i in range(N)], [Reg(P, N + b) for b in range(3)])]; s.out = ints(out); K, e = {}, []
        for i, (o, a, b) in enumerate(P):                       # what hangs on constants alone is worked out beforehand
            v = complex(a) if o == 'cst' else None
            if o in ('add', 'sub', 'mul') and a in K and b in K: v = K[a] + K[b] if o == 'add' else K[a] - K[b] if o == 'sub' else K[a] * K[b]
            if o == 'kmul' and a in K: v = complex(b) * K[a]
            if o == 'neg' and a in K: v = -K[a]
            if v is not None: K[i] = v; e.append((1, 0, 0, v.real, v.imag))
            else: e.append((OPC[o], a, b if o in ('add', 'sub', 'mul') else 0, float(b) if o == 'kmul' else 0., 0.))
        e = list(zip(*e)); s.code = len(P), ints(e[0]), ints(e[1]), ints(e[2]), doubles(e[3]), doubles(e[4]), N; s.form, s.piece = KINDS[kind]; s.D = D
        U, s.Q, s.PC, s.PY, s.P27 = (MATRIX[n, kind] for n in ('U_%d' % D, 'Q_%d' % D, 'PC_%d' % D, 'PY_%d_3' % D, 'P27')); s.U = [U[2][3 * i:3 * i + 3] for i in range(U[0])]; t = (-.9, 0., .9); s.U27 = [(u, v, w) for u in t for v in t for w in t]
    def newton(s, X, P, its, tol):
        """Newton steps at many points, X changed in place; the largest value of an equation at the end, and the derivatives"""
        n = len(P); r, J = (ctypes.c_double * n)(), (ctypes.c_double * (2 * n * N * N))()
        if C.newton(*s.code, n, X, doubles([v for p in P for v in p]), s.out, its, ctypes.c_double(tol), r, J, s.form): raise ArithmeticError('a number is not finite')
        return max(r), J
    def numbers(s, centre, half, start):
        """whole numbers of the centre (twenty lists: real and imaginary part of each unknown) and of the inverse (two hundred lists)"""
        p0, H = [v / UNIT for v in centre], [v / UNIT for v in half]; n = len(s.U); x = doubles(start); s.newton(x, [p0], 30, 1e-15); Z = doubles(list(x) * 27)
        for t in (.5, 1.): s.newton(Z, [[p0[b] + H[b] * t * u[b] for b in range(3)] for u in s.U27], 12, 1e-12)
        Z = product(s.Q, product(s.P27, Z, N), N); r, J = s.newton(Z, [[p0[b] + H[b] * u[b] for b in range(3)] for u in s.U], 8, 1e-14)
        if not r <= 1e-6: raise ArithmeticError('no solution at the nodes')
        Y = (ctypes.c_double * (2 * n * N * N))(); C.inverse(n, N, J, Y, s.form); X, Y = product(s.PC, Z, N, s.piece), product(s.PY, Y, N * N, s.piece)
        return [[whole(X[2 * (i * N + l) + z]) for i in PLACES[s.D]] for l in range(N) for z in (0, 1)], [[whole(Y[2 * (i * N * N + a) + z]) for i in PLACES[3]] for a in range(N * N) for z in (0, 1)]


signed = lambda v: 2 * abs(v) + (v < 0)                          # a number in the text: twice its size, the lowest bit is the sign
def stream(v, width): return sum(signed(x) << (width * i) for i, x in enumerate(v))
def centre_text(X, width): return ',\n  '.join('[(0x%x, 0x%x)]' % (stream(X[2 * l], width), stream(X[2 * l + 1], width)) for l in range(N))
def inverse_text(Y, width, short):
    """every polynomial of the inverse rounded to fields of `short` bits, with one shift"""
    top = (1 << (short - 1)) - 1; S = F = 0
    for k, v in enumerate(Y):
        m = max(map(abs, v)); h = max(0, m.bit_length() - (short - 1)); r = lambda x: (abs(x) + (1 << h >> 1)) >> h
        while m and r(m) > top: h += 1
        S |= h << (8 * k); F |= sum(signed(r(x) if x >= 0 else -r(x)) << (short * i) for i, x in enumerate(v)) << (short * len(v) * k)
    return 'unpY %d %d 0x%x 0x%x' % (width, short, S, F)
