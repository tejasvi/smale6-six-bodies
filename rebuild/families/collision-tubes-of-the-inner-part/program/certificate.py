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
"""One certificate of the single-zero test: a polynomial tube around one solution over an exact box of three parameters.

The rows of the chart (a module in `rows/`) are a system of N equations in N complex unknowns and three real parameters.
Input: the exact box (centre and half width of each parameter, integers at scale 2^64) and a start value of the solution
at the centre.  Steps:

1. Newton steps at the centre and at Chebyshev nodes of the box give the solution and the inverse of its Jacobian there.
2. A least-squares fit gives the centre polynomials (degree DC) and the inverse as polynomials (degree DY).
   All coefficients are rounded to integers at scale 2^64.
3. The exact test (`test.c`, integers only) bounds the residual (order LR) and the slope of the Newton map (order LM),
   and a short iteration finds radii for which the map sends the tube into itself.

Step 3 decides; steps 1 and 2 are ordinary double precision and only propose numbers.  The Lean kernel repeats step 3.

THE LAST DIGITS.  The tubes were made with numpy and its BLAS on three kinds of processors, and the last digits of steps 1
and 2 follow the kind:
    kind a   an AMD processor with AVX-512          (all tubes of this folder)
    kind b   an Intel processor with AVX-512
    kind d   a processor without AVX-512
Here every step that decides a last digit is written out in `digits.c`, so that all processors and all versions of numpy give
the same digits for each kind.  Kinds a and b take the small linear systems and the inverse as the kernels for AVX-512 do it
(`sky` = 1), kind d as the others do; the long products of the fits are added up in blocks of 256, 128 and 192, the lengths
that fit into the caches of the three kinds.  The pseudo-inverses of the monomials at the nodes are fixed matrices, nothing of
the box is in them; they are read from `data/matrices.txt.zst`, here only the set of kind a.
"""
import ctypes
import importlib.util
import os
import platform
import subprocess
import tempfile

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
SD = 64
WD = 96
OPC = dict(var=0, cst=1, add=2, sub=3, mul=4, neg=5, kmul=6, pow=7, cstD=8)


# ---------------------------------------------------------------- the exact test in C

def march():
    """the fused steps of x86-64 processors; everywhere else the C library's fma gives the same digits"""
    try:
        flags = open('/proc/cpuinfo').read() if platform.machine() == 'x86_64' else ''
    except OSError:
        flags = ''
    return ['-march=x86-64-v3'] if ' avx2 ' in flags and ' fma ' in flags else []


def library():
    """compile test.c and digits.c once into a private folder and load them"""
    place = os.environ.get('TEST_LIBRARY') or tempfile.mkdtemp(prefix='tube_test_')
    lib = os.path.join(place, 'test.so')
    if not os.path.exists(lib):
        part = '%s.%d' % (lib, os.getpid())
        subprocess.run([os.environ.get('CC', 'gcc'), '-O3', *march(), '-ffp-contract=off', '-shared', '-fPIC', '-o', part, os.path.join(HERE, 'test.c'), os.path.join(HERE, 'digits.c'), '-lm'], check=True)
        os.replace(part, lib)
    return ctypes.CDLL(lib)


LIB = library()
LIB.pk2_mem.restype = ctypes.c_void_p
LIB.pk2_mem.argtypes = [ctypes.c_size_t]
CAP = 1 << 30
MEM = LIB.pk2_mem(CAP)


def i32(a):
    return (ctypes.c_int * len(a))(*a)


def i64(a):
    return (ctypes.c_int64 * len(a))(*a)


def f64(a):
    return (ctypes.c_double * len(a))(*a)


def at(a):
    return ctypes.c_void_p(a.ctypes.data)


def words16(v):
    return b''.join([int(a).to_bytes(16, 'little', signed=True) for a in v])


def from_words16(b, n):
    return [int.from_bytes(b.raw[16 * i:16 * i + 16], 'little') for i in range(n)]


# ---------------------------------------------------------------- linear algebra with the same digits on every processor (digits.c)

def solve(A, b, sky):
    """A x = b for many small complex systems"""
    A, b = np.ascontiguousarray(A, complex), np.ascontiguousarray(b, complex)
    x = np.empty_like(b)
    LIB.zsolve(A.shape[0], A.shape[1], at(A), at(b), at(x), sky)
    return x


def inverse(A, sky):
    A = np.ascontiguousarray(A, complex)
    X = np.empty_like(A)
    LIB.zinv(A.shape[0], A.shape[1], at(A), at(X), sky)
    return X


def solve_real(A, b, sky):
    """one real system"""
    A, b = np.ascontiguousarray(A, float), np.ascontiguousarray(b, float)
    x = np.empty_like(b)
    LIB.dsolve(1, len(b), at(A), at(b), at(x), sky)
    return x


def size(z):
    z = np.ascontiguousarray(z, complex)
    r = np.empty(z.shape)
    LIB.size(z.size, at(z), at(r))
    return r


PIECE = dict(a=256, b=128, d=192)
TABLES = {}


class Matrix:
    """a fixed real matrix; A @ B for a complex B is added up in pieces of a fixed length (the rest in two halves)"""

    def __init__(s, A, piece):
        s.A = np.ascontiguousarray(A, float)
        s.m, s.k = s.A.shape
        c = [0]
        while c[-1] < s.k:
            m = s.k - c[-1]
            c.append(c[-1] + (piece if m >= 2 * piece else (m // 2 + 3) // 4 * 4 if m > piece else m))
        s.nc, s.cut = len(c), (ctypes.c_int * len(c))(*c)

    def __matmul__(s, B):
        B = np.ascontiguousarray(B, complex)
        C = np.empty((s.m, B.shape[1]), complex)
        LIB.product(s.m, s.k, B.shape[1], at(s.A), at(B), s.nc, s.cut, at(C))
        return C


def tables():
    if not TABLES:
        t = subprocess.run(['zstd', '-dcq', '--long=27', os.path.join(HERE, '..', 'data', 'matrices.txt.zst')], stdout=subprocess.PIPE, check=True).stdout.decode().split('\n')
        i = 0
        while t[i]:                                   # name, rows, columns; then one line a row: the doubles, 16 hexadecimal digits each
            name, m, k = t[i].split()
            TABLES[name] = np.frombuffer(bytes.fromhex(''.join(t[i + 1:i + 1 + int(m)])), '<f8').reshape(int(m), int(k))
            i += 1 + int(m)
    return TABLES


def make_tables(out, kind):
    """how data/matrices.txt.zst was made: python3 certificate.py OUT KIND for each kind, then the three files together through zstd.
    Settings, before python starts, on an AMD processor with AVX-512, numpy 2.5.3, one thread:
        kind a   OPENBLAS_CORETYPE=SkylakeX
        kind b   OPENBLAS_CORETYPE=SkylakeX OPENBLAS_L2_SIZE=2048
        kind d   OPENBLAS_CORETYPE=Haswell OPENBLAS_L2_SIZE=512 NPY_DISABLE_CPU_FEATURES="X86_V4 AVX512_ICL AVX512_SPR" """
    D = {}
    for DC, DY in ((6, 3), (8, 3), (8, 5)):
        nn = DC + 3
        gs = np.cos(np.pi * (np.arange(nn) + .5) / nn)
        U = np.array([[u, v, w] for u in gs for v in gs for w in gs])

        def table(ms, U):
            return np.array([[np.prod(nd ** np.array(m)) for m in ms] for nd in U])
        D['U_%d' % DC], D['Q_%d' % DC], D['C_%d' % DC] = U, table(fit_order(2), U), np.linalg.pinv(table(fit_order(DC), U))
        D['Y_%d_%d' % (DC, DY)] = np.linalg.pinv(table(fit_order(DY), U))
        D['P27'] = np.linalg.pinv(table(fit_order(2), points27()))
    with open(out, 'w') as f:
        for name, A in D.items():
            f.write('%s_%s %d %d\n' % ((kind, name) + A.shape) + ''.join(row.astype('<f8').tobytes().hex() + '\n' for row in A))


def points27():
    return np.array([[u, v, w] for u in (-.9, 0, .9) for v in (-.9, 0, .9) for w in (-.9, 0, .9)])


# ---------------------------------------------------------------- the rows of a chart as a straight-line program

def dyadic_of(c):
    """exact (re, im, e) with c = (re + i im) / 2^e"""
    c = complex(c)
    nr, dr = float(c.real).as_integer_ratio()
    ni, di = float(c.imag).as_integer_ratio()
    e = max(dr.bit_length() - 1, di.bit_length() - 1)
    return nr * (2 ** e // dr), ni * (2 ** e // di), e


class Program:
    def __init__(self):
        self.ins, self.cache = [], {}

    def emit(self, t):
        self.ins.append(t)
        return len(self.ins) - 1

    def constant(self, kr, ki, e):
        key = ('cst', kr, ki) if e == 0 else ('cstD', kr, ki, e)
        if key not in self.cache:
            self.cache[key] = self.emit(key)
        return self.cache[key]


class Reg:
    """a register of the program; arithmetic writes instructions"""
    __slots__ = ('P', 'i')

    def __init__(self, P, i):
        self.P, self.i = P, i

    def _c(self, o):
        return o.i if isinstance(o, Reg) else self.P.constant(*dyadic_of(o))

    def _w(self, *t):
        return Reg(self.P, self.P.emit(t))

    def __add__(self, o):
        return self if not isinstance(o, Reg) and o == 0 else self._w('add', self.i, self._c(o))

    def __radd__(self, o):
        return self if not isinstance(o, Reg) and o == 0 else self._w('add', self._c(o), self.i)

    def __sub__(self, o):
        return self if not isinstance(o, Reg) and o == 0 else self._w('sub', self.i, self._c(o))

    def __rsub__(self, o):
        return self._w('sub', self._c(o), self.i)

    def __mul__(self, o):
        if not isinstance(o, Reg):
            if o == 1:
                return self
            kr, ki, e = dyadic_of(o)
            return self._w('kmul', self.i, kr, ki) if e == 0 else self._w('mul', self.P.constant(kr, ki, e), self.i)
        return self._w('mul', self.i, o.i)
    __rmul__ = __mul__

    def __neg__(self):
        return self._w('neg', self.i)

    def __pos__(self):
        return self

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 1
        r = self
        for _ in range(n - 1):
            r = r * self
        return r


def chart_body(rows, N):
    """the instructions behind the inputs 0 .. N + 2, and the registers of the N rows"""
    P = Program()
    x = [Reg(P, P.emit(('var', a))) for a in range(N)]
    p = [Reg(P, P.emit(('var', N + b))) for b in range(3)]
    out = [r.i for r in rows(x, p)]
    assert len(out) == N
    return P.ins[N + 3:], out


def shift(N, r):
    """register r of the body in the program with separate centre and radius inputs"""
    return 2 * N + 3 + r if r < N else r - N if r < N + 3 else 3 * N + 3 + (r - N - 3)


def with_radii(N, body, out):
    """the program on x = centre + deviation: 2 N + 3 inputs, N additions, then the body"""
    prog = [('var', i) for i in range(2 * N + 3)] + [('add', 3 + j, N + 3 + j) for j in range(N)]
    for t in body:
        op = t[0]
        if op in ('cst', 'cstD'):
            prog.append(t)
        elif op in ('add', 'sub', 'mul'):
            prog.append((op, shift(N, t[1]), shift(N, t[2])))
        elif op == 'neg':
            prog.append((op, shift(N, t[1])))
        else:
            prog.append((op, shift(N, t[1])) + tuple(t[2:]))
    return prog, [shift(N, o) for o in out]


def in_doubles(ins):
    """the program for fj in digits.c, values and gradients in double precision"""
    code = dict(var=0, cst=1, cstD=1, add=2, sub=3, mul=4, neg=5, kmul=6)
    a, b, kr, ki = [], [], [], []
    for t in ins:
        op = t[0]
        e = 2. ** t[3] if op == 'cstD' else 1.
        k = t[2:4] if op == 'kmul' else t[1:3] if op in ('cst', 'cstD') else (0, 0)
        a.append(0 if op in ('cst', 'cstD') else t[1])
        b.append(t[2] if op in ('add', 'sub', 'mul') else 0)
        kr.append(k[0] / e)
        ki.append(k[1] / e)
    return len(ins), i32([code[t[0]] for t in ins]), i32(a), i32(b), f64(kr), f64(ki)


# ---------------------------------------------------------------- polynomials

def monomials(D):
    """exponents of the monomials of degree <= D in three variables, in the order of the Lean files"""
    return [(d - i, i - j, j) for d in range(D + 1) for i in range(d + 1) for j in range(i + 1)]


def fit_order(D):
    """the same monomials in the order of the columns of the least-squares fit (another order rounds differently)"""
    return [(a, b, g - a - b) for g in range(D + 1) for a in range(g + 1) for b in range(g - a + 1)]


def scaled(v):
    return int(round(v * 2 ** SD))


def integers(coef):
    """coefficients (complex, by monomial) -> (real parts, imaginary parts) as integers at scale 2^64, zeros left out"""
    re, im = {}, {}
    for t, c in coef.items():
        cr, ci = scaled(c.real), scaled(c.imag)
        if cr:
            re[t] = cr
        if ci:
            im[t] = ci
    return re, im


def stream(ms, coef):
    """a coefficient list as ONE number: fields of 96 bits, the lowest bit of a field is the sign"""
    cur = off = 0
    for t in ms:
        v = coef.get(t, 0)
        assert abs(v) < 2 ** (WD - 1), 'field too small'
        cur += ((abs(v) << 1) | (v < 0)) << off
        off += WD
    return cur


# ---------------------------------------------------------------- the certificate

class Kernel:
    """one chart with one setting: DC degree of the centre, DY of the inverse, LR and LM orders of the exact test"""

    def __init__(s, chart, DC, DY, LR, LM, kind):
        spec = importlib.util.spec_from_file_location('rows_' + chart, '%s/rows/%s.py' % (HERE, chart))
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        s.DC, s.DY, s.LR, s.LM, s.N, s.sky = DC, DY, LR, LM, mod.NX, int(kind != 'd')
        N = s.N
        s.body, s.outB = chart_body(mod.rows, N)
        s.prog, s.out = with_radii(N, s.body, s.outB)
        s.doubles = in_doubles([('var', i) for i in range(N + 3)] + s.body)
        q = []
        for t in s.prog:
            o = t[0]
            q.append((t[1], 0, 0, 0) if o in ('var', 'neg') else (0, 0, t[1], t[2]) if o == 'cst' else (t[3], 0, t[1], t[2]) if o == 'cstD' else (t[1], 0, t[2], t[3]) if o == 'kmul' else (t[1], t[2], 0, 0))
        s.c = (i32([OPC[t[0]] for t in s.prog]), i32([x[0] for x in q]), i32([x[1] for x in q]), i64([x[2] for x in q]), i64([x[3] for x in q]), i32(s.out))
        s.msC, s.msY, s.ts, s.tsY = fit_order(DC), fit_order(DY), monomials(DC), monomials(DY)
        assert DC <= LR and DY <= LM
        T = tables()
        s.U, s.U27 = T['%s_U_%d' % (kind, DC)], points27()                                                              # nodes
        s.Q, s.P27 = Matrix(T['%s_Q_%d' % (kind, DC)], PIECE[kind]), Matrix(T[kind + '_P27'], PIECE[kind])                    # the quadratic predictor
        s.PC, s.PY = Matrix(T['%s_C_%d' % (kind, DC)], PIECE[kind]), Matrix(T['%s_Y_%d_%d' % (kind, DC, DY)], PIECE[kind])      # the two fits

    def FJ(s, Xb, Pm):
        """the rows and their Jacobian at a batch of points"""
        B, N = Xb.shape[0], s.N
        X, Pc = np.ascontiguousarray(Xb.T, complex), np.ascontiguousarray(Pm.T, complex)
        F, J = np.empty((B, N), complex), np.empty((B, N, N), complex)
        if LIB.fj(*s.doubles, N, B, at(X), at(Pc), i32(s.outB), at(F), at(J)):
            raise MemoryError
        return F, J

    def newton(s, Xb, Pm, its, tol):
        Xb = Xb.copy()
        for _ in range(its):
            f, J = s.FJ(Xb, Pm)
            d = solve(J, f, s.sky)
            Xb = Xb - d
            if np.all(np.max(size(d), 1) <= tol * np.maximum(1., np.max(size(Xb), 1))):
                break
            if not np.all(np.isfinite(Xb)):
                break
        f, J = s.FJ(Xb, Pm)
        return Xb, np.max(size(f), 1), J

    def nodes(s, p0, H, x0):
        p0, H = np.array(p0, float), np.array(H, float)
        Z = np.tile(x0, (27, 1))
        for t in (.5, 1.):
            Z, r, _ = s.newton(Z, p0 + H * t * s.U27, 12, 1e-12)
        if not np.all(np.isfinite(Z)) or np.max(r) > 1e-6:
            return None
        return s.newton(s.Q @ (s.P27 @ Z), p0 + H * s.U, 8, 1e-14)

    def pack(s, cen, Yd, box):
        N, n = s.N, len(s.ts)
        has = [1] * 3 + [0] * N + [1] * N
        ec = []
        for b in range(3):
            m = {(0, 0, 0): box[2 * b], tuple(1 if i == b else 0 for i in range(3)): box[2 * b + 1]}
            ec += [m.get(t, 0) for t in s.ts] + [0] * n
        ec += [0] * (2 * n * N)
        for l in range(N):
            ec += [cen[l][0].get(t, 0) for t in s.ts] + [cen[l][1].get(t, 0) for t in s.ts]
        y = []
        for a in range(N):
            for j in range(N):
                y += [Yd[a][j][0].get(t, 0) for t in s.tsY] + [Yd[a][j][1].get(t, 0) for t in s.tsY]
        return i32(has), words16(ec), words16(y)

    def residual(s, d):
        """the norms A of the residual rows, exact integers, or None when a number leaves its range"""
        o = ctypes.create_string_buffer(16 * s.N)
        rc = LIB.pk2_A(s.LR, s.N, len(s.prog), *s.c, d[0], d[1], s.DC, d[2], s.DY, ctypes.c_void_p(MEM), ctypes.c_size_t(CAP), o)
        return from_words16(o, s.N) if rc == 0 else None

    def slope(s, d, rad):
        """the norms B of the slope rows at given radii"""
        N = s.N
        o = ctypes.create_string_buffer(16 * N * N)
        rc = LIB.pk2_B(s.LM, N, len(s.prog), *s.c, d[0], d[1], s.DC, d[2], s.DY, words16([rad[l] + rad[N + l] for l in range(N)]), ctypes.c_void_p(MEM), ctypes.c_size_t(CAP), o)
        return from_words16(o, N * N) if rc == 0 else None

    def test(s, A, B, rad):
        """A + B rad < rad in every row?  With the inner radii"""
        N, w, ok, rin = s.N, 0., all(r > 0 for r in rad), []
        for a in range(2 * N):
            lhs, rhs = (A[a % N] << SD) + sum(B[(a % N) * N + b % N] * rad[b] for b in range(2 * N)), rad[a] << SD
            ok &= lhs < rhs
            w = max(w, lhs / rhs if rhs else 9e9)
            rin.append(-(-lhs >> SD))
        return ok, w, rin

    def cell(s, box, start, facs=(1.3, 1.7), its=5):
        """the certificate over the exact box, or None"""
        N = s.N
        p0, H = [box[2 * b] / 2. ** SD for b in range(3)], [box[2 * b + 1] / 2. ** SD for b in range(3)]
        x, r, _ = s.newton(np.asarray(start, complex)[None], np.array([p0], float), 30, 1e-15)
        x0 = x[0]
        if not float(r[0]) < 1e-9:
            return None
        nd = s.nodes(p0, H, x0)
        if nd is None or not np.all(np.isfinite(nd[0])) or np.max(nd[1]) > 1e-6 * max(1., np.max(size(nd[0]))):
            return None
        Z, _, J = nd
        Ys = inverse(J, s.sky)
        sc = s.PC @ Z
        sy = s.PY @ Ys.reshape(len(Z), N * N)
        cen = [integers({m: sc[i, l] for i, m in enumerate(s.msC)}) for l in range(N)]
        Yd = [[integers({m: sy[i, a * N + j] for i, m in enumerate(s.msY)}) for j in range(N)] for a in range(N)]
        d = s.pack(cen, Yd, box)
        A = s.residual(d)
        if A is None:
            return None
        Af, best = np.array([a / 2.0 ** SD for a in A] * 2), None
        for f in facs:
            rad = 1.2 * f * Af + 1e-18
            for _ in range(its):
                radN = [max(1, int(np.ceil(r * 2.0 ** SD)) + 1) for r in rad]
                B = s.slope(d, radN)
                if B is None:
                    break
                ok, w, rin = s.test(A, B, radN)
                Bf = np.array([b / 2.0 ** SD for b in B]).reshape(N, N)
                Bf = np.block([[Bf, Bf], [Bf, Bf]])
                if best is None or w < best[0]:
                    best = (w, ok, radN, rin)
                if ok or not np.max(np.abs(np.linalg.eigvals(Bf))) < 1:
                    break
                rad = f * solve_real(np.eye(2 * N) - Bf, Af, s.sky)
            if best and best[1]:
                break
        if best is None or not best[1]:
            return None
        return dict(N=N, DC=s.DC, DY=s.DY, LR=s.LR, LM=s.LM, radN=best[2], rinN=best[3],
                    cen=[(stream(s.ts, cen[l][0]), stream(s.ts, cen[l][1])) for l in range(N)],
                    inv=[[(stream(s.tsY, Yd[a][j][0]), stream(s.tsY, Yd[a][j][1])) for j in range(N)] for a in range(N)])


if __name__ == '__main__':
    import sys
    make_tables(sys.argv[1], sys.argv[2])
