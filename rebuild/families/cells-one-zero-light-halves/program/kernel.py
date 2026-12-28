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
"""kernel.py: the certificate of one cell, computed from its box and from one approximate solution at the centre.
A cell is a box  p0 - H <= p <= p0 + H  in three real parameters.  Newton's method (double precision) follows the solution to some hundred nodes of the box; a polynomial centre of degree DC
and a polynomial approximate inverse of degree DY are fitted to them and rounded to integers over 2^64; then the row test is done in exact integers (rowtest.c, the same integers as Lean's
kernel computes them), first for the residual (A), then for the slopes at given radii (B), and the radii are chosen so that the test passes.
use:  K = Kernel(chart module, DC, DY, LR, LM, kind);  r = K.cell(p0, H, x0)  ->  dict(rc = 0 when the test passed, cert = the integers of the Lean texts)

THE LAST DIGITS.  A matrix library adds a long sum in pieces whose length follows the processor's cache, and solves small systems by steps that follow the processor, so our files are of three
kinds: a = AMD with AVX-512 (pieces of 256 terms), b = Intel with AVX-512 (128), c = processors without AVX-512 (192).  Here numbers.c takes the products, the solutions of linear systems and the
inverses step by step as the library took them for each kind, and the constant matrices of the fit come from data/fit.xz: one processor writes all three kinds, whatever library stands behind numpy."""
import ctypes, lzma, os, platform, shutil, subprocess, sys, tempfile
import numpy as np
import scaled_nodes

sys.set_int_max_str_digits(0)
HERE = os.path.dirname(os.path.abspath(__file__))
SDATA = 64


def library():
    """numbers.c and rowtest.c as one shared library: from the file CELL_LIB if there is one, else compiled into a temporary folder (and kept under the name CELL_LIB, if it is set)"""
    p = os.environ.get('CELL_LIB')
    if p and os.path.exists(p): return ctypes.CDLL(p)
    cc = os.environ.get('CC') or next((c for c in ('gcc', 'cc', 'clang') if shutil.which(c)), None)
    if cc is None: raise SystemExit('a C compiler (gcc, cc or clang) is needed for program/numbers.c and program/rowtest.c')
    if os.path.exists('/proc/cpuinfo') and platform.machine() == 'x86_64' and not {'fma', 'avx2'} <= set(open('/proc/cpuinfo').read().split()): raise SystemExit('a processor with AVX2 and fused multiply-add is needed (made since about 2013)')
    d = tempfile.mkdtemp(); o = os.path.join(d, 'cells.so')
    subprocess.run([cc, '-O3', '-ffp-contract=off', '-shared', '-fPIC'] + ['-march=x86-64-v3'] * (platform.machine() == 'x86_64') + ['-o', o, os.path.join(HERE, 'rowtest.c'), os.path.join(HERE, 'numbers.c'), '-lm'], check=True); r = ctypes.CDLL(o)
    if p: q = '%s.%d' % (p, os.getpid()); shutil.copyfile(o, q); os.replace(q, p)
    shutil.rmtree(d, ignore_errors=True); return r


# ---- monomials, packed integers
_monos = {}

def monos(D):
    r = _monos.get(D)
    if r is None:
        r = [(d - i, i - j, j) for d in range(D + 1) for i in range(d + 1) for j in range(i + 1)]
        _monos[D] = r
    return r

def monos_fit(D):
    """the same monomials in the order of the fit"""
    out = []
    for g in range(D + 1):
        for a in range(g + 1):
            for b in range(g - a + 1):
                out.append((a, b, g - a - b))
    return out


def enc_stream(wd, ts, coef):
    """coef: dict monomial -> int digit (at scale S); fields LSB first, |digit| < 2^(wd-1)"""
    cur = 0
    off = 0
    for t in ts:
        v = coef.get(t, 0)
        mag = abs(v)
        assert mag < 2 ** (wd - 1), ('field overflow', t, v, wd)
        cur = cur + (((mag << 1) | (1 if v < 0 else 0)) << off)
        off = off + wd
    return cur


# ---- a chart traced once into a program of additions and multiplications
def dyr(v, S=SDATA):
    return int(round(v * 2 ** S))


class Prog:
    def __init__(self):
        self.ins = []
        self.cache = {}

    def emit(self, t):
        self.ins.append(t)
        return len(self.ins) - 1

    def var(self, i):
        return self.emit(('var', i))

    def cst(self, kr, ki=0):
        key = ('cst', kr, ki)
        if key not in self.cache:
            self.cache[key] = self.emit(key)
        return self.cache[key]

    def add(self, a, b):
        return self.emit(('add', a, b))

    def sub(self, a, b):
        return self.emit(('sub', a, b))

    def mul(self, a, b):
        return self.emit(('mul', a, b))

    def neg(self, a):
        return self.emit(('neg', a))

    def kmul(self, a, kr, ki=0):
        return self.emit(('kmul', a, kr, ki))

    def cstD(self, kr, ki, e):
        key = ('cstD', kr, ki, e)
        if key not in self.cache:
            self.cache[key] = self.emit(key)
        return self.cache[key]

    def scale2(self, a, e):
        if e == 0:
            return a
        if e > 0:
            return self.kmul(a, 2 ** e, 0)
        return self.mul(self.cstD(1, 0, -e), a)


def dyadic_of(c):
    """exact (num_re, num_im, e) with value (num_re + i num_im) / 2^e for an int / float / complex constant"""
    c = complex(c)
    nr, dr = float(c.real).as_integer_ratio()
    ni, di = float(c.imag).as_integer_ratio()
    e = max(dr.bit_length() - 1, di.bit_length() - 1)
    return nr * (2 ** e // dr), ni * (2 ** e // di), e


class Reg:
    """a program register; arithmetic emits instructions"""
    __slots__ = ('P', 'i')

    def __init__(self, P, i):
        self.P = P
        self.i = i

    def _c(self, o):
        if isinstance(o, Reg):
            return o.i
        kr, ki, e = dyadic_of(o)
        return self.P.cst(kr, ki) if e == 0 else self.P.cstD(kr, ki, e)

    def __add__(self, o):
        if not isinstance(o, Reg) and o == 0:
            return self
        return Reg(self.P, self.P.add(self.i, self._c(o)))

    def __radd__(self, o):
        if not isinstance(o, Reg) and o == 0:
            return self
        return Reg(self.P, self.P.add(self._c(o), self.i))

    def __sub__(self, o):
        if not isinstance(o, Reg) and o == 0:
            return self
        return Reg(self.P, self.P.sub(self.i, self._c(o)))

    def __rsub__(self, o):
        return Reg(self.P, self.P.sub(self._c(o), self.i))

    def __mul__(self, o):
        if not isinstance(o, Reg):
            if o == 1:
                return self
            kr, ki, e = dyadic_of(o)
            if e == 0:
                return Reg(self.P, self.P.kmul(self.i, kr, ki))
            return Reg(self.P, self.P.mul(self.P.cstD(kr, ki, e), self.i))
        return Reg(self.P, self.P.mul(self.i, o.i))
    __rmul__ = __mul__

    def __neg__(self):
        return Reg(self.P, self.P.neg(self.i))

    def __pos__(self):
        return self

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 1
        r = self
        for _ in range(n - 1):
            r = r * self
        return r


# ------------------------------------------------------------------ the consumer system in scaled unknowns


def rmap(nin, base, inp, r):
    return inp(r) if r < nin else base + (r - nin)


def relocIns(nin, base, inp, t):
    op = t[0]
    rm = lambda r: rmap(nin, base, inp, r)
    if op in ('var', 'cst', 'cstD'):
        return t
    if op in ('add', 'sub', 'mul'):
        return (op, rm(t[1]), rm(t[2]))
    if op == 'neg':
        return ('neg', rm(t[1]))
    if op == 'kmul':
        return ('kmul', rm(t[1]), t[2], t[3])
    if op == 'pow':
        return ('pow', rm(t[1]), t[2])
    raise ValueError(t)


def varsP(n):
    return [('var', i) for i in range(n)]


def opsBelow(n, t):
    op = t[0]
    if op == 'var':
        return False
    if op in ('cst', 'cstD'):
        return True
    if op in ('add', 'sub', 'mul'):
        return t[1] < n and t[2] < n
    return t[1] < n


def wfB(nin, body):
    return all(opsBelow(nin + k, t) for k, t in enumerate(body))


def chart_body(RM, N):
    """trace rows(x, p) ONCE on the chart inputs var 0..N+2: (body, outB) with body = instructions after the input loads"""
    P = Prog()
    x = [Reg(P, P.var(a)) for a in range(N)]
    p = [Reg(P, P.var(N + b)) for b in range(3)]
    rows = RM.rows(x, p)
    assert len(rows) == N
    outB = []
    for i, r_ in enumerate(rows):
        if not isinstance(r_, Reg):
            raise ValueError('row %d is a constant' % i)
        outB.append(r_.i)
    body = P.ins[N + 3:]
    assert P.ins[:N + 3] == [('var', a) for a in range(N + 3)]
    assert wfB(N + 3, body), 'chart body not well formed'
    assert all(o < N + 3 + len(body) for o in outB)
    return body, outB


def dy_poly(coef):
    re = {}
    im = {}
    ex = {}
    for t, c in coef.items():
        cr, ci = dyr(c.real), dyr(c.imag)
        if cr:
            re[t] = cr
        if ci:
            im[t] = ci
        ex[t] = complex(cr, ci) / 2.0 ** SDATA
    return re, im, ex


def buildProg1(N, body):
    """the chart as a program in the scaled unknowns (centre + radius times cube variable), as Lean builds it"""
    inp = lambda a: 2 * N + 3 + a if a < N else a - N
    return (varsP(2 * N + 3) + [('add', 3 + j, N + 3 + j) for j in range(N)]
            + [relocIns(N + 3, 3 * N + 3, inp, t) for t in body])


def buildOut1(N, outB):
    inp = lambda a: 2 * N + 3 + a if a < N else a - N
    return [rmap(N + 3, 3 * N + 3, inp, outB[i]) for i in range(N)]


# ---- the certificate
OPC = dict(var=0, cst=1, add=2, sub=3, mul=4, neg=5, kmul=6, pow=7, cstD=8); SD = 64
lib = library(); lib.arena.restype = ctypes.c_void_p; lib.arena.argtypes = [ctypes.c_size_t]; CAP = 1 << 30; MEM = lib.arena(CAP)
i32 = lambda a: (ctypes.c_int * len(a))(*a); i64 = lambda a: (ctypes.c_int64 * len(a))(*a); int128s = lambda v: b''.join([int(a).to_bytes(16, 'little', signed=True) for a in v])
frb = lambda b, n: [int.from_bytes(b.raw[16 * i:16 * i + 16], 'little') for i in range(n)]; ptr = lambda a: ctypes.c_void_p(a.ctypes.data)


PIECE = {'a': 256, 'b': 128, 'c': 192}; _fit = {}
def fit_table(kind):
    """data/fit.xz: for each matrix a line with its name, rows and columns and a line with its numbers by rows, 16 hexadecimal digits each"""
    if not _fit:
        with lzma.open(os.path.join(HERE, '..', 'data', 'fit.xz'), 'rt') as f:
            for line in f: name, m, k = line.split(); _fit[name] = np.frombuffer(bytes.fromhex(f.readline()), '>f8').astype(float).reshape(int(m), int(k))
    return lambda name: _fit[kind + '_' + name] if kind + '_' + name in _fit else _fit[name]


class Matrix:
    """a constant real matrix; products with complex matrices are added up in pieces of fixed length"""
    def __init__(s, A, piece):
        s.A = np.ascontiguousarray(A, float); s.m, s.k = s.shape = s.A.shape; c = [0]
        while c[-1] < s.k: m = s.k - c[-1]; c.append(c[-1] + (piece if m >= 2 * piece else (m // 2 + 3) // 4 * 4 if m > piece else m))
        s.nc = len(c); s.cut = i32(c)

    def __matmul__(s, B):
        B = np.ascontiguousarray(B, complex); C = np.empty((s.m, B.shape[1]), complex); p = ctypes.c_void_p; lib.product(s.m, s.k, B.shape[1], p(s.A.ctypes.data), p(B.ctypes.data), s.nc, s.cut, p(C.ctypes.data)); return C


class Kernel:
    def __init__(s, rows, DC=6, DY=3, LR=8, LM=6, kind='a'):
        s.rows, s.DC, s.DY, s.LR, s.LM = rows.__name__, DC, DY, LR, LM; s.RM = rows; s.N = N = s.RM.NX; s.body, s.outB = chart_body(s.RM, N); s.prog, s.out = buildProg1(N, s.body), buildOut1(N, s.outB); s.cprog = varsP(N + 3) + s.body
        P = s.prog; assert all(t[0] in OPC for t in P); a, b, kr, ki = [], [], [], []
        for t in P:
            o = t[0]; q = (t[1], 0, 0, 0) if o in ('var', 'neg') else (0, 0, t[1], t[2]) if o == 'cst' else (t[3], 0, t[1], t[2]) if o == 'cstD' else (t[1], 0, t[2], t[3]) if o == 'kmul' else (t[1], t[2], 0, 0); a.append(q[0]); b.append(q[1]); kr.append(q[2]); ki.append(q[3])
        s.cop, s.ca, s.cb, s.ckr, s.cki, s.cout, s.np = i32([OPC[t[0]] for t in P]), i32(a), i32(b), i64(kr), i64(ki), i32(s.out), len(P)
        T = fit_table(kind); s.kind = kind; s.sky = int(kind != 'c'); s.msC, s.msY, s.ts6, s.tsY = monos_fit(DC), monos_fit(DY), monos(DC), monos(DY); assert DC <= LR and DY <= LM
        s.U, s.Q, s.P27, s.PC, s.PY = T('U_%d' % DC), Matrix(T('Q_%d' % DC), PIECE[kind]), Matrix(T('P27'), PIECE[kind]), Matrix(T('PC_%d' % DC), PIECE[kind]), Matrix(T('PY_%d_%d' % (DC, DY)), PIECE[kind]); s.U27 = np.array([[u, v, w] for u in (-.9, 0, .9) for v in (-.9, 0, .9) for w in (-.9, 0, .9)]); s.calls = [0, 0]; s.compiled()

    def compiled(s):
        """the program of the chart for numbers.c: sums and products of constants are done here, once"""
        C, L = {}, []
        for i, t in enumerate(s.cprog):
            o = t[0]; c = None
            if o == 'cst': c = complex(t[1], t[2])
            elif o == 'cstD': c = complex(t[1], t[2]) / 2.0 ** t[3]
            elif o in ('add', 'sub', 'mul') and t[1] in C and t[2] in C: c = C[t[1]] + C[t[2]] if o == 'add' else C[t[1]] - C[t[2]] if o == 'sub' else C[t[1]] * C[t[2]]
            elif o == 'neg' and t[1] in C: c = -C[t[1]]
            elif o == 'kmul' and t[1] in C: c = complex(t[2], t[3]) * C[t[1]]
            if c is not None: C[i] = c; L.append((1, 0, 0, c.real, c.imag))
            else: L.append((dict(var=0, add=2, sub=3, mul=4, neg=5, kmul=6)[o], t[1], t[2] if o in ('add', 'sub', 'mul') else 0, float(t[2]) if o == 'kmul' else 0., float(t[3]) if o == 'kmul' else 0.))
        f64 = lambda x: (ctypes.c_double * len(x))(*x); s.fjp = (len(L), i32([t[0] for t in L]), i32([t[1] for t in L]), i32([t[2] for t in L]), f64([t[3] for t in L]), f64([t[4] for t in L]), s.N); s.fjo = i32(s.outB)

    def FJ(s, Xb, Pm):
        """values and derivatives of the equations at many points"""
        B, N = Xb.shape[0], s.N; X = np.ascontiguousarray(np.asarray(Xb, complex).T); Q = np.ascontiguousarray(np.asarray(Pm).astype(complex).T); f = np.empty((B, N), complex); J = np.empty((B, N, N), complex); p = ctypes.c_void_p
        if lib.fj(*s.fjp, B, p(X.ctypes.data), p(Q.ctypes.data), s.fjo, p(f.ctypes.data), p(J.ctypes.data)): raise MemoryError('fj')
        return f, J

    def solve(s, J, f):
        """complex systems, one right side each"""
        J, f = np.ascontiguousarray(J, complex), np.ascontiguousarray(f, complex); x = np.empty_like(f); lib.zsolve(len(J), J.shape[1], ptr(J), ptr(f), ptr(x), s.sky); return x

    def inverse(s, J):
        J = np.ascontiguousarray(J, complex); X = np.empty_like(J); lib.zinv(len(J), J.shape[1], ptr(J), ptr(X), s.sky); return X

    def solve_real(s, M, b):
        M, b = np.ascontiguousarray(M, float), np.ascontiguousarray(b, float); x = np.empty_like(b); lib.dsolve(1, len(b), ptr(M), ptr(b), ptr(x), s.sky); return x

    def newton(s, Xb, Pm, its=30, tol=1e-15):
        Xb = Xb.copy()
        for _ in range(its):
            f, J = s.FJ(Xb, Pm); d = s.solve(J, f); Xb = Xb - d
            if np.all(np.max(np.abs(d), 1) <= tol * np.maximum(1., np.max(np.abs(Xb), 1))): break
            if not np.all(np.isfinite(Xb)): break
        f, J = s.FJ(Xb, Pm); return Xb, np.max(np.abs(f), 1), J

    def zero(s, p, x, its=30):
        x, r, _ = s.newton(np.asarray(x, complex)[None], np.array([p], float), its); return x[0], float(r[0])

    def nodes(s, p0, H, x0):
        p0, H = np.array(p0, float), np.array(H, float); Z = np.tile(x0, (27, 1))
        for t in (.5, 1.): Z, r, _ = s.newton(Z, p0 + H * t * s.U27, 12, 1e-12)
        if not np.all(np.isfinite(Z)) or np.max(r) > 1e-6: return None
        return s.newton(s.Q @ (s.P27 @ Z), p0 + H * s.U, 8, 1e-14)

    def pack(s, cen, Yd, pdy):
        N = s.N; n6 = len(s.ts6); has = [1] * 3 + [0] * N + [1] * N; ec = []
        for b in range(3): ec += [pdy[b][0].get(t, 0) for t in s.ts6] + [0] * n6
        ec += [0] * (2 * n6 * N)
        for l in range(N): ec += [cen[l][0].get(t, 0) for t in s.ts6] + [cen[l][1].get(t, 0) for t in s.ts6]
        y = []
        for a in range(N):
            for j in range(N): y += [Yd[a][j][0].get(t, 0) for t in s.tsY] + [Yd[a][j][1].get(t, 0) for t in s.tsY]
        return i32(has), int128s(ec), int128s(y)

    def normA(s, d):
        o = ctypes.create_string_buffer(16 * s.N); rc = lib.rows_A(s.LR, s.N, s.np, s.cop, s.ca, s.cb, s.ckr, s.cki, s.cout, d[0], d[1], s.DC, d[2], s.DY, ctypes.c_void_p(MEM), ctypes.c_size_t(CAP), o); s.calls[0] += 1; return frb(o, s.N) if rc == 0 else None

    def normB(s, d, radN):
        o = ctypes.create_string_buffer(16 * s.N * s.N); rad = int128s([radN[l] + radN[s.N + l] for l in range(s.N)]); rc = lib.rows_B(s.LM, s.N, s.np, s.cop, s.ca, s.cb, s.ckr, s.cki, s.cout, d[0], d[1], s.DC, d[2], s.DY, rad, ctypes.c_void_p(MEM), ctypes.c_size_t(CAP), o); s.calls[1] += 1; return frb(o, s.N * s.N) if rc == 0 else None

    def test(s, A, B, radN):
        N = s.N; w = 0.; ok = all(r > 0 for r in radN); rin = []
        for a in range(2 * N):
            lhs = (A[a % N] << SD) + sum(B[(a % N) * N + b % N] * radN[b] for b in range(2 * N)); rhs = radN[a] << SD; ok &= lhs < rhs; w = max(w, lhs / rhs if rhs else 9e9); rin.append(-(-lhs >> SD))
        return ok, w, rin

    def cell(s, p0, H, x0, facs=(1.3, 1.7), certout=False, its=5, wd=96, wide=False, scaled=''):
        """wd: bits a coefficient in the packed integers; wide: the second rule for the radii (several growth factors, the largest box that passes with the best margin); scaled: when not empty, the zeros at the nodes are followed in the scaled unknowns of scaled_nodes.py, with these signs for its third powers"""
        N = s.N; x0, r0 = s.zero(p0, x0)
        if not r0 < 1e-9: return dict(rc=2, worst=np.inf, why='centre')
        nd = scaled_nodes.nodes(s, p0, H, x0, scaled) if scaled else s.nodes(p0, H, x0)
        if nd is None or not np.all(np.isfinite(nd[0])) or np.max(nd[1]) > 1e-6 * max(1., np.max(np.abs(nd[0]))): return dict(rc=2, worst=np.inf, why='nodes', x0=x0)
        Z, _, J = nd; Ys = s.inverse(J); sc = s.PC @ Z; sy = s.PY @ Ys.reshape(len(Z), N * N); cen = [dy_poly({m: sc[i, l] for i, m in enumerate(s.msC)}) for l in range(N)]; Yd = [[dy_poly({m: sy[i, a * N + j] for i, m in enumerate(s.msY)}) for j in range(N)] for a in range(N)]
        pdy = [dy_poly({(0, 0, 0): complex(p0[b]), tuple(1 if i == b else 0 for i in range(3)): complex(H[b])}) for b in range(3)]; d = s.pack(cen, Yd, pdy); A = s.normA(d)
        if A is None: return dict(rc=4, worst=np.inf, why='range A', x0=x0)
        Af = np.array([a / 2.0 ** SD for a in A] * 2); best = None; tr = []
        for f in ((10., 6., 4., 2.5, 1.7, 1.3) if wide else facs):
            rad = 1.2 * f * Af + 1e-18
            if wide: best0, best = best, None
            for it in range(its):
                radN = [max(1, int(np.ceil(r * 2.0 ** SD)) + 1) for r in rad]; B = s.normB(d, radN)
                if B is None: tr.append('range'); break
                ok, w, rin = s.test(A, B, radN); tr.append(round(w, 3)); Bf = np.array([b / 2.0 ** SD for b in B]).reshape(N, N); Bf = np.block([[Bf, Bf], [Bf, Bf]])
                if best is None or w < best[0]: best = (w, ok, radN, rin, float(np.max(np.abs(np.linalg.eigvals(Bf)))))
                if ok or not np.max(np.abs(np.linalg.eigvals(Bf))) < 1: break
                rad = f * s.solve_real(np.eye(2 * N) - Bf, Af)
            if wide:
                if best is not None: best = best + ((1 - best[0]) * float(np.min(np.array(best[2]) / 2.0 ** SD / np.maximum(Af, 2.0 ** -SD))) if best[1] else -best[0],)
                if best is None or (best0 is not None and best0[5] >= best[5]): best = best0
            elif best and best[1]: break
        if best is None: return dict(rc=4, worst=np.inf, why='range B', x0=x0, Amax=float(np.max(Af)))
        w, ok, radN, rin, rho = best[:5]; r = dict(rc=0 if ok else 3, worst=w, x0=x0, Amax=float(np.max(Af)), rho=rho, tr=tr, sc=sc, d=d, radN=radN)
        if ok and certout:
            st = lambda dp, ts: [enc_stream(wd, ts, dp[0]), enc_stream(wd, ts, dp[1])]
            r['cert'] = dict(rows=s.rows, point='', N=N, p0=[float(a) for a in p0], H=[float(a) for a in H], DC=s.DC, DY=s.DY, radN=radN, row_ok=True, worst=w, float_rho=rho, float_rmax=0., rinN=rin, RADMUL=1.0, prog=s.prog, out=s.out, body=s.body, outB=s.outB,
                             pcs=[[[list(t), int(c)] for t, c in sorted(pdy[b][0].items())] for b in range(3)], par_st=[[] for _ in range(N)], lam_st=[], cen_st=[[st(cen[l], s.ts6)] for l in range(N)], Y_st=[[[st(Yd[a][j], s.tsY)] for j in range(N)] for a in range(N)], LR=s.LR, LM=s.LM, SDATA=SD, wd=wd)
        return r
