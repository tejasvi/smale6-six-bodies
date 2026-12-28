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
"""cells.py: one certified cell of the band: over a small box of the three parameters of a chart, a solution of the ten equations as a polynomial model with radii,
found from a recorded start point (Newton steps, interpolation on 9 x 9 x 9 nodes, an approximate inverse, radii by a few rounds) and tested in whole numbers (kernel.c).

The cells were first made with a matrix library on three kinds of processors, and its last digits depend on the processor: in which pieces a long sum is added, which
products are rounded alone. numbers.c does every such step in the order of each kind (a, b: AVX-512, c: AVX2), and matrices.xz holds the constant matrices of the fit for
each kind. So the same start point, box, setting and kind give the same digits on every machine. Python's standard library and the two C programs are all it needs."""
import ctypes, hashlib, lzma, math, re, struct, sys
from fractions import Fraction as Q
getattr(sys, 'set_int_max_str_digits', lambda n: None)(0)
SD = 64; E = 2 ** 64                                          # all numbers of a text are whole multiples of 2^-64
KINDS = {'a': (0, 256), 'b': (0, 128), 'c': (1, 192)}         # form of the linear algebra, numbers added up in one piece
OPC = dict(var=0, cst=1, add=2, sub=3, mul=4, neg=5, kmul=6, pow=7, cstD=8)
doubles = lambda v: (ctypes.c_double * len(v))(*v); ints = lambda v: (ctypes.c_int * len(v))(*v); longs = lambda v: (ctypes.c_int64 * len(v))(*v)
bytes16 = lambda v: b''.join([int(a).to_bytes(16, 'little', signed=True) for a in v]); from16 = lambda b, n: [int.from_bytes(b.raw[16 * i:16 * i + 16], 'little') for i in range(n)]
kernel = numbers = MEM = None; CAP = 1 << 30; MATRIX = {}


def load(kernel_so, numbers_so, matrices):
    """the two compiled C programs and the constant matrices"""
    global kernel, numbers, MEM
    kernel, numbers = ctypes.CDLL(kernel_so), ctypes.CDLL(numbers_so)
    kernel.pk2_mem.restype, kernel.pk2_mem.argtypes = ctypes.c_void_p, [ctypes.c_size_t]
    MEM = kernel.pk2_mem(CAP)
    with lzma.open(matrices, 'rt') as f:
        for l in f:
            name, kinds, m, k, x = l.split()
            for q in kinds: MATRIX[name, q] = int(m), int(k), doubles(struct.unpack('<%dd' % (int(m) * int(k)), bytes.fromhex(x)))


def trial():
    """does numbers.c, as this machine's compiler built it, keep the order of the operations?  Some small systems of every kind, all numbers of the results in one sum"""
    h, a = hashlib.sha256(), [((k * k * 7919 + 31 * k + 13) % 10007) / 10007 - .5 for k in range(1100)]
    for form in (0, 1):
        for n in (6, 10):
            o = (ctypes.c_double * (2 * n * n))(); numbers.inverse(1, n, doubles(a[:2 * n * n]), o, form); h.update(struct.pack('<%dd' % len(o), *o))
        for n in (12, 20):
            o = doubles(a[-n:]); numbers.solution(n, doubles(a[:n * n]), o, form); h.update(struct.pack('<%dd' % n, *o))
    return h.hexdigest()


# ---- the equations as a list of instructions
class Prog:
    def __init__(s): s.ins, s.cache = [], {}
    def emit(s, t): s.ins.append(t); return len(s.ins) - 1
    def var(s, i): return s.emit(('var', i))
    def const(s, key):
        if key not in s.cache: s.cache[key] = s.emit(key)
        return s.cache[key]
    def cst(s, kr, ki=0): return s.const(('cst', kr, ki))
    def cstD(s, kr, ki, e): return s.const(('cstD', kr, ki, e))
    def add(s, a, b): return s.emit(('add', a, b))
    def sub(s, a, b): return s.emit(('sub', a, b))
    def mul(s, a, b): return s.emit(('mul', a, b))
    def neg(s, a): return s.emit(('neg', a))
    def kmul(s, a, kr, ki=0): return s.emit(('kmul', a, kr, ki))


def dyadic_of(c):
    """a constant as (re + i im) / 2^e in whole numbers"""
    c = complex(c); nr, dr = float(c.real).as_integer_ratio(); ni, di = float(c.imag).as_integer_ratio(); e = max(dr.bit_length() - 1, di.bit_length() - 1)
    return nr * (2 ** e // dr), ni * (2 ** e // di), e


class Reg:
    """a register: arithmetic on it writes instructions"""
    __slots__ = ('P', 'i')
    def __init__(s, P, i): s.P, s.i = P, i
    def _c(s, o):
        if isinstance(o, Reg): return o.i
        kr, ki, e = dyadic_of(o); return s.P.cst(kr, ki) if e == 0 else s.P.cstD(kr, ki, e)
    def __add__(s, o): return s if not isinstance(o, Reg) and o == 0 else Reg(s.P, s.P.add(s.i, s._c(o)))
    def __radd__(s, o): return s if not isinstance(o, Reg) and o == 0 else Reg(s.P, s.P.add(s._c(o), s.i))
    def __sub__(s, o): return s if not isinstance(o, Reg) and o == 0 else Reg(s.P, s.P.sub(s.i, s._c(o)))
    def __rsub__(s, o): return Reg(s.P, s.P.sub(s._c(o), s.i))
    def __mul__(s, o):
        if not isinstance(o, Reg):
            if o == 1: return s
            kr, ki, e = dyadic_of(o); return Reg(s.P, s.P.kmul(s.i, kr, ki)) if e == 0 else Reg(s.P, s.P.mul(s.P.cstD(kr, ki, e), s.i))
        return Reg(s.P, s.P.mul(s.i, o.i))
    __rmul__ = __mul__
    def __neg__(s): return Reg(s.P, s.P.neg(s.i))
    def __pos__(s): return s
    def __pow__(s, n):
        r = s
        for _ in range(n - 1): r = r * s
        return r


def chart_body(rows, N):
    P = Prog(); x = [Reg(P, P.var(a)) for a in range(N)]; p = [Reg(P, P.var(N + b)) for b in range(3)]; out = [r.i for r in rows(x, p)]; assert len(out) == N; return P.ins[N + 3:], out


inputs = lambda n: [('var', i) for i in range(n)]


def program(N, body, outB):
    """inputs: parameters, deviations, centres; unknown = centre + deviation; then the equations"""
    inp = lambda a: 2 * N + 3 + a if a < N else a - N; nin, base = N + 3, 3 * N + 3; new = lambda r: inp(r) if r < nin else base + (r - nin)
    def shift(t): return t if t[0] in ('var', 'cst', 'cstD') else (t[0], new(t[1]), new(t[2])) if t[0] in ('add', 'sub', 'mul') else ('neg', new(t[1])) if t[0] == 'neg' else ('kmul', new(t[1]), t[2], t[3])
    return inputs(2 * N + 3) + [('add', 3 + j, N + 3 + j) for j in range(N)] + [shift(t) for t in body], [new(outB[i]) for i in range(N)]


monos = lambda D: [(d - i, i - j, j) for d in range(D + 1) for i in range(d + 1) for j in range(i + 1)]   # order in the text
monos_fit = lambda D: [(a, b, g - a - b) for g in range(D + 1) for a in range(g + 1) for b in range(g - a + 1)]   # order in which the polynomials are fitted
whole = lambda v: int(round(v * 2 ** SD))
poly = lambda ms, re_, im_: tuple({t: w for t, w in zip(ms, map(whole, v)) if w} for v in (re_, im_))   # a polynomial with whole coefficients, real and imaginary parts


def stream(ts, coef):
    """coefficients as one natural number: 96 bits a monomial, the lowest of them the sign"""
    cur = off = 0
    for t in ts: v = coef.get(t, 0); assert abs(v) < 2 ** 95; cur += ((abs(v) << 1) | (1 if v < 0 else 0)) << off; off += 96
    return cur


def product(A, B, n, piece=1 << 20):
    """A B for a constant matrix A and a complex matrix B with n columns, added up in pieces of a fixed length"""
    m, k, a = A; cut = [0]
    while cut[-1] < k: r = k - cut[-1]; cut.append(cut[-1] + (piece if r >= 2 * piece else (r // 2 + 3) // 4 * 4 if r > piece else r))
    C = (ctypes.c_double * (2 * m * n))()
    if numbers.product(m, k, n, a, B, len(cut), ints(cut), C): raise MemoryError
    return C


def below(b, bound):
    """is the largest eigenvalue of the matrix b, all numbers >= 0, below the bound?  (least and greatest quotient of b x and x for a positive x enclose it)"""
    x = [1.] * len(b)
    for _ in range(100000):
        y = [sum(u * v for u, v in zip(r, x)) for r in b]; q = [u / v for u, v in zip(y, x)]
        if max(q) < bound: return True
        if min(q) >= bound: return False
        m = max(y); x = [u / m + 1e-9 * v for u, v in zip(y, x)]
    return max(q) < bound


class Kernel:
    """one chart and one kind of digits; polynomial degree 6 for the centre, 3 for the inverse, Taylor degree 8 for the residual, 6 for the slope"""
    def __init__(s, rows, kind, DC=6, DY=3, LR=8, LM=6):
        s.DC, s.DY, s.LR, s.LM, s.N = DC, DY, LR, LM, 10; N = s.N; body, s.outB = chart_body(rows, N); P, out = program(N, body, s.outB); q = []
        for t in P: o = t[0]; q.append((t[1], 0, 0, 0) if o in ('var', 'neg') else (0, 0, t[1], t[2]) if o == 'cst' else (t[3], 0, t[1], t[2]) if o == 'cstD' else (t[1], 0, t[2], t[3]) if o == 'kmul' else (t[1], t[2], 0, 0))
        s.exact = len(P), ints([OPC[t[0]] for t in P]), ints([a[0] for a in q]), ints([a[1] for a in q]), longs([a[2] for a in q]), longs([a[3] for a in q]), ints(out)
        # the same equations for numbers.c; what hangs on constants alone is worked out beforehand
        K, e = {}, []
        for i, t in enumerate(inputs(N + 3) + body):
            o, v = t[0], None
            if o == 'cst': v = complex(t[1], t[2])
            elif o == 'cstD': v = complex(t[1], t[2]) / 2.0 ** t[3]
            elif o in ('add', 'sub', 'mul') and t[1] in K and t[2] in K: v = K[t[1]] + K[t[2]] if o == 'add' else K[t[1]] - K[t[2]] if o == 'sub' else K[t[1]] * K[t[2]]
            elif o == 'neg' and t[1] in K: v = -K[t[1]]
            elif o == 'kmul' and t[1] in K: v = complex(t[2], t[3]) * K[t[1]]
            if v is not None: K[i] = v; e.append((1, 0, 0, v.real, v.imag))
            else: e.append((OPC[o], t[1], t[2] if o in ('add', 'sub', 'mul') else 0, float(t[2]) if o == 'kmul' else 0., float(t[3]) if o == 'kmul' else 0.))
        e = list(zip(*e)); s.quick = len(e[0]), ints(e[0]), ints(e[1]), ints(e[2]), doubles(e[3]), doubles(e[4]), N
        s.form, s.piece = KINDS[kind]; U, s.Q, s.PC, s.PY, s.P27 = (MATRIX[n, kind] for n in ('U_%d' % DC, 'Q_%d' % DC, 'PC_%d' % DC, 'PY_%d_%d' % (DC, DY), 'P27'))
        s.msC, s.msY, s.ts6, s.tsY = monos_fit(DC), monos_fit(DY), monos(DC), monos(DY); s.U = [U[2][3 * i:3 * i + 3] for i in range(U[0])]
        s.U27 = [(u, v, w) for u in (-.9, 0., .9) for v in (-.9, 0., .9) for w in (-.9, 0., .9)]

    def newton(s, X, P, its, tol):
        """Newton steps at many points; X: start values, changed in place, P: the parameters.  Returns the largest value of an equation (infinity if a number is not finite) and the derivatives"""
        n = len(P); r, J = (ctypes.c_double * n)(), (ctypes.c_double * (2 * n * s.N * s.N))()
        bad = numbers.newton(*s.quick, n, X, doubles([v for p in P for v in p]), ints(s.outB), its, ctypes.c_double(tol), r, J, s.form); assert bad < 2, 'newton'
        return math.inf if bad else max(r), J

    def rows(s, what, d, n, *more):
        """the exact test (kernel.c): norms of the residual rows (pk2_A) and of the slope rows (pk2_B)"""
        o = ctypes.create_string_buffer(16 * n); rc = getattr(kernel, what)(s.LR if what == 'pk2_A' else s.LM, s.N, *s.exact, d[0], d[1], s.DC, d[2], s.DY, *more, ctypes.c_void_p(MEM), ctypes.c_size_t(CAP), o)
        return from16(o, n) if rc == 0 else None

    def test(s, A, B, radN):
        N = s.N; w = 0.; ok = all(r > 0 for r in radN)
        for a in range(2 * N):
            lhs = (A[a % N] << SD) + sum(B[(a % N) * N + b % N] * radN[b] for b in range(2 * N)); rhs = radN[a] << SD; ok &= lhs < rhs; w = max(w, lhs / rhs if rhs else 9e9)
        return ok, w

    def model(s, p0, H, x0):
        """centre polynomials, approximate inverse, residual norms: everything but the radii; a word in place of them if a step fails"""
        N, n = s.N, len(s.U); x = doubles(x0)
        if not s.newton(x, [p0], 30, 1e-15)[0] < 1e-9: return 'centre'
        Z = doubles(list(x) * 27)
        for t in (.5, 1.): r, _ = s.newton(Z, [[p0[b] + H[b] * t * u[b] for b in range(3)] for u in s.U27], 12, 1e-12)
        if not r <= 1e-6: return 'nodes'
        Z = product(s.Q, product(s.P27, Z, N), N); r, J = s.newton(Z, [[p0[b] + H[b] * u[b] for b in range(3)] for u in s.U], 8, 1e-14)
        if not r <= 1e-6 * max(1., max(math.hypot(Z[i], Z[i + 1]) for i in range(0, len(Z), 2))): return 'nodes'
        Y = (ctypes.c_double * (2 * n * N * N))(); assert not numbers.inverse(n, N, J, Y, s.form), 'inverse'
        C, Y = product(s.PC, Z, N, s.piece), product(s.PY, Y, N * N, s.piece)
        cen = [poly(s.msC, C[2 * l::2 * N], C[2 * l + 1::2 * N]) for l in range(N)]; inv = [[poly(s.msY, Y[2 * (a * N + j)::2 * N * N], Y[2 * (a * N + j) + 1::2 * N * N]) for j in range(N)] for a in range(N)]
        z = [0] * len(s.ts6); par = [poly(((0, 0, 0), tuple(1 if i == b else 0 for i in range(3))), (p0[b], H[b]), (0., 0.))[0] for b in range(3)]
        d = ints([1] * 3 + [0] * N + [1] * N), bytes16([v for q in par for v in [q.get(t, 0) for t in s.ts6] + z] + z * (2 * N) + [q.get(t, 0) for c in cen for q in c for t in s.ts6]), bytes16([q.get(t, 0) for a in inv for c in a for q in c for t in s.tsY])
        A = s.rows('pk2_A', d, N)
        return 'range' if A is None else (cen, inv, d, A)

    def radii(s, M, factors, floor, least, its=5):
        """the radii, tried with the growth factors one after the other; None if no round passes the exact test"""
        N = s.N; d, A = M[2], M[3]; Af = [a / 2.0 ** SD for a in A] * 2; top = max(Af); Af = [max(a, floor * top) for a in Af]; best = None
        for f in factors:
            rad = [1.2 * f * a + 1e-18 for a in Af]
            for _ in range(its):
                rad = [max(r, least) for r in rad]; radN = [max(1, math.ceil(r * 2.0 ** SD) + 1) for r in rad]; B = s.rows('pk2_B', d, N * N, bytes16([radN[l] + radN[N + l] for l in range(N)]))
                if B is None: break
                ok, w = s.test(A, B, radN); b = [[B[i * N + j] / 2.0 ** SD for j in range(N)] for i in range(N)]
                if best is None or w < best[0]: best = w, ok, radN
                if ok or not below(b, .5): break
                y = doubles(Af); assert not numbers.solution(2 * N, doubles([(i == j) - b[i % N][j % N] for i in range(2 * N) for j in range(2 * N)]), y, s.form), 'radii'       # 1 - (b b; b b)
                rad = [f * v for v in y]
            if best and best[1]: break
        return best[2] if best and best[1] else None


# ---- the text of a cell
FACTORS = [(1.3, 1.7), (16., 8., 4., 2.5), (2.2, 2.0, 1.85), (1.12, 1.1), (1.04, 1.03, 1.02), (64., 8., 2.), (1024., 128., 16., 4.), (4096., 512., 64., 8.), (65536., 4096., 512., 64., 8.),
           (2. ** 20, 65536., 4096., 512., 64., 8.), (2. ** 24, 2. ** 20, 65536., 4096., 512., 64., 8.)]
FLOORS = [0., 1e-2, 1e-3, 1e-4]; LEAST = [2.0 ** -34, 0.]
hx = lambda t: re.sub(r'(?<![\w.])\d{19,}', lambda m: 'nat_lit 0x%x' % int(m.group(0)), t); il = lambda v: '[' + ', '.join('(%d)' % a for a in v) + ']'; tr = lambda a: '(%d, %d, %d)' % tuple(a); pair = lambda c, ts: '[(%d, %d)]' % (stream(ts, c[0]), stream(ts, c[1]))


def cell_text(Z, i, box, M, radN, K):
    """Z = chart, i = number of the cell, box = six fractions (centre, half widths), M = model"""
    c, h = box[:3], box[3:]; c0 = [int(Q(a) * E) for a in c]; h0 = [int(Q(a) * E) for a in h]; lo, hi = [a - b for a, b in zip(c0, h0)], [a + b for a, b in zip(c0, h0)]; cen, Yd = M[0], M[1]
    O = ['/-! box %d: centre %s, half widths %s -/' % (i, ' '.join(c), ' '.join(h)), 'namespace C%d' % i, '', 'noncomputable def cenSt : List (List (ℕ × ℕ)) := [' + hx(',\n  '.join(pair(p, K.ts6) for p in cen)) + ']', '',
         'noncomputable def ySt : List (List (List (ℕ × ℕ))) := [' + hx(',\n  '.join('[' + ', '.join(pair(e, K.tsY) for e in row) + ']' for row in Yd)) + ']', '',
         'noncomputable def D : Cell := ⟨K8, 96, ts6, tsY, fun b => %s.getD b 0, fun b => %s.getD b 0, cenSt, [%s]⟩' % (il(c0), il(h0), ', '.join(str(a) for a in radN)), '',
         'theorem chkF : PKL.Fast.rowRinF K8 K6 10 6 96 ts6 tsY D.pcs Cell.parSt [] D.cenSt ySt D.radN D.radN 10 BBX1.Cse%s.prog2 BBX1.Cse%s.out2 = true := by decide +kernel' % (Z, Z), '', 'theorem chk : rowChk BBX1.Ch%s.body BBX1.Ch%s.outB D ySt = true := C0DZL.rowChk_of_cse BBX1.Cse%s.cse D ySt chkF' % (Z, Z, Z), '',
         'theorem ok : okLs ck%s D := okLs_of_chk ck%s D ySt rfl rfl (PKLK.hpcs_of K8 _ (by decide +kernel)) BBX1.Ch%s.hwf BBX1.Ch%s.hout BBX1.Ch%s.prog_ok BBX1.Ch%s.out_len chk (by decide +kernel) (fun _ _ _ _ => trivial)' % (Z, Z, Z, Z, Z, Z), '',
         'noncomputable def L : Lf := ⟨D, ⟨%s, %s⟩⟩' % (tr(lo), tr(hi)), '', 'theorem o : okS8 ck%s L := okS8_fast ck%s _ _ ok rfl rfl (by decide +kernel) (by unfold lbox; decide +kernel)' % (Z, Z), '',
         '/-- one finished cell as a piece: exactly one zero over every mass of its box -/', 'theorem piece : Piece (tubeB ck%s.Q D (MBG md%s L.b)) (MBG md%s L.b) := pieceS ck%s bd%s D ok L.b o.1.2.2' % (Z, Z, Z, Z, Z), '', 'end C%d' % i, '']
    return '\n'.join(O) + '\n'


def model(K, box, start):
    """start = the start point, twenty numbers (real and imaginary parts)"""
    return K.model([float(Q(a)) for a in box[:3]], [float(Q(a)) for a in box[3:]], start)
