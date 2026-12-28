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
"""The certificate of a part of a tube: out of the box of the part, the orders and the centre polynomials of the finished tube.

The solution is followed by Newton's method from the middle of the box to the Chebyshev nodes, the centres and the approximate inverse are fitted there, rounded to multiples of 2^-64, and the radii are found with the same
whole-number test that Lean's kernel repeats (c/row_test.c).  Then the centres of the part are compared with those of the finished tube, moved into the coordinates of the part.

The last digits of such numbers hang on the processor and its libraries.  Every step in floating point is therefore written out in a fixed order (c/*.c), in the form of the processors with which the texts were made.  Three ways
of the centres occur: T, Taylor polynomials out of the solutions at 13^3 points of a torus, S, two more Newton steps and two refinements of the fit (both in 80 bits), and D, the fit in double precision alone."""
import ctypes, json, lzma, math, os, re, sys
import numpy as np
sys.set_int_max_str_digits(0)   # the packed streams are single numbers of up to 5,000 digits
HERE = os.path.dirname(os.path.abspath(__file__)); LD, CL = np.longdouble, np.clongdouble; ONE = 1 << 64; WIDTH = 96
CODE = dict(var=0, cst=1, add=2, sub=3, mul=4, neg=5, kmul=6, pow=7, cstD=8); PIECE = {'a': 256, 'b': 128}; LIB = None; MATRIX, ROOTS = {}, {}; CHART = json.load(open(HERE + '/charts.json')); MEM, CAP = None, 1 << 30
at = lambda A: ctypes.c_void_p(A.ctypes.data)
i32 = lambda a: (ctypes.c_int * len(a))(*a)
i64 = lambda a: (ctypes.c_int64 * len(a))(*a)
whole128 = lambda v: b''.join(int(a).to_bytes(16, 'little', signed=True) for a in v)
from128 = lambda b, n: [int.from_bytes(b.raw[16 * i:16 * i + 16], 'little') for i in range(n)]


def start(lib):
    global LIB, MEM
    if np.finfo(LD).nmant != 63: raise SystemExit('this program needs the 80-bit numbers of x86-64 processors')
    LIB = ctypes.CDLL(lib); LIB.pk2_mem.restype = ctypes.c_void_p; LIB.pk2_mem.argtypes = [ctypes.c_size_t]; LIB.sum_of_products.restype = ctypes.c_double; MEM = LIB.pk2_mem(CAP)


def monomials(d):
    """the order of the packed streams"""
    return [(g - i, i - j, j) for g in range(d + 1) for i in range(g + 1) for j in range(i + 1)]


def monomials_of_the_fit(d): return [(a, b, g - a - b) for g in range(d + 1) for a in range(g + 1) for b in range(g - a + 1)]


def fields(v, n): return [-(f >> 1) if f & 1 else f >> 1 for f in ((v >> WIDTH * i) & ((1 << WIDTH) - 1) for i in range(n))]


def stream(ts, c):
    r = 0
    for i, t in enumerate(ts): v = c.get(t, 0); assert abs(v) < 1 << WIDTH - 1; r |= (abs(v) << 1 | (v < 0)) << WIDTH * i
    return r


def matrix(name, form):
    if not MATRIX:
        for l in lzma.open(HERE + '/../data/fit_matrices.txt.xz', 'rt'):
            n, r, c, f, w = l.rstrip('\n').split(' ', 4); size = int(r), int(c)
            if f == 'first': MATRIX[n, 'a'] = np.frombuffer(bytes.fromhex(w), '<f8').reshape(size)
            elif w.startswith('is '): MATRIX[n, f] = MATRIX[n, w[3:]]
            else: MATRIX[n, f] = (np.ascontiguousarray(MATRIX[n, 'a']).view(np.int64) + np.array(w.split(), np.int64).reshape(size)).view(float)
    return MATRIX[name, form]


class Real:
    """a real matrix; its product with a complex one is added up in pieces of fixed length"""
    def __init__(s, A, piece=1 << 20):
        s.A = np.ascontiguousarray(A, float); s.m, s.k = s.A.shape; c = [0]
        while c[-1] < s.k: m = s.k - c[-1]; c.append(c[-1] + (piece if m >= 2 * piece else (m // 2 + 3) // 4 * 4 if m > piece else m))
        s.nc, s.cut = len(c), i32(c)

    def __matmul__(s, B): B = np.ascontiguousarray(B, complex); C = np.empty((s.m, B.shape[1]), complex); LIB.product(s.m, s.k, B.shape[1], at(s.A), at(B), s.nc, s.cut, at(C)); return C


def solve(J, f):
    J, f = np.ascontiguousarray(J, complex), np.ascontiguousarray(f, complex); x = np.empty_like(f)
    if LIB.solutions(len(J), J.shape[1], at(J), at(f), at(x), 0): raise np.linalg.LinAlgError
    return x


def inverse(J):
    J = np.ascontiguousarray(J, complex); X = np.empty_like(J)
    if LIB.inverse(len(J), J.shape[1], at(J), at(X), 0): raise np.linalg.LinAlgError
    return X


def solve_real(A, f):
    A, x = np.ascontiguousarray(A, float), np.array(f, float)
    if LIB.solution(len(x), at(A), at(x), 0): raise np.linalg.LinAlgError
    return x


def rounded(ts, c):
    """coefficients in double precision -> whole numbers in units 2^-64, (real part, imaginary part)"""
    o = {}, {}
    for t, z in zip(ts, c):
        for k, x in ((0, z.real), (1, z.imag)):
            w = int(round(x * 2 ** 64))
            if w: o[k][t] = w
    return o


def rounded80(ts, c):
    o = {}, {}; s = LD(2) ** 64
    for t, z in zip(ts, c):
        for k, x in ((0, z.real), (1, z.imag)):
            w = int(np.rint(x * s))
            if w: o[k][t] = w
    return o


def powers(x):
    """the powers 0 to 8 of the nodes in 80 bits: whole numbers of 64 bits times powers of two out of powers.json, because C libraries round them differently"""
    T = json.load(open(HERE + '/powers.json')); one = lambda v, n: LD(1) if n == 0 else LD(0) if v == 0 else (-1 if v < 0 and n & 1 else 1) * np.ldexp(LD(T[repr(abs(v))][n - 1][0] >> 32) * LD(2) ** 32 + LD(T[repr(abs(v))][n - 1][0] & 0xffffffff), T[repr(abs(v))][n - 1][1]); return [np.array([one(float(v), n) for v in x], LD) for n in range(9)]


class Kernel:
    """the equations of one chart (class and patch) with the orders DC, DY of centres and inverse and the orders LR, LM of the two halves of the test"""
    def __init__(s, chart, DC, DY, LR, LM, form):
        q = CHART[chart]; s.N = N = q['N']; s.body = [tuple(t) for t in q['body']]; s.out = q['out']; s.DC, s.DY, s.LR, s.LM = DC, DY, LR, LM; piece = PIECE[form]
        # the program with the unknowns written as centre plus deviation
        move = lambda r: (2 * N + 3 + r if r < N else r - N) if r < N + 3 else 3 * N + 3 + r - (N + 3); shift = lambda t: t if t[0] in ('cst', 'cstD') else (t[0], move(t[1]), move(t[2])) if t[0] in ('add', 'sub', 'mul') else (t[0], move(t[1])) + tuple(t[2:])
        P = [('var', i) for i in range(2 * N + 3)] + [('add', 3 + j, N + 3 + j) for j in range(N)] + [shift(t) for t in s.body]; col = [(t[1], 0, 0, 0) if t[0] in ('var', 'neg') else (0, 0, t[1], t[2]) if t[0] == 'cst' else (t[3], 0, t[1], t[2]) if t[0] == 'cstD' else (t[1], 0, t[2], t[3]) if t[0] == 'kmul' else (t[1], t[2], 0, 0) for t in P]
        s.np = len(P); s.cop, s.ca, s.cb, s.ckr, s.cki, s.cout = i32([CODE[t[0]] for t in P]), i32([c[0] for c in col]), i32([c[1] for c in col]), i64([c[2] for c in col]), i64([c[3] for c in col]), i32([move(r) for r in s.out])
        s.msC, s.msY, s.tsC, s.tsY = monomials_of_the_fit(DC), monomials_of_the_fit(DY), monomials(DC), monomials(DY); s.U27 = np.array([[u, v, w] for u in (-.9, 0, .9) for v in (-.9, 0, .9) for w in (-.9, 0, .9)])
        M = lambda n, *a: Real(matrix(n, form), *a); s.U, s.Q, s.P27, s.PC, s.PY = matrix('U_%d' % DC, form), M('Q_%d' % DC), M('P27'), M('PC_%d' % DC, piece), M('PY_%d_%d' % (DC, DY), piece); s.equations()

    def equations(s):
        """what follows from constants alone is worked out here, the rest in c/equations.c"""
        op, a, b, k, c = [], [], [], [], []
        for t in [('var', i) for i in range(s.N + 3)] + s.body:
            o = t[0]; x = c[t[1]] if o not in ('var', 'cst', 'cstD') else None; y = c[t[2]] if o in ('add', 'sub', 'mul') else None; w = None
            if o == 'cst': w = complex(t[1], t[2])
            elif o == 'cstD': w = complex(t[1], t[2]) / 2.0 ** t[3]
            elif o == 'neg' and x is not None: w = -x
            elif o == 'kmul' and x is not None: w = complex(t[2], t[3]) * x
            elif x is not None and y is not None: w = x + y if o == 'add' else x - y if o == 'sub' else x * y
            c.append(w); op.append(CODE[o] if w is None else 1); a.append(t[1] if w is None else 0); b.append(t[2] if w is None and o in ('add', 'sub', 'mul') else 0); k.append(complex(t[2], t[3]) if w is None and o == 'kmul' else w or 0j)
        s.eq = [np.array(v, np.intc) for v in (op, a, b)] + [np.array(k, complex), np.array(s.out, np.intc)]

    def values(s, X, P):
        """the equations and their derivatives at many points"""
        X, P = np.ascontiguousarray(X, complex), np.ascontiguousarray(P, complex); B, N = len(X), s.N; F, J = np.empty((B, N), complex), np.empty((B, N, N), complex); op, a, b, k, out = s.eq
        if LIB.equations(len(op), at(op), at(a), at(b), at(k), N, ctypes.c_long(B), at(X), at(P), at(out), at(F), at(J)): raise MemoryError
        return F, J

    def newton(s, X, P, its=30, tol=1e-15):
        X = X.copy()
        for _ in range(its):
            f, J = s.values(X, P); d = solve(J, f); X = X - d
            if np.all(np.max(np.abs(d), 1) <= tol * np.maximum(1., np.max(np.abs(X), 1))): break
            if not np.all(np.isfinite(X)): break
        f, J = s.values(X, P); return X, np.max(np.abs(f), 1), J

    def sharp(s, p0, H, Z, Ys):
        """centres in 80 bits: two more Newton steps at the nodes, two refinements of the fit"""
        if not hasattr(s, 'U80'): s.U80 = s.U.astype(LD); P = [powers(s.U[:, b]) for b in range(3)]; s.V80 = np.stack([P[0][m[0]] * P[1][m[1]] * P[2][m[2]] for m in s.msC], 1); s.P80 = s.PC.A.astype(LD)
        q = LD(2) ** 64; P = [LD(int(round(float(p0[b]) * 2. ** 64))) / q + LD(int(round(float(H[b]) * 2. ** 64))) / q * s.U80[:, b] for b in range(3)]; X = Z.astype(CL); Y = Ys.astype(CL)
        for _ in range(2): X = X - s.step80(X, P, Y)
        if not np.all(np.isfinite(X.astype(complex))) or np.max(np.abs(X - Z)) > 1e-8: raise ArithmeticError('80 bits')
        c = s.P80 @ X
        for _ in range(2): c = c + s.P80 @ (X - s.V80 @ c)
        return c

    def taylor(s, p0, H, Z):
        """centres in 80 bits: the solution followed to the torus with the radii of the box, its Fourier coefficients; None if it does not come out well"""
        N, m, q = s.N, 13, LD(2) ** 64
        if not ROOTS: ROOTS.update(json.load(open(HERE + '/roots.json'))); f = lambda p: LD(0) if p[0] == 0 else (-1 if p[0] < 0 else 1) * np.ldexp(LD(abs(p[0]) >> 32) * LD(2) ** 32 + LD(abs(p[0]) & 0xffffffff), p[1]); w = [np.array([f(z[0]) + 1j * f(z[1]) for z in p], CL) for p in ROOTS['long']]; ix = np.indices((m, m, m)).reshape(3, -1); u = np.array([complex(float.fromhex(a), float.fromhex(b)) for a, b in ROOTS['double']]); ROOTS['T'] = np.stack([u[ix[b]] for b in range(3)], 1); ROOTS['T80'] = [w[1][ix[b]] for b in range(3)]; ROOTS['M'] = np.conj(np.stack([w[a][ix[0]] * w[b][ix[1]] * w[c][ix[2]] for a, b, c in s.msC], 1)).T
        X = (s.PC @ Z)[:1] + 0 * ROOTS['T'][:, :1]; q0, h = np.array(p0, float), np.array(H, float)
        for r in (.34, .67, 1.):
            X, res, J = s.newton(X, q0 + h * (r * ROOTS['T']), 14, 1e-14)
            if not np.all(np.isfinite(X)) or np.max(res) > 1e-7 * max(1., np.max(np.abs(X))): return None
        P = [LD(int(round(float(p0[b]) * 2. ** 64))) / q + LD(int(round(float(H[b]) * 2. ** 64))) / q * ROOTS['T80'][b] for b in range(3)]; x = X.astype(CL); Y = inverse(J).astype(CL)
        for _ in range(2): x = x - s.step80(x, P, Y)
        return ROOTS['M'] @ x / LD(m) ** 3

    def step80(s, X, P, Y):
        v = [X[:, j] for j in range(s.N)] + [a.astype(CL) for a in P]
        for t in s.body: o = t[0]; v.append(CL(complex(t[1], t[2])) if o == 'cst' else CL(complex(t[1], t[2])) / LD(2) ** t[3] if o == 'cstD' else v[t[1]] + v[t[2]] if o == 'add' else v[t[1]] - v[t[2]] if o == 'sub' else v[t[1]] * v[t[2]] if o == 'mul' else -v[t[1]] if o == 'neg' else CL(complex(t[2], t[3])) * v[t[1]])
        f = [v[r] + 0 * X[:, 0] for r in s.out]; d = 0 * X
        for j in range(s.N): d = d + Y[:, :, j] * f[j][:, None]
        return d

    def test(s, name, D, d, n, *rad):
        o = ctypes.create_string_buffer(16 * n); r = getattr(LIB, name)(D, s.N, s.np, s.cop, s.ca, s.cb, s.ckr, s.cki, s.cout, d[0], d[1], s.DC, d[2], s.DY, *rad, ctypes.c_void_p(MEM), ctypes.c_size_t(CAP), o)
        if r: raise ArithmeticError('range of the test')
        return from128(o, n)

    def certificate(s, box, x0, way):
        """dictionary with the packed centres and inverse and both radii"""
        N = s.N; p0, H = [box[2 * i] / 2. ** 64 for i in range(3)], [box[2 * i + 1] / 2. ** 64 for i in range(3)]; q0, h = np.array(p0, float), np.array(H, float); x, r, _ = s.newton(np.asarray(x0, complex)[None], q0[None])
        if not r[0] < 1e-9: raise ArithmeticError('centre')
        Z = np.tile(x[0], (27, 1))
        for t in (.5, 1.): Z, r, _ = s.newton(Z, q0 + h * t * s.U27, 12, 1e-12)
        if not np.all(np.isfinite(Z)) or np.max(r) > 1e-6: raise ArithmeticError('nodes')
        Z, r, J = s.newton(s.Q @ (s.P27 @ Z), q0 + h * s.U, 8, 1e-14); Ys = inverse(J); C = rounded if way == 'D' else rounded80; c = s.taylor(p0, H, Z) if way == 'T' else None; c = c if c is not None else s.PC @ Z if way == 'D' else s.sharp(p0, H, Z, Ys); y = s.PY @ Ys.reshape(len(Z), N * N); cen = [C(s.msC, c[:, l]) for l in range(N)]; inv = [[rounded(s.msY, y[:, a * N + j]) for j in range(N)] for a in range(N)]
        # one call of the test for the residual rows, then a few for the slopes until the radii hold
        n = len(s.tsC); e = []
        for b in range(3): m = {(0, 0, 0): box[2 * b], tuple(int(i == b) for i in range(3)): box[2 * b + 1]}; e += [m.get(t, 0) for t in s.tsC] + [0] * n
        e += [0] * (2 * n * N)
        for l in range(N): e += [cen[l][k].get(t, 0) for k in (0, 1) for t in s.tsC]
        d = i32([1] * 3 + [0] * N + [1] * N), whole128(e), whole128([inv[a][j][k].get(t, 0) for a in range(N) for j in range(N) for k in (0, 1) for t in s.tsY]); A = s.test('pk2_A', s.LR, d, N); Af = np.array([a / 2.0 ** 64 for a in A] * 2); best = None
        for f in (1.3, 1.7):
            rad = 1.2 * f * Af + 1e-18
            for _ in range(5):
                R = [max(1, int(np.ceil(v * 2.0 ** 64)) + 1) for v in rad]; B = s.test('pk2_B', s.LM, d, N * N, whole128([R[l] + R[N + l] for l in range(N)])); w = 0.; ok = True; inner = []
                for a in range(2 * N): l = (A[a % N] << 64) + sum(B[(a % N) * N + b % N] * R[b] for b in range(2 * N)); g = R[a] << 64; ok &= l < g; w = max(w, l / g); inner.append(-(-l >> 64))
                Bf = np.array([b / 2.0 ** 64 for b in B]).reshape(N, N); Bf = np.block([[Bf, Bf], [Bf, Bf]])
                if best is None or w < best[0]: best = w, ok, R, inner
                if ok or not np.max(np.abs(np.linalg.eigvals(Bf))) < 1: break
                rad = f * solve_real(np.eye(2 * N) - Bf, Af)
            if best[1]: break
        if not best[1]: raise ArithmeticError('no radii')
        return dict(cen=[[stream(s.tsC, v[k]) for k in (0, 1)] for v in cen], inv=[[[stream(s.tsY, v[k]) for k in (0, 1)] for v in r] for r in inv], out=best[2], inner=best[3])


KEEP = {}


def kernel(*a):
    if a not in KEEP: KEEP[a] = Kernel(*a)
    return KEEP[a]


def tubes(text, short, names):
    """the numbers of the finished tubes `names` out of the text of their bundle; the bundle gives them itself or refers to its short form"""
    T = short() if re.search(r'def ts6 : [^\n]*:= C7L\.', text) else text; o = {}
    for m in re.finditer(r'^namespace (C7[LT])\.(\S+)\n(.*?)^end \1\.\2$', T, re.M | re.S):
        n, b = m.group(2), m.group(3)
        if n not in names or 'def cenSt' not in b: continue
        def numbers(x): s = re.search(r'^noncomputable def %s : [^\n]*?:= (.*?)(?=\n\n|\n(?:noncomputable )?def |\ntheorem |\nend )' % x, b, re.M | re.S).group(1); assert re.fullmatch(r'(?:nat_lit|0x[0-9a-f]+|[\d\s\[\](),\-])*', s); return eval(s.replace('nat_lit ', ''), {'__builtins__': {}})
        k = re.search(r'rowRinF K(\d+) ', b) or re.search(r'genvR2 K(\d+) ', b); p = numbers('pcs'); o[n] = dict(name=n, chart=n[1:n.index('C', 4)], order=int(k.group(1)), ts=[tuple(x) for x in numbers('ts6')], out=numbers('radN'), cen=[x[0] for x in numbers('cenSt')], box=tuple(v for i in range(3) for v in (p[i][0][1], p[i][1][1])))
    return o


def part(t, box, orders, form, way):
    """certificate of the part `box` of the tube t, with the differences between its centres and those of the tube in the coordinates of the part"""
    N, ts0, root = len(t['cen']), t['ts'], t['box']; u = [(box[2 * i] - root[2 * i]) / root[2 * i + 1] for i in range(3)]; mo = np.array([float(u[0] ** e[0] * u[1] ** e[1] * u[2] ** e[2]) for e in ts0])
    dot = lambda v: LIB.sum_of_products(ctypes.c_long(len(v)), at(v), at(mo)); old = [[fields(c[k], len(ts0)) for k in (0, 1)] for c in t['cen']]; x0 = np.array([complex(*[dot(np.array([v / 2. ** 64 for v in c[k]])) for k in (0, 1)]) for c in old])
    q = kernel(t['chart'], *orders, form).certificate(box, x0, way); ts = monomials(orders[0]); D = max(max(e) for e in ts0); m = []
    for i in range(3): e = (root[2 * i + 1] // box[2 * i + 1]).bit_length() - 1; assert root[2 * i + 1] == box[2 * i + 1] << e and (box[2 * i] - root[2 * i]) % box[2 * i + 1] == 0; m.append(((box[2 * i] - root[2 * i]) // box[2 * i + 1], e))
    kk = D * sum(e for _, e in m); w = 0.; q['off'] = []
    for k in (0, 1):
        for j in range(N):
            o = {}
            for v, e in zip(old[j][k], ts0):
                if not v: continue
                ex = [[(b, math.comb(e[a], b) * m[a][0] ** (e[a] - b) << (m[a][1] * (D - e[a]))) for b in range(e[a] + 1) if m[a][0] or b == e[a]] for a in range(3)]
                for b0, v0 in ex[0]:
                    for b1, v1 in ex[1]:
                        for b2, v2 in ex[2]: o[b0, b1, b2] = o.get((b0, b1, b2), 0) + v * v0 * v1 * v2
            d = [o.get(x, 0) - (v << kk) for x, v in zip(ts, fields(q['cen'][j][k], len(ts)))]; r, r0 = q['inner'][N * k + j], t['out'][N * k + j]; w = max(w, (r + sum(map(abs, d)) / 2. ** kk) / r0); assert r <= r0 and sum(map(abs, d)) <= (r0 - r) << kk; q['off'].append(d)
    q.update(ratio=w, move=m, D=D, box=box, orders=orders, ts=ts, tube=t); return q


ig = lambda v: '(%d)' % v if v < 0 else '%d' % v
sg = lambda v: '.negSucc (nat_lit %d)' % (-v - 1) if v < 0 else '.ofNat (nat_lit %d)' % v


def pair_block(q, i):
    """the first nine lines of part i of a box with two solutions close to each other"""
    t = q['tube']; n = t['name']; N = len(t['cen']); DC, DY, LR, LM = q['orders']; K, M = 'K%d' % LR, 'K%d' % LM; ch = t['chart']; bx = ' '.join(map(ig, q['box'])); pr = lambda s: '(nat_lit 0x%x, nat_lit 0x%x)' % tuple(s); mt = '((%s, %d), (%s, %d), (%s, %d))' % tuple(v for a in q['move'] for v in (ig(a[0]), a[1])); rows = lambda L: '[%s]' % ',\n  '.join(L)
    return '\n'.join(['/-- part %d of the box: own certificate, centre degree %d, kits %s / %s; its small ball / old outer ball at most %.3f -/' % (i, DC, K, M, q['ratio']), 'def b%d : Box := ⟨%s⟩' % (i, ', '.join(map(ig, q['box']))), 'def ra%d : List ℕ := [%s]' % (i, ', '.join(map(str, q['out']))), 'def ri%d : List ℕ := [%s]' % (i, ', '.join(map(str, q['inner']))),
        'noncomputable def ce%d : List (List (ℕ × ℕ)) := %s' % (i, rows('[%s]' % pr(c) for c in q['cen'])), 'noncomputable def ys%d : List (List (List (ℕ × ℕ))) := %s' % (i, rows('[%s]' % ', '.join('[%s]' % pr(c) for c in r) for r in q['inv'])), 'noncomputable def dl%d : List (List ℤ) := %s' % (i, rows('[%s]' % ', '.join(map(sg, d)) for d in q['off'])),
        'theorem ok%d : PKL.Fast.rowRinF %s %s 10 6 96 ts%d tsY%d (HE2EQ.TubeSub.stdPcs %s) (HE2EQ.TubeSub.emptyPar %d) [] ce%d ys%d ra%d ri%d %d C7L.Cse%s.prog2 C7L.Cse%s.out2 = true := by decide +kernel' % (i, K, M, DC, DY, bx, N, i, i, i, i, N, ch, ch),
        'theorem cu%d : cutN %d %s K%d %s %s %d 96 C7T.%s.ts6 C7T.%s.cenSt C7T.%s.radN 96 ts%d ce%d ri%d dl%d = true := by decide +kernel' % (i, N, K, t['order'], K, mt, q['D'], n, n, n, DC, i, i, i)])


def block(q, i):
    """the lines of part i"""
    t = q['tube']; n = t['name']; N = len(t['cen']); DC, DY, LR, LM = q['orders']; K, M = 'K%d' % LR, 'K%d' % LM; X = 'C7E.t' + n[1:]; ch = t['chart']; bx = ' '.join(map(ig, q['box'])); pr = lambda s: '(nat_lit 0x%x, nat_lit 0x%x)' % tuple(s); mt = '((%s, %d), (%s, %d), (%s, %d))' % tuple(v for a in q['move'] for v in (ig(a[0]), a[1])); rows = lambda L: '[%s]' % ',\n  '.join(L)
    return '\n'.join(['/-- part %d of the box: centre degree %d, kits %s / %s; its small ball / old outer ball at most %.3f -/' % (i, DC, K, M, q['ratio']), 'def b%d : Box := ⟨%s⟩' % (i, ', '.join(map(ig, q['box']))), 'def ra%d : List ℕ := [%s]' % (i, ', '.join(map(str, q['out']))), 'def ri%d : List ℕ := [%s]' % (i, ', '.join(map(str, q['inner']))),
        'noncomputable def ce%d : List (List (ℕ × ℕ)) := %s' % (i, rows('[%s]' % pr(c) for c in q['cen'])), 'noncomputable def ys%d : List (List (List (ℕ × ℕ))) := %s' % (i, rows('[%s]' % ', '.join('[%s]' % pr(c) for c in r) for r in q['inv'])), 'noncomputable def dl%d : List (List ℤ) := %s' % (i, rows('[%s]' % ', '.join(map(sg, d)) for d in q['off'])),
        'theorem ok%d : PKL.Fast.rowRinF %s %s 10 6 96 ts%d tsY%d (HE2EQ.TubeSub.stdPcs %s) (HE2EQ.TubeSub.emptyPar %d) [] ce%d ys%d ra%d ri%d %d C7L.Cse%s.prog2 C7L.Cse%s.out2 = true := by decide +kernel' % (i, K, M, DC, DY, bx, N, i, i, i, i, N, ch, ch),
        'theorem cu%d : cutN %d %s K%d %s %s %d 96 C7T.%s.ts6 C7T.%s.cenSt C7T.%s.radN 96 ts%d ce%d ri%d dl%d = true := by decide +kernel' % (i, N, K, t['order'], K, mt, q['D'], n, n, n, DC, i, i, i),
        'noncomputable def E%d : EncP %s b%d := mkPart %s b%d %s_lok %s_lok %s_lok rfl rfl rfl PKL.Fast.kitF_%s PKL.Fast.kitF_%s ts%d tsY%d hts%d_%d ce%d ys%d ra%d ri%d C7L.Cse%s.cse PK2.StdPcsV1.mem_%s PK2.Ch%sV1.hwf PK2.Ch%sV1.hout C7T.%s.prog_ok C7T.%s.out_len rfl ok%d' % (i, X, i, X, i, K, M, K, K, M, DC, DY, LR, DC, i, i, i, i, ch, K, ch, ch, n, n, i),
        "  (fun q y y' h1 h2 h3 h4 j hj => by obtain ⟨y0, -, -, hu, -⟩ := C7T.%s.tube q; rw [hu y' h3 h4 j hj, hu y h1 h2 j hj]) (m := %s) (by decide +kernel) hT cu%d" % (n, mt, i), ''])
