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
"""One solution of a chart over a small box of three parameters, certified with whole numbers.

A chart is a system of N complex equations in N unknowns that depend on three real parameters p, given as a straight-line program (body, outB).
On the box p = p0 + H u, |u_b| <= 1, the solution is approximated by polynomials in u: a centre (degree DC) for every unknown and an
approximate inverse Y (degree DY) of the matrix of derivatives. Both are fitted at Chebyshev nodes and rounded to multiples of 2^-64.
Then the test of a contraction is done with exact whole-number arithmetic (row_test.c), and the radii are chosen so that it holds.
Lean checks the same numbers again, so nothing here has to be trusted.

THE LAST DIGITS of the fits depended on the processor on which a file was first written. Everything that is not the same on every machine
is therefore written out here in a fixed order: the constant matrices of the fits are tables (data/fits.txt.xz, one for each form of the last
digits), the length of the blocks in which two long products are added up is given, and the linear systems are solved step by step
(numbers.c) in the order of a library for processors with AVX-512 (forms a, b, A) or without (c, d, C). So any machine with a fused
multiply-add (processors since about 2013) and any version of numpy gives the same numbers."""
import ctypes, lzma, os, sys
import numpy as np
sys.set_int_max_str_digits(0); np.seterr(all='ignore')
S = 64                                                                   # scale 2^-64 of all numbers
BLOCK = dict(a=256, b=128, c=192, d=192, A=128, C=192)                   # form of the last digits -> block length
ORDER = dict(a=0, b=0, A=0, c=1, d=1, C=1)                               # form -> order of the steps in numbers.c
RADII = {'1.3+': ((1.3, 1.7, 1.15, 2.2), 8), '1.3': ((1.3, 1.7), 5), '2.0': ((2.0,), 8)}      # growth factors of the radii, rounds
OPC = dict(var=0, cst=1, add=2, sub=3, mul=4, neg=5, kmul=6, pow=7, cstD=8)


def monos(D): return [(d - i, i - j, j) for d in range(D + 1) for i in range(d + 1) for j in range(i + 1)]          # order in the Lean text
def monos_fit(D): return [(a, b, g - a - b) for g in range(D + 1) for a in range(g + 1) for b in range(g - a + 1)]  # order of the columns of the fits
def whole(v): return int(round(v * 2 ** S))


def stream(v):
    """a list of whole numbers as one natural number: fields of 96 bits, the sign in the lowest bit"""
    return int.from_bytes(b''.join([(2 * -a + 1 if a < 0 else 2 * a).to_bytes(12, 'little') for a in v]), 'little')


def program(N, body, outB):
    """the program of the test in Lean (buildProg1): parameters, centres and deviations as inputs, then the chart at centre + deviation"""
    inp = lambda a: 2 * N + 3 + a if a < N else a - N
    rm = lambda r: inp(r) if r < N + 3 else 3 * N + 3 + (r - N - 3)
    def move(t):
        o = t[0]
        return t if o in ('var', 'cst', 'cstD') else (o, rm(t[1]), rm(t[2])) if o in ('add', 'sub', 'mul') else ('neg', rm(t[1])) if o == 'neg' else (o, rm(t[1])) + tuple(t[2:])
    return [('var', i) for i in range(2 * N + 3)] + [('add', 3 + j, N + 3 + j) for j in range(N)] + [move(t) for t in body], [rm(o) for o in outB]


i32 = lambda a: (ctypes.c_int * len(a))(*a)
i64 = lambda a: (ctypes.c_int64 * len(a))(*a)
as_bytes = lambda v: b''.join([int(a).to_bytes(16, 'little', signed=True) for a in v])
from16 = lambda b, n: [int.from_bytes(b.raw[16 * i:16 * i + 16], 'little') for i in range(n)]
ptr = lambda x: ctypes.c_void_p(x.ctypes.data)


class Libs:
    """the two small C programs"""
    def __init__(s, folder):
        s.nu, s.rt = (ctypes.CDLL(os.path.join(folder, n + '.so')) for n in ('numbers', 'row_test'))
        s.rt.pk2_mem.restype = ctypes.c_void_p; s.rt.pk2_mem.argtypes = [ctypes.c_size_t]; s.cap = 1 << 30; s.mem = s.rt.pk2_mem(s.cap)


class Fit:
    """a constant matrix of a fit; the product with a complex matrix is added up in blocks of fixed length"""
    def __init__(s, A, block, libs):
        s.A = np.ascontiguousarray(A, float); s.m, s.k = s.A.shape; c = [0]
        while c[-1] < s.k: m = s.k - c[-1]; c.append(c[-1] + (block if m >= 2 * block else (m // 2 + 3) // 4 * 4 if m > block else m))
        s.nc, s.cut, s.libs = len(c), i32(c), libs
    def times(s, B):
        B = np.ascontiguousarray(B, complex); C = np.empty((s.m, B.shape[1]), complex); s.libs.nu.product(s.m, s.k, B.shape[1], ptr(s.A), ptr(B), s.nc, s.cut, ptr(C)); return C


class Chart:
    """a chart, the degrees (DC, DY, LR, LM) of centre, inverse, residual and slopes, and a form of the last digits"""
    def __init__(s, eq, degrees, form, table, libs):
        s.N = N = eq['N']; s.body, s.outB = [tuple(t) for t in eq['body']], list(eq['outB']); s.DC, s.DY, s.LR, s.LM = degrees; s.libs = libs
        s.msC, s.msY, s.ts6, s.tsY = monos_fit(s.DC), monos_fit(s.DY), monos(s.DC), monos(s.DY); s.oC, s.oY = [s.msC.index(m) for m in s.ts6], [s.msY.index(m) for m in s.tsY]
        s.order = ORDER[form]; s.U = table['U_%d' % s.DC]; s.Q, s.P27 = Fit(table['Q_%d' % s.DC], 1 << 20, libs), Fit(table['P27'], 1 << 20, libs); s.PC, s.PY = Fit(table['PC_%d' % s.DC], BLOCK[form], libs), Fit(table['PY_%d_%d' % (s.DC, s.DY)], BLOCK[form], libs)
        s.U27 = np.array([[u, v, w] for u in (-.9, 0, .9) for v in (-.9, 0, .9) for w in (-.9, 0, .9)])
        s.prog, s.out = program(N, s.body, s.outB); a, b, kr, ki = [], [], [], []
        for t in s.prog:
            o = t[0]; q = (t[1], 0, 0, 0) if o in ('var', 'neg') else (0, 0, t[1], t[2]) if o == 'cst' else (t[3], 0, t[1], t[2]) if o == 'cstD' else (t[1], 0, t[2], t[3]) if o == 'kmul' else (t[1], t[2], 0, 0)
            a.append(q[0]); b.append(q[1]); kr.append(q[2]); ki.append(q[3])
        s.test_args = (len(s.prog), i32([OPC[t[0]] for t in s.prog]), i32(a), i32(b), i64(kr), i64(ki), i32(s.out)); s.eq_args = s._equations()

    def _equations(s):
        """the chart as arrays for numbers.c; what does not depend on the inputs is computed here once"""
        N, C, op, a, b, kr, ki = s.N, {}, [], [], [], [], []; OP = dict(var=0, add=2, sub=3, mul=4, neg=5, kmul=6)
        for i, t in enumerate([('var', i) for i in range(N + 3)] + s.body):
            o = t[0]; c = None
            if o == 'cst': c = complex(t[1], t[2])
            elif o == 'cstD': c = complex(t[1], t[2]) / 2.0 ** t[3]
            elif o in ('add', 'sub', 'mul') and t[1] in C and t[2] in C: c = C[t[1]] + C[t[2]] if o == 'add' else C[t[1]] - C[t[2]] if o == 'sub' else C[t[1]] * C[t[2]]
            elif o == 'neg' and t[1] in C: c = -C[t[1]]
            elif o == 'kmul' and t[1] in C: c = complex(t[2], t[3]) * C[t[1]]
            if c is not None: C[i] = c; op.append(1); a.append(0); b.append(0); kr.append(c.real); ki.append(c.imag); continue
            two = o in ('add', 'sub', 'mul'); op.append(OP[o]); a.append(t[1]); b.append(t[2] if two else 0); kr.append(float(t[2]) if o == 'kmul' else 0.); ki.append(float(t[3]) if o == 'kmul' else 0.)
        n = len(op); D = lambda x: (ctypes.c_double * n)(*x); return n, i32(op), i32(a), i32(b), D(kr), D(ki), N

    def values(s, X, P):
        """values of the N equations and their derivatives in the unknowns at the points X (rows) with parameters P"""
        B, N = X.shape[0], s.N; X = np.ascontiguousarray(X, complex); P = np.ascontiguousarray(P, float); f = np.empty((B, N), complex); J = np.empty((B, N, N), complex)
        assert s.libs.nu.values(*s.eq_args, B, ptr(X), ptr(P), i32(s.outB), ptr(f), ptr(J)) == 0; return f, J

    def newton(s, X, P, rounds=30, tol=1e-15):
        """Newton's method at all points at once until the last step is small everywhere: points, largest values of the equations, derivatives"""
        X = np.array(X, complex); P = np.ascontiguousarray(P, float); B, N = X.shape; r = np.empty(B); J = np.empty((B, N, N), complex)
        assert s.libs.nu.newton(*s.eq_args, B, ptr(X), ptr(P), i32(s.outB), rounds, ctypes.c_double(tol), ptr(r), ptr(J), s.order) < 2; return X, r, J

    def zero(s, p, x):
        x, r, _ = s.newton(np.asarray(x, complex)[None], np.array([p], float), 30); return x[0], float(r[0])

    def direction(s, Z, P):
        """derivative of the solution in the three parameters at the points (Z, P)"""
        f, J = s.values(Z, P); out = []
        for b in range(3):
            h = 1e-6 * np.maximum(1e-3, np.abs(P[:, b])); a, c = P.copy(), P.copy(); a[:, b] += h; c[:, b] -= h
            v = np.ascontiguousarray(-((s.values(Z, a)[0] - s.values(Z, c)[0]) / (2 * h)[:, None])); assert s.libs.nu.solutions(len(Z), s.N, ptr(J), ptr(v), s.order) == 0; out.append(v)
        return np.stack(out, 2)

    def last(s, Z, p0, H):
        """solutions at all nodes, started from the quadratic polynomial through 27 of them"""
        Z0 = s.Q.times(s.P27.times(Z)); return Z0, s.newton(Z0, p0 + H * s.U, 8, 1e-14)

    def nodes(s, way, p0, H, x0):
        """solutions at the nodes of the box; three ways to walk there from the centre were in use"""
        p0, H = np.array(p0, float), np.array(H, float)
        if way == 'v2':
            Z = np.tile(x0, (27, 1))
            for t in (.5, 1.): Z, r, _ = s.newton(Z, p0 + H * t * s.U27, 12, 1e-12)
            if not np.all(np.isfinite(Z)) or np.max(r) > 1e-6: return None
            return s.last(Z, p0, H)[1]
        if way == 'v2w':
            for n in (2, 8):
                Z = np.tile(x0, (27, 1)); bad = False
                for k in range(1, n + 1):
                    try: Zn, r, _ = s.newton(Z, p0 + H * (k / n) * s.U27, 12, 1e-12)
                    except np.linalg.LinAlgError: bad = True; break
                    if not np.all(np.isfinite(Zn)) or np.max(r) > 1e-6: bad = True; break
                    Z = Zn
                if bad: continue
                try: Z0, A = s.last(Z, p0, H)
                except np.linalg.LinAlgError: continue
                if not np.all(np.isfinite(A[0])) or np.max(A[1]) > 1e-6 * max(1., np.max(np.abs(A[0]))): continue
                e, m = np.max(np.abs(A[0] - Z0)), np.max(np.abs(Z0 - x0))
                if n == 8 or e <= .1 * m + 1e-9: return A
            return None
        last = None
        for n in (1, 4, 16):
            Z = np.tile(np.asarray(x0, complex), (27, 1)); bad = False
            try:
                for k in range(n):
                    P = p0 + H * (k / n) * s.U27; G = Z + np.einsum('ijk,ik->ij', s.direction(Z, P), H * s.U27 / n); Zn, r, _ = s.newton(G, p0 + H * ((k + 1) / n) * s.U27, 10, 1e-12)
                    if not np.all(np.isfinite(Zn)) or np.max(r) > 1e-6 or np.max(np.abs(Zn - G)) > .5 * np.max(np.abs(G - Z)) + 1e-9: bad = True; break
                    Z = Zn
                if bad: continue
                Z0, A = s.last(Z, p0, H)
            except np.linalg.LinAlgError: continue
            if not np.all(np.isfinite(A[0])) or np.max(A[1]) > 1e-6 * max(1., np.max(np.abs(A[0]))): continue
            e, m = np.max(np.abs(A[0] - Z0)), np.max(np.abs(Z0 - x0)); last = A
            if e <= .05 * m + 1e-9: return A
        return last

    def norm_a(s, d):
        o = ctypes.create_string_buffer(16 * s.N); rc = s.libs.rt.pk2_A(s.LR, s.N, *s.test_args, d[0], d[1], s.DC, d[2], s.DY, ctypes.c_void_p(s.libs.mem), ctypes.c_size_t(s.libs.cap), o); return from16(o, s.N) if rc == 0 else None

    def norm_b(s, d, rad):
        N = s.N; o = ctypes.create_string_buffer(16 * N * N); r = as_bytes([rad[l] + rad[N + l] for l in range(N)])
        rc = s.libs.rt.pk2_B(s.LM, N, *s.test_args, d[0], d[1], s.DC, d[2], s.DY, r, ctypes.c_void_p(s.libs.mem), ctypes.c_size_t(s.libs.cap), o); return from16(o, N * N) if rc == 0 else None

    def holds(s, A, B, rad):
        """the test in whole numbers: A + B rad < rad in every row; the inner radii are the left sides"""
        N = s.N; w = 0.; ok = all(r > 0 for r in rad); rin = []
        for a in range(2 * N):
            lhs = (A[a % N] << S) + sum(B[(a % N) * N + b % N] * rad[b] for b in range(2 * N)); rhs = rad[a] << S; ok &= lhs < rhs; w = max(w, lhs / rhs if rhs else 9e9); rin.append(-(-lhs >> S))
        return ok, w, rin

    def approximation(s, p0, H, x, way):
        """centre and inverse of a cell as whole numbers at 2^-64 in the order of the Lean text, or None; p0 centre and H half widths of the box, x start state"""
        N = s.N; x0, r0 = s.zero(p0, x)
        if not r0 < 1e-9: return None
        nd = s.nodes(way, p0, H, x0)
        if nd is None or not np.all(np.isfinite(nd[0])) or np.max(nd[1]) > 1e-6 * max(1., np.max(np.abs(nd[0]))): return None
        Z, _, J = nd; J = np.ascontiguousarray(J); Ys = np.empty_like(J); assert s.libs.nu.inverse(len(J), N, ptr(J), ptr(Ys), s.order) == 0; sc = s.PC.times(Z)[s.oC]; sy = s.PY.times(Ys.reshape(len(Z), N * N))[s.oY]
        lists = lambda M: [[[int(v) for v in part] for part in pair] for pair in np.stack([np.rint(M.real * 2.0 ** S), np.rint(M.imag * 2.0 ** S)]).transpose(2, 0, 1).tolist()]
        return lists(sc), lists(sy)                                          # [unknown][real, imaginary][monomial] and [row * N + column][real, imaginary][monomial]

    def finish(s, p0, H, cen, Y, radii):
        """radii of the tube and the numbers of a cell in the words of the Lean text, or None. radii: a list = these radii (2 N numbers, or 4 N with the inner ones); (growth, factor) = found here by growing until the test holds, then multiplied by the factor when the test still holds"""
        N = s.N; par = [[((0, 0, 0), whole(p0[b])), (tuple(1 if i == b else 0 for i in range(3)), whole(H[b]))] for b in range(3)]; par = [sorted((k, v) for k, v in q if v) for q in par]; n6 = len(s.ts6); ec = []
        for q in par: q = dict(q); ec += [q.get(t, 0) for t in s.ts6] + [0] * n6
        ec += [0] * (2 * n6 * N)
        for l in range(N): ec += cen[l][0] + cen[l][1]
        y = []
        for q in Y: y += q[0] + q[1]
        d = i32([1] * 3 + [0] * N + [1] * N), as_bytes(ec), as_bytes(y); A = s.norm_a(d)
        if A is None: return None
        if isinstance(radii, list):
            radN = radii[:2 * N]; B = s.norm_b(d, radN); ok, w, rin = s.holds(A, B, radN) if B else (False, 0, 0)
            if not ok: return None
            rin = radii[2 * N:] or rin
        else:
            growth, factor = radii; facs, rounds = RADII[growth]; Af = np.array([a / 2.0 ** S for a in A] * 2); best = None
            for f in facs:
                rad = 1.2 * f * Af + 1e-18
                for _ in range(rounds):
                    radN = [max(1, int(np.ceil(r * 2.0 ** S)) + 1) for r in rad]; B = s.norm_b(d, radN)
                    if B is None: break
                    ok, w, rin = s.holds(A, B, radN); Bf = np.array([b / 2.0 ** S for b in B]).reshape(N, N); Bf = np.block([[Bf, Bf], [Bf, Bf]])
                    if best is None or w < best[0]: best = (w, ok, radN, rin)
                    if ok or not np.max(np.abs(np.linalg.eigvals(Bf))) < 1: break
                    M = np.ascontiguousarray(np.eye(2 * N) - Bf); v = Af.copy(); assert s.libs.nu.solution(2 * N, ptr(M), ptr(v), s.order) == 0; rad = f * v
                if best and best[1]: break
            if best is None or not best[1]: return None
            w, ok, radN, rin = best
            if factor != 1:
                R = [int(np.ceil(factor * q)) for q in radN]; B = s.norm_b(d, R); ok3, w3, rin3 = s.holds(A, B, R) if B else (False, 0, 0)
                if ok3: w, radN, rin = w3, R, rin3
        return dict(N=N, DC=s.DC, DY=s.DY, LR=s.LR, LM=s.LM, rad=radN, rin=rin, par=par, cen=[[stream(v) for v in q] for q in cen], Y=[[[stream(v) for v in Y[a * N + j]] for j in range(N)] for a in range(N)], worst=repr(float(w)))

    def cell(s, p0, H, x, way, radii):
        a = s.approximation(p0, H, x, way); return None if a is None else s.finish(p0, H, *a, radii)


def tables(fits):
    """form -> name -> matrix. A line of the file: name, rows, columns, form and the numbers: for form a the doubles in hexadecimal digits, for the others the differences to form a in units of the last place, or `is` and the form that is the same"""
    M = {}
    with lzma.open(fits, 'rt') as f:
        for l in f:
            n, r, c, form, w = l.rstrip('\n').split(' ', 4); F = M.setdefault(form, {})
            if form == 'a': F[n] = np.frombuffer(bytes.fromhex(w), '>f8').astype(float).reshape(int(r), int(c))
            elif w.startswith('is '): F[n] = M[w[3:]][n]
            else: F[n] = (M['a'][n].view(np.int64) + np.array(w.split(), np.int64).reshape(int(r), int(c))).view(float)
    return M


class Charts:
    """the charts by name, made when they are needed; equations = the table of the charts, fits = file of the constant matrices"""
    def __init__(s, equations, fits, libs): s.eq, s.libs, s.C, s.T = equations, libs, {}, tables(fits)
    def chart(s, name, degrees, form):
        k = name, tuple(degrees), form
        if k not in s.C:
            if len(s.C) > 40: s.C.clear()
            s.C[k] = Chart(s.eq[name], k[1], form, s.T[form], s.libs)
        return s.C[k]
