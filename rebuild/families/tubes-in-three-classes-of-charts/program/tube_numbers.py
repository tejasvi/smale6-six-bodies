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
"""tube_numbers.py: the certificate of one tube, computed again from its box and a start value.

The equations of a chart have N complex unknowns and three real parameters. A tube is a box of the parameters together with
  centre    N polynomials in the parameters, the approximate solution over the box,
  inverse   N x N polynomials, an approximate inverse of the derivative,
  rad       radii (real and imaginary parts) inside which the equations have exactly one solution for every parameter of the box,
  rin       smaller radii in which this solution lies.
The polynomials are fitted in double precision to the solutions at (DC + 3)^3 Chebyshev nodes, found by Newton's method from ONE start value, and rounded to whole
multiples of 2^-64. The radii come from a test in whole numbers (row_test.c) that Lean's kernel repeats. So a tube is a function of the chart, the box, the degrees
and the start value.

Last digits: the numbers were first computed with a matrix library whose last digits depend on the processor (the order in which a sum is added, which products are
rounded alone). numbers.c does every such step in a fixed order, and data/fit.xz holds the constant matrices of the fit, so every machine with ordinary double
precision gives the same numbers. Needed: Python 3.8 or newer, no packages, and a C compiler."""
import ctypes, hashlib, json, lzma, math, os, struct, subprocess, sys, tempfile

getattr(sys, 'set_int_max_str_digits', lambda n: None)(0)
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), 'data')
S = 64                              # all numbers in the texts are whole multiples of 2^-S
FIELD = 96                          # bits of one coefficient in a packed number
KINDS = {'a': (0, 256), 'b': (0, 128), 'c': (1, 192)}     # kind of digits: form of the linear algebra (0: AVX-512, 1: AVX2), numbers added up in one piece
CHARTS = {}                         # name -> unknowns, body (the equations as a straight-line program), rows


# ---------------------------------------------------------------------------------------------- monomials and packed numbers
def monos(d):
    """monomials in three variables up to degree d, in the order of the texts"""
    return [(k - i, i - j, j) for k in range(d + 1) for i in range(k + 1) for j in range(i + 1)]


def monos_fit(d):
    """the same monomials in the order of the rows of the matrices of the fit"""
    return [(a, b, g - a - b) for g in range(d + 1) for a in range(g + 1) for b in range(g - a + 1)]


def packed(digits):
    """whole numbers as fields of one number, lowest first; a field is 2 |v|, plus 1 for a negative v"""
    cur = 0
    for n, v in enumerate(digits):
        if v:
            cur += (2 * abs(v) + (v < 0)) << (FIELD * n)
    return cur


def whole(v):
    return int(round(v * 2 ** S))


# ---------------------------------------------------------------------------------------------- the certificate of one tube
OPS = dict(var=0, cst=1, add=2, sub=3, mul=4, neg=5, kmul=6, pow=7, cstD=8)
_lib = {}
Doubles = lambda v: (ctypes.c_double * len(v))(*v)
Ints = lambda v: (ctypes.c_int * len(v))(*v)


def library(name):
    """a C program of this folder, compiled at the first call; CELLS_LIB = a folder that holds NAME.so already"""
    if name not in _lib:
        d = os.environ.get('CELLS_LIB') or os.path.join(tempfile.gettempdir(), 'cells_of_tubes_%s' % getattr(os, 'getuid', lambda: 0)())
        so = os.path.join(d, name + '.so')
        if not os.path.exists(so):
            os.makedirs(d, exist_ok=True)
            t = '%s.%d' % (so, os.getpid())
            for own in (['-march=native'], []):                            # the processor's own instructions: speed, not digits
                r = subprocess.run([os.environ.get('CC', 'cc'), '-O3', '-ffp-contract=off'] + own + ['-shared', '-fPIC', '-o', t, os.path.join(HERE, name + '.c'), '-lm'], stderr=subprocess.PIPE)
                if r.returncode == 0: break
            else: sys.exit(r.stderr.decode())
            os.replace(t, so)
        _lib[name] = ctypes.CDLL(so)
    return _lib[name]


def trial():
    """does numbers.c, as this machine's compiler built it, keep the order of the operations?  Small systems of every kind, all numbers of the results against one sum"""
    l, h, a = library('numbers'), hashlib.sha256(), [((k * k * 7919 + 31 * k + 13) % 10007) / 10007 - .5 for k in range(1100)]
    for form in (0, 1):
        for N in (6, 7, 12, 16):
            o = (ctypes.c_double * (2 * N * N))()
            l.inverse(1, N, Doubles(a[:2 * N * N]), o, form)
            h.update(struct.pack('<%dd' % len(o), *o))
        for N in (12, 14, 28, 32):
            o = Doubles(a[-N:])
            l.solution(N, Doubles(a[:N * N]), o, form)
            h.update(struct.pack('<%dd' % N, *o))
    return h.hexdigest()


def trial_or_stop():
    """compiles both C programs once and stops when this machine's compiler or C library changes their last digits"""
    library('row_test')
    if trial() != 'dcc5fac457dbbbd0f960613381c3ef5d08a12b8ff9161753caf176fa5175bab0':
        raise SystemExit('the C compiler or the C library of this machine changes the last digits of numbers.c; the texts would not have the published sums')


def row_test():
    """the test in whole numbers with its working memory"""
    l = library('row_test')
    if 'room' not in _lib:
        l.pk2_mem.restype, l.pk2_mem.argtypes = ctypes.c_void_p, [ctypes.c_size_t]
        _lib['room'] = l.pk2_mem(1 << 30), 1 << 30
    return (l,) + _lib['room']


def fit(name, kind):
    """a constant matrix of the fit as one kind of processor computed it: rows, columns, numbers"""
    if 'fit' not in _lib:
        _lib['fit'] = {}
        for l in lzma.open(os.path.join(DATA, 'fit.xz'), 'rt'):
            n, kinds, m, k, x = l.split()
            for q in kinds: _lib['fit'][n, q] = int(m), int(k), Doubles(struct.unpack('<%dd' % (int(m) * int(k)), bytes.fromhex(x)))
    return _lib['fit'][name, kind]


def product(A, B, n, piece=1 << 20):
    """A B for a constant matrix A and a complex matrix B with n columns, added up in pieces of a fixed length"""
    m, k, a = A
    cut = [0]
    while cut[-1] < k:
        r = k - cut[-1]
        cut.append(cut[-1] + (piece if r >= 2 * piece else (r // 2 + 3) // 4 * 4 if r > piece else r))
    C = (ctypes.c_double * (2 * m * n))()
    if library('numbers').product(m, k, n, a, B, len(cut), Ints(cut), C): raise MemoryError
    return C


def moved(t, r):
    """an instruction of the chart with its registers renamed by r"""
    o = t[0]
    if o in ('add', 'sub', 'mul'): return (o, r(t[1]), r(t[2]))
    if o in ('neg', 'kmul', 'pow'): return (o, r(t[1])) + tuple(t[2:])
    return tuple(t)


def below(b, bound):
    """is the largest eigenvalue of the matrix b, all numbers >= 0, below the bound?  (least and greatest quotient of b x and x for a positive x enclose it)"""
    x = [1.] * len(b)
    for _ in range(100000):
        y = [sum(u * v for u, v in zip(r, x)) for r in b]
        q = [u / v for u, v in zip(y, x)]
        if max(q) < bound: return True
        if min(q) >= bound: return False
        m = max(y)
        x = [u / m + 1e-9 * v for u, v in zip(y, x)]
    return max(q) < bound


class Chart:
    """the equations of a chart with the orders (degree of the centre, degree of the inverse, kit of the rows, kit of the slopes)"""

    def __init__(s, name, order, kind):
        c = CHARTS[name]
        s.name, s.N, s.order = name, c['unknowns'], order
        N = s.N
        DC, DY, s.LR, s.LM = order
        body = [tuple(t) for t in c['body']]
        s.outs = c['rows']
        s.body = [('var', i) for i in range(N + 3)] + body                                             # values of the equations at x and p
        r = lambda q: (2 * N + 3 + q if q < N else q - N) if q < N + 3 else 3 * N + 3 + (q - N - 3)      # the same at centre + unknown deviation
        prog = [('var', i) for i in range(2 * N + 3)] + [('add', 3 + j, N + 3 + j) for j in range(N)] + [moved(t, r) for t in body]
        q = []
        for t in prog:
            o = t[0]
            q.append((t[1], 0, 0, 0) if o in ('var', 'neg') else (0, 0, t[1], t[2]) if o == 'cst' else (t[3], 0, t[1], t[2]) if o == 'cstD'
                     else (t[1], 0, t[2], t[3]) if o == 'kmul' else (t[1], t[2], 0, 0))
        i64 = lambda v: (ctypes.c_int64 * len(v))(*v)
        s.c = (len(prog), Ints([OPS[t[0]] for t in prog]), Ints([a[0] for a in q]), Ints([a[1] for a in q]), i64([a[2] for a in q]), i64([a[3] for a in q]), Ints([r(o) for o in s.outs]))
        s.fitC, s.fitY, s.tsC, s.tsY = monos_fit(DC), monos_fit(DY), monos(DC), monos(DY)
        s.form, s.piece = KINDS[kind]
        U, s.Q, s.PC, s.PY, s.P27 = (fit(n, kind) for n in ('U_%d' % DC, 'Q_%d' % DC, 'PC_%d' % DC, 'PY_%d_%d' % (DC, DY), 'P27'))
        s.U = [U[2][3 * i:3 * i + 3] for i in range(U[0])]
        s.U27 = [(u, v, w) for u in (-.9, 0., .9) for v in (-.9, 0., .9) for w in (-.9, 0., .9)]
        # the equations for numbers.c, constants worked out beforehand
        K, e = {}, []
        for i, t in enumerate(s.body):
            o, v = t[0], None
            if o == 'cst': v = complex(t[1], t[2])
            elif o == 'cstD': v = complex(t[1], t[2]) / 2.0 ** t[3]
            elif o in ('add', 'sub', 'mul') and t[1] in K and t[2] in K: v = K[t[1]] + K[t[2]] if o == 'add' else K[t[1]] - K[t[2]] if o == 'sub' else K[t[1]] * K[t[2]]
            elif o == 'neg' and t[1] in K: v = -K[t[1]]
            elif o == 'kmul' and t[1] in K: v = complex(t[2], t[3]) * K[t[1]]
            if v is not None: K[i] = v; e.append((1, 0, 0, v.real, v.imag))
            else: e.append((OPS[o], t[1], t[2] if o in ('add', 'sub', 'mul') else 0, float(t[2]) if o == 'kmul' else 0., float(t[3]) if o == 'kmul' else 0.))
        e = list(zip(*e))
        s.e = (len(e[0]), Ints(e[0]), Ints(e[1]), Ints(e[2]), Doubles(e[3]), Doubles(e[4]), N)

    # -- double precision: Newton's method at many points
    def newton(s, X, P, its, tol):
        """X: start values (numbers one after the other, changed in place), P: points of the parameters; returns the largest value of an equation (or infinity) and the derivatives"""
        n = len(P)
        res, J = (ctypes.c_double * n)(), (ctypes.c_double * (2 * n * s.N * s.N))()
        bad = library('numbers').newton(*s.e, n, X, Doubles([v for p in P for v in p]), Ints(s.outs), its, ctypes.c_double(tol), res, J, s.form)
        if bad > 1: raise ValueError('newton')
        return math.inf if bad else max(res), J

    # -- the test in whole numbers (row_test.c), as Lean's kernel does it: norms of the residual rows (pk2_A) and of the slope rows (pk2_B)
    def rows(s, what, d, *more):
        lib, mem, room = row_test()
        n = s.N if what == 'pk2_A' else s.N * s.N
        o = ctypes.create_string_buffer(16 * n)
        rc = getattr(lib, what)(s.LR if what == 'pk2_A' else s.LM, s.N, *s.c, d[0], d[1], s.order[0], d[2], s.order[1], *more, ctypes.c_void_p(mem), ctypes.c_size_t(room), o)
        return [int.from_bytes(o.raw[16 * i:16 * i + 16], 'little') for i in range(n)] if rc == 0 else None

    def certificate(s, p0, H, x0):
        """p0, H: middle and half width of the box; x0: start value.  Returns dict(cen, inv: polynomials with whole coefficients, real and imaginary part; rad, rin: outer and
        inner radii; pcs: the parameters as polynomials), or None"""
        N, n = s.N, len(s.U)
        x = Doubles([v for z in x0 for v in (z.real, z.imag)])
        if not s.newton(x, [p0], 30, 1e-15)[0] < 1e-9: return None
        Z = Doubles(list(x) * 27)
        for t in (.5, 1.): res, _ = s.newton(Z, [[p0[b] + H[b] * t * u[b] for b in range(3)] for u in s.U27], 12, 1e-12)
        if not res <= 1e-6: return None
        Z = product(s.Q, product(s.P27, Z, N), N)
        res, J = s.newton(Z, [[p0[b] + H[b] * u[b] for b in range(3)] for u in s.U], 8, 1e-14)
        if not res <= 1e-6 * max(1., max(math.hypot(Z[i], Z[i + 1]) for i in range(0, len(Z), 2))): return None
        Y = (ctypes.c_double * (2 * n * N * N))()
        if library('numbers').inverse(n, N, J, Y, s.form): raise ValueError('inverse')
        sc, sy = product(s.PC, Z, N, s.piece), product(s.PY, Y, N * N, s.piece)
        cen = [[{m: whole(sc[2 * (i * N + l) + q]) for i, m in enumerate(s.fitC)} for q in (0, 1)] for l in range(N)]
        inv = [[[{m: whole(sy[2 * (i * N * N + a * N + j) + q]) for i, m in enumerate(s.fitY)} for q in (0, 1)] for j in range(N)] for a in range(N)]
        unit = [tuple(int(i == b) for i in range(3)) for b in range(3)]
        pcs = [{t: v for t, v in (((0, 0, 0), whole(float(p0[b]))), (unit[b], whole(float(H[b])))) if v} for b in range(3)]
        n, as_bytes = len(s.tsC), lambda v: b''.join(int(a).to_bytes(16, 'little', signed=True) for a in v)
        co = [w for b in range(3) for w in [pcs[b].get(t, 0) for t in s.tsC] + [0] * n] + [0] * (2 * n * N) + [cen[l][q][t] for l in range(N) for q in (0, 1) for t in s.tsC]
        d = Ints([1] * 3 + [0] * N + [1] * N), as_bytes(co), as_bytes([inv[a][j][q][t] for a in range(N) for j in range(N) for q in (0, 1) for t in s.tsY])
        A = s.rows('pk2_A', d)
        if A is None: return None
        Af, best = [a / 2.0 ** S for a in A] * 2, None
        for f in (1.3, 1.7, 1.15, 2.2):
            rad = [1.2 * f * a + 1e-18 for a in Af]
            for _ in range(8):
                R = [max(1, math.ceil(r * 2.0 ** S) + 1) for r in rad]
                B = s.rows('pk2_B', d, as_bytes([R[l] + R[N + l] for l in range(N)]))
                if B is None: break
                left = [(A[a % N] << S) + sum(B[(a % N) * N + b % N] * R[b] for b in range(2 * N)) for a in range(2 * N)]
                ok, w = all(l < r << S for l, r in zip(left, R)), max(l / (r << S) for l, r in zip(left, R))
                if best is None or w < best[0]: best = w, ok, R, [-(-l >> S) for l in left]
                b = [[B[i * N + j] / 2.0 ** S for j in range(N)] for i in range(N)]
                if ok or not below(b, .5): break
                M = Doubles([(i == j) - b[i % N][j % N] for i in range(2 * N) for j in range(2 * N)])       # 1 - (b b; b b)
                y = Doubles(Af)
                if library('numbers').solution(2 * N, M, y, s.form): raise ValueError('solution')
                rad = [f * v for v in y]
            if best and best[1]: break
        return dict(cen=cen, inv=inv, rad=best[2], rin=best[3], pcs=pcs) if best and best[1] else None
