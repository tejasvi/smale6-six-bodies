#!/usr/bin/env python3
# The length of a complex number is formed after C. F. Borges, An Improved Algorithm for hypot(a,b), arXiv:1904.09481 (2019), as the GNU C Library does it.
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
"""tube_texts.py: writes the Lean texts of bundles of certified tubes in three charts of a collapse (package TCP).

  python3 tube_texts.py MODULE OUT              the text of one module, at OUT/<path of the module>.lean
  python3 tube_texts.py --all OUT LANES         all texts, LANES processes side by side
  python3 tube_texts.py --list FILE OUT LANES   the modules named in FILE, one a line
  python3 tube_texts.py --names                 the names of all modules that the tables describe
  Every written text is held against data/sums.xz; NOT THE PUBLISHED TEXT and code 1 mean: a damaged copy, or a compiler that changes last digits.
  With --sums FILE (module TAB SHA-256) nothing is kept: every text is held against its sum and the names that differ are printed.

THE MATHEMATICS.  The equations of a chart have six complex unknowns and three real parameters.  A tube is a box of the parameters together with
  centre    six polynomials in the parameters, the approximate solution over the box,
  inverse   6 x 6 polynomials, an approximate inverse of the derivative,
  radN      radii (real and imaginary parts) inside which the equations have exactly one solution for every parameter of the box,
  rinN      smaller radii in which this solution lies.
The polynomials are fitted in double precision to the solutions at (DC + 3)^3 Chebyshev nodes, found by Newton's method from ONE start value, and rounded to whole multiples
of 2^-64.  The radii are then made as large as the test allows, or they are given (see radii below); the test in whole numbers (row_test.c) is the one that Lean's kernel repeats.
So a tube is a function of the chart, the box, the orders, the start value and, for later tubes, the given radii.

TABLES (folder data beside program):  tubes.xz   one line a module: name, number of the bundle, kind of digits, tubes (name, chart, orders, factors, middle, half widths, start value, radii when they are given)
        sums.xz            the SHA-256 sums of the published texts
        charts.json        the equations of the three charts as straight-line programs          fit.xz   the constant matrices of the fit          words.json   a sum for the first trial
LAST DIGITS.  The texts were made with a matrix library whose last digits depend on the processor.  numbers.c does every such step in a fixed order, so the texts come out byte
for byte on every machine with ordinary double precision; the tables name the kind of digits of each bundle.  Needed: Python 3.8 or newer, no packages, and a C compiler.
(numbers.c, row_test.c and the functions around them come from the folder bundles-of-certified-tubes.)"""
import ctypes, hashlib, json, lzma, math, os, re, struct, subprocess, sys, tempfile
from fractions import Fraction

getattr(sys, 'set_int_max_str_digits', lambda n: None)(0)
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), 'data')
S = 64                              # all numbers of a cell are whole multiples of 2^-S
FIELD = 96                          # bits of one coefficient in a packed number
N = 6                               # unknowns
KINDS = {'a': (0, 256), 'b': (0, 128), 'c': (1, 192)}     # kind of digits: form of the linear algebra (0: AVX-512, 1: AVX2), numbers added up in one piece
W = json.load(open(os.path.join(DATA, 'words.json'), encoding='utf-8'))
CHARTS = json.load(open(os.path.join(DATA, 'charts.json')))


# ---------------------------------------------------------------------------------------------- monomials and packed numbers
def monos(d):
    """monomials in three variables up to degree d, in the order of the texts"""
    return [(k - i, i - j, j) for k in range(d + 1) for i in range(k + 1) for j in range(i + 1)]


def monos_fit(d):
    """the same monomials in the order of the rows of the matrices of the fit"""
    return [(a, b, g - a - b) for g in range(d + 1) for a in range(g + 1) for b in range(g - a + 1)]


def packed(digits):
    """whole numbers as fields of one number, lowest first; a field is 2 |v|, plus 1 for a negative v"""
    return int.from_bytes(b''.join((2 * abs(v) + (v < 0)).to_bytes(FIELD // 8, 'little') for v in digits), 'little')


def whole(v):
    return int(round(v * 2 ** S))


# ---------------------------------------------------------------------------------------------- the C programs
OPS = dict(var=0, cst=1, add=2, sub=3, mul=4, neg=5, kmul=6, pow=7, cstD=8)
_lib = {}
Doubles = lambda v: (ctypes.c_double * len(v))(*v)
Ints = lambda v: (ctypes.c_int * len(v))(*v)


def library(name):
    """a C program of this folder, compiled at the first call; TUBE_TEXTS_LIB = a folder that holds NAME.so already"""
    if name not in _lib:
        d = os.environ.get('TUBE_TEXTS_LIB') or os.path.join(tempfile.gettempdir(), 'tube_texts6_%s' % getattr(os, 'getuid', lambda: 0)())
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
        for n in (6, 7, 10, 12, 16):
            o = (ctypes.c_double * (2 * n * n))()
            l.inverse(1, n, Doubles(a[:2 * n * n]), o, form)
            h.update(struct.pack('<%dd' % len(o), *o))
        for n in (12, 14, 20, 28, 32):
            o = Doubles(a[-n:])
            l.solution(n, Doubles(a[:n * n]), o, form)
            h.update(struct.pack('<%dd' % n, *o))
    return h.hexdigest()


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


# ---------------------------------------------------------------------------------------------- the certificate of one cell
class Chart:
    """the equations of a chart with the orders (degree of the centre, degree of the inverse, kit of the rows, kit of the slopes), for double precision and for the test in whole numbers"""

    def __init__(s, name, order, kind):
        c = CHARTS[name]
        s.name, s.order = name, order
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
        K, e = {}, []                                                                                  # constants worked out beforehand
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

    def newton(s, X, P, its, tol):
        """X: start values (numbers one after the other, changed in place), P: points of the parameters; returns the largest value of an equation (or infinity) and the derivatives"""
        n = len(P)
        res, J = (ctypes.c_double * n)(), (ctypes.c_double * (2 * n * N * N))()
        bad = library('numbers').newton(*s.e, n, X, Doubles([v for p in P for v in p]), Ints(s.outs), its, ctypes.c_double(tol), res, J, s.form)
        if bad > 1: raise ValueError('newton')
        return math.inf if bad else max(res), J

    def rows(s, what, d, *more):
        """the test in whole numbers, as Lean's kernel does it: norms of the residual rows (pk2_A) and of the slope rows (pk2_B)"""
        lib, mem, room = row_test()
        n = N if what == 'pk2_A' else N * N
        o = ctypes.create_string_buffer(16 * n)
        rc = getattr(lib, what)(s.LR if what == 'pk2_A' else s.LM, N, *s.c, d[0], d[1], s.order[0], d[2], s.order[1], *more, ctypes.c_void_p(mem), ctypes.c_size_t(room), o)
        return [int.from_bytes(o.raw[16 * i:16 * i + 16], 'little') for i in range(n)] if rc == 0 else None

    def test(s, A, d, R):
        """the test of the tube with outer radii R: passed or not, the worst quotient, the inner radii, the norms of the slope rows; None when a number leaves the range"""
        B = s.rows('pk2_B', d, b''.join(int(R[l] + R[N + l]).to_bytes(16, 'little', signed=True) for l in range(N)))
        if B is None: return None
        left = [(A[a % N] << S) + sum(B[(a % N) * N + b % N] * R[b] for b in range(2 * N)) for a in range(2 * N)]
        return all(l < r << S for l, r in zip(left, R)), max(l / (r << S) for l, r in zip(left, R)), [-(-l >> S) for l in left], B

    def certificate(s, p0, H, x0, facs):
        """p0, H: middle and half width of the box; x0: start value; facs: growth factors of the radii.  Returns dict(c, h: the box in units of 2^-64; cen, inv: polynomials with whole coefficients, real and
        imaginary part, in the order of the texts; rad, rin: outer and inner radii; A, d: norms of the residual rows and the data of the test), or None"""
        n = len(s.U)
        x = Doubles([v for z in x0 for v in z])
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
        iC, iY = [s.fitC.index(t) for t in s.tsC], [s.fitY.index(t) for t in s.tsY]
        cen = [[[whole(sc[2 * (i * N + l) + q]) for i in iC] for q in (0, 1)] for l in range(N)]
        inv = [[[[whole(sy[2 * (i * N * N + a * N + j) + q]) for i in iY] for q in (0, 1)] for j in range(N)] for a in range(N)]
        c, h = [whole(float(v)) for v in p0], [whole(float(v)) for v in H]
        n, as_bytes = len(s.tsC), lambda v: b''.join(int(a).to_bytes(16, 'little', signed=True) for a in v)
        par = lambda b: [c[b] if sum(t) == 0 else h[b] if sum(t) == 1 and t[b] else 0 for t in s.tsC]
        d = Ints([1] * 3 + [0] * N + [1] * N), as_bytes([w for b in range(3) for w in par(b) + [0] * n] + [0] * (2 * n * N) + [w for p in cen for q in p for w in q]), as_bytes([w for a in inv for p in a for q in p for w in q])
        A = s.rows('pk2_A', d)
        if A is None: return None
        Af, best = [a / 2.0 ** S for a in A] * 2, None
        for f in facs:
            rad = [1.2 * f * a + 1e-18 for a in Af]
            for _ in range(8):
                R = [max(1, math.ceil(r * 2.0 ** S) + 1) for r in rad]
                r = s.test(A, d, R)
                if r is None: break
                ok, w, rin, B = r
                if best is None or w < best[0]: best = w, ok, R, rin
                b = [[B[i * N + j] / 2.0 ** S for j in range(N)] for i in range(N)]
                if ok or not below(b, .5): break
                M = Doubles([(i == j) - b[i % N][j % N] for i in range(2 * N) for j in range(2 * N)])       # 1 - (b b; b b)
                y = Doubles(Af)
                if library('numbers').solution(2 * N, M, y, s.form): raise ValueError('solution')
                rad = [f * v for v in y]
            if best and best[1]: break
        return dict(c=c, h=h, cen=cen, inv=inv, rad=best[2], rin=best[3], A=A, d=d) if best and best[1] else None


# ---------------------------------------------------------------------------------------------- the radii
def modulus(z):
    """|z| in fixed steps (the last one a fused product, worked out exactly): the C library's own function differs in the last bit from machine to machine"""
    x, y = sorted((abs(z[0]), abs(z[1])), reverse=True)
    if y <= x * 2.0 ** -54: return x + y
    p, q, r = (y + y, x, (x - y) * (x - y)) if y + y >= x else (x, x, y * y)
    return math.sqrt(float(Fraction(p) * Fraction(q) + Fraction(r)))


def radii(q, ch, x, own):
    """outer and inner radii of the text.  own: radii that the table gives, the test only adds the inner ones (None: the test fails, no tube).  Without them: one relative size for all
    unknowns, an eighth of it for the first, as large as the test allows, when that is wider than the first radii"""
    if own:
        r = ch.test(q['A'], q['d'], own)
        return (own, r[2]) if r and r[0] else None
    size, g = [modulus(z) for z in x[:N]], .05
    size[0] /= 8
    for _ in range(40):
        R = [max(1, int(g * v * 2.0 ** S)) for v in size + size]
        r = ch.test(q['A'], q['d'], R)
        if r and r[0]: return (q['rad'], q['rin']) if all(a >= b for a, b in zip(q['rad'], R)) else (R, r[2])
        g *= .7
    return q['rad'], q['rin']


# ---------------------------------------------------------------------------------------------- the texts
OPEN = 'open MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.KG MixHoTM.Chk MixHoTM.Kill MixTM5 MixTMS MixTMKitsW192 PK2'


def tube_lines(m, q, R, ch, source):
    """the four parts of a tube: data, small tests, row test, theorems"""
    KR, KM, chart = 'K%d' % ch.LR, 'K%d' % ch.LM, 'ChartR0CollMix%sV1' % ch.name
    nums, pair = (lambda v: '[' + ', '.join(map(str, v)) + ']'), (lambda p: '[(%d, %d)]' % (packed(p[0]), packed(p[1])))
    pcs = [[(t, v) for t, v in sorted((((0, 0, 0), q['c'][b]), (tuple(int(i == b) for i in range(3)), q['h'][b]))) if v] for b in range(3)]
    std = all(len(p) == 2 for p in pcs) and ch.LR in (8, 10, 12)
    ns = ['namespace PK2.%s' % m, '', OPEN, 'open PK2.%s' % chart, '']
    IR, IM = '(imix %s %s_lok)' % (KR, KR), '(imix %s %s_lok)' % (KM, KM)
    par, cen = 'parV2 %s wd ts6 tsY pcs parSt lamSt q' % KR, 'cenV %s wd ts6 cenSt q' % KR
    sy = '(progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (%s))' % par
    box, te = 'inX %s (radR %s radN) (%s)' % (sy, KR, cen), '(tenv1 %s wd ts6 tsY pcs parSt lamSt NX q' % KR
    row = lambda y: 'chartRow NX body outB (Xv1 NX %s %s)) %s %s) i = 0' % (te, y, te, y)
    arg = '%s %s %s_lok %s_lok wd ts6 tsY pcs parSt lamSt cenSt ySt radN NX body outB rfl rfl hcen hpcs hk' % (KR, KM, KR, KM)
    check = '/-! # PK2.%s%s (pairKit2, generated by py/emit_lean1_v2.py): kernel check -/'
    L = ['-- ==== %s ====' % m, '', '', '/-! # PK2.%s (pairKit2, generated by py/emit_lean1_v2.py from %s): one SINGLE-ZERO cell on chart PK2.%s' % (m, source, chart), '',
         'Program `buildProg1 NX body` (PK2.XGSingleV1); kits `%s` / `%s`; all %d chart rows; Y degree %d. -/' % (KR, KM, N, ch.order[1]), ''] + ns + [
         'def wd : ℕ := 96', '', 'noncomputable def prog : List Ins := buildProg1 NX body', '', 'noncomputable def out : List ℕ := buildOut1 NX outB', '',
         'noncomputable def ts6 : List (ℕ × ℕ × ℕ) := [%s]' % ', '.join('(%d, %d, %d)' % t for t in ch.tsC), '',
         'noncomputable def tsY : List (ℕ × ℕ × ℕ) := [%s]' % ', '.join('(%d, %d, %d)' % t for t in ch.tsY), '',
         'noncomputable def radN : List ℕ := ' + nums(R[0]), '', 'noncomputable def rinN : List ℕ := ' + nums(R[1]), '',
         'noncomputable def pcs : List (List ((ℕ × ℕ × ℕ) × ℤ)) := [' + ',\n  '.join('[' + ', '.join('((%d, %d, %d), (%d))' % (t + (v,)) for t, v in p) + ']' for p in pcs) + ']', '',
         'noncomputable def parSt : List (List (ℕ × ℕ)) := [' + ', '.join(['[]'] * N) + ']', '', 'noncomputable def lamSt : List (List (ℕ × ℕ)) := []', '',
         'noncomputable def cenSt : List (List (ℕ × ℕ)) := [' + ',\n  '.join(pair(p) for p in q['cen']) + ']', '',
         'noncomputable def ySt : List (List (List (ℕ × ℕ))) := [' + ',\n  '.join('[' + ', '.join(pair(p) for p in r) + ']' for r in q['inv']) + ']', '',
         'noncomputable def envR : List (XG CT) := genvR2 %s wd ts6 tsY pcs parSt lamSt cenSt' % KR,
         'noncomputable def envM : List (XG CT) := genvM2 %s %s %s_lok wd ts6 tsY pcs parSt lamSt cenSt radN %d' % (KR, KM, KM, N),
         'noncomputable def YR : List (List (XG CT)) := gYR %s wd tsY ySt' % KR, 'noncomputable def YM : List (List (XG CT)) := gYM %s %s wd tsY ySt' % (KR, KM), '', 'end PK2.%s' % m]
    L += ['-- ==== %sK ====' % m, '', '', check % (m, 'K'), ''] + ns + [
          'theorem prog_ok : ProgOK prog := PK2.ProgOKV1.progOK_of_b prog (by decide +kernel)', '',
          'theorem hpcs : ∀ i < pcs.length, inMF %s (pcs.getD i []) = true := ' % KR + ('PK2.StdPcsV1.hpcs_std %s PK2.StdPcsV1.mem_%s _ _ _ _ _ _' % (KR, KR) if std else 'by decide +kernel'), '',
          'theorem out_len : out.length = %d := by decide +kernel' % N, '', 'end PK2.%s' % m, ''] + ['#print axioms PK2.%s.%s' % (m, n) for n in ('prog_ok', 'hpcs', 'out_len')]
    L += ['-- ==== %sR ====' % m, '', '', check % (m, 'R'), ''] + ns + [
          'theorem check_row_rin : rowRinTestG %s.S %d' % (IR, N), '    (ANg %s 10 %d YR (resOuts (xopsG %s 10) envR prog out))' % (IR, N, IR),
          '    (BNg %s 6 %d YM (slopeOuts (xopsG %s 6) %d %d envM prog out)) radN rinN = true := by' % (IM, N, IM, N + 3, N), '  decide +kernel', '', 'end PK2.%s' % m, '',
          '#print axioms PK2.%s.check_row_rin' % m]
    L += ['-- ==== %sT ====' % m, '', '', '/-! # PK2.%sT (pairKit2, generated by py/emit_lean1_v2.py): the single-zero tube and inner-location theorems of PK2.%s in CHART terms -/' % (m, m), ''] + ns + [
          'theorem envR_eq : envR = genvR2 %s wd ts6 tsY pcs parSt lamSt cenSt := rfl' % KR, 'theorem envM_eq : envM = genvM2 %s %s %s_lok wd ts6 tsY pcs parSt lamSt cenSt radN NX := rfl' % (KR, KM, KM),
          'theorem YR_eq : YR = gYR %s wd tsY ySt := rfl' % KR, 'theorem YM_eq : YM = gYM %s %s wd tsY ySt := rfl' % (KR, KM), '',
          'theorem hcen : cenSt.length = NX := by decide +kernel', 'theorem hk : pcs.length + parSt.length + lamSt.length = NX + 3 := by decide +kernel', '',
          '/-- **the single-zero tube theorem in chart terms** -/', 'theorem tube (q : ℕ → ℝ) :', '    ∃ y : ℕ → ℂ,', '      (∀ j < NX, %s j (y j)) ∧' % box, '      (∀ i < NX, %s) ∧' % row('y'),
          "      (∀ y' : ℕ → ℂ, (∀ j < NX, %s j (y' j)) →" % box, "        (∀ i < NX, %s) → ∀ j < NX, y' j = y j) ∧" % row("y'"),
          '      (∀ a < 2 * NX, |zr %s y a - zr %s (%s) a| < radR %s radN a) := by' % (sy, sy, cen, KR), '  have h := (rowRin_split check_row_rin).1', '  rw [envR_eq, envM_eq, YR_eq, YM_eq] at h',
          '  exact chart_tube1 ' + arg, '    10 6 hwf hout prog_ok out_len h q', '', '/-- **inner location: every box zero of ALL chart rows lies in the inner box `rinN`** -/', 'theorem loc (q : ℕ → ℝ) (y : ℕ → ℂ)',
          '    (hy : ∀ j < NX, %s j (y j))' % box, '    (hz : ∀ i < NX, %s) :' % row('y'), '    ∀ a < 2 * NX, |zr %s y a - zr %s (%s) a| ≤ (rinN.getD a 0 : ℝ) / 2 ^ %s.S := by' % (sy, sy, cen, KR),
          '  have h := (rowRin_split check_row_rin).1', '  have h2 := (rowRin_split check_row_rin).2', '  rw [envR_eq, envM_eq, YR_eq, YM_eq] at h h2', '  exact chart_loc1 ' + arg,
          '    10 6 hwf hout prog_ok out_len h rinN h2 q y hy hz', '', 'end PK2.%s' % m, '', '#print axioms PK2.%s.tube' % m, '#print axioms PK2.%s.loc' % m]
    imports = ['PK2.XGMixV1', 'MixTMKitLok192V1', 'PK2.' + chart, 'PK2.XGSingleV1', 'PK2.ProgOKV1'] + (['PK2.StdPcsV1'] if std else []) + ['PK2.XGLocS1']
    return L, imports


_charts = {}


def module_text(b):
    """b: a line of the tables, taken apart"""
    body, imp, first, n = [], [], None, 0
    for m, chart, order, facs, c, h, x, own in b['tubes']:
        key = chart, tuple(order), b['kind']
        if key not in _charts:
            if len(_charts) > 24: _charts.clear()
            _charts[key] = Chart(*key)
        ch = _charts[key]
        q = ch.certificate([float(Fraction(a)) for a in c], [float(Fraction(a)) for a in h], x, facs)
        R = q and radii(q, ch, x, own)
        if not R: continue                                         # no certificate: the bundle has no tube of this name
        L, I = tube_lines(m, q, R, ch, 'plain_%s.tsv.cert.json' % b['bundle'])
        body += L
        imp += [i for i in I if i not in imp]
        first, n = first or m, n + 1
    if n == 1: body += ['#print axioms PK2.%s.tube' % first] * 4
    return ''.join('import %s\n' % i for i in imp) + 'set_option autoImplicit false\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n' + W['head'] % (b['name'], b['name'].split('.')[1]) + '\n'.join(body) + '\n'


# ---------------------------------------------------------------------------------------------- tables, calls
def lines():
    with lzma.open(os.path.join(DATA, 'tubes.xz'), 'rt') as f:
        for l in f: yield l


NAME = re.compile(r'\{"name": "([^"]+)"')


def put(out, module, text):
    p = os.path.join(out, module.replace('.', '/') + '.lean')
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p + '.part', 'w', encoding='utf-8') as f: f.write(text)
    os.replace(p + '.part', p)


def published():
    """the SHA-256 sums of the published texts"""
    with lzma.open(os.path.join(DATA, 'sums.xz'), 'rt') as f: return dict(l.split() for l in f)


def work(jobs, out, sums):
    """a share of the modules in this process"""
    good, bad, true = 0, 0, published() if sums is None else sums
    for l in jobs:
        b = json.loads(l)
        try: t = module_text(b)
        except ValueError as e: print('FAIL', e, flush=True); bad += 1; continue
        if sums is None: put(out, b['name'], t)
        if hashlib.sha256(t.encode()).hexdigest() == true.get(b['name']): good += 1
        else: bad += 1; print('NOT THE PUBLISHED TEXT' if sums is None else 'OTHER', b['name'], flush=True)
    print('texts', good, 'other', bad, flush=True)
    return bad > 0


def run(jobs, out, sums, lanes):
    """gives each of LANES processes a share of the modules"""
    if lanes < 2 or len(jobs) < 2: return work(jobs, out, sums)
    P = []
    for n in range(min(lanes, len(jobs))):
        with tempfile.NamedTemporaryFile('w', suffix='.json', delete=False) as f: json.dump({'jobs': jobs[n::lanes], 'out': out, 'sums': sums}, f)
        P.append(subprocess.Popen([sys.executable, '-I', '-B', os.path.abspath(__file__), '--work', f.name]))
    return max(p.wait() for p in P)


def main(a):
    sums = None
    if '--sums' in a:
        i = a.index('--sums')
        sums = dict(l.split('\t')[:2] for l in open(a[i + 1]).read().split('\n') if l)
        del a[i:i + 2]
    if a[:1] == ['--work']:
        j = json.load(open(a[1]))
        os.remove(a[1])
        return work(j['jobs'], j['out'], j['sums'])
    if a == ['--names']:
        for l in lines(): print(NAME.match(l).group(1))
        return 0
    wanted, lanes = None, 1
    if a[0] == '--all': out, lanes = a[1], int(a[2])
    elif a[0] == '--list': wanted, out, lanes = {m for m in open(a[1]).read().split('\n') if m}, a[2], int(a[3])
    else: wanted, out = {a[0]}, a[1]
    jobs = [l for l in lines() if wanted is None or NAME.match(l).group(1) in wanted]
    for m in sorted((wanted or set()) - {NAME.match(l).group(1) for l in jobs}): print('not in the tables:', m)
    if not jobs: return 0
    for n in ('row_test', 'numbers'): library(n)                       # compiled once, before the processes start
    if trial() != W['trial']:
        print('STOP: the C compiler or the C library of this machine changes the last digits of numbers.c; the texts would not have the published sums', file=sys.stderr)
        return 3
    if sums is not None: sums = {m: sums[m] for m in (NAME.match(l).group(1) for l in jobs) if m in sums}
    return run(jobs, out, sums, lanes)


if __name__ == '__main__':
    if len(sys.argv) < 2: sys.exit(__doc__)
    sys.exit(main(sys.argv[1:]))
