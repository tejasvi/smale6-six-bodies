#!/usr/bin/env python3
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
"""cell_texts.py: writes the Lean texts of the cells of single solutions in the strip chart (packages EPJP.KG and EPJP.KR).

  python3 cell_texts.py MODULE OUT              the text of one module, at OUT/<path of the module>.lean
  python3 cell_texts.py --all OUT LANES         all texts, LANES processes side by side
  python3 cell_texts.py --list FILE OUT LANES   the modules named in FILE, one a line
  python3 cell_texts.py --names                 the names of all modules that the tables describe
  Every written text is held against data/sums.xz; NOT THE PUBLISHED TEXT and code 1 mean: a damaged copy, or a compiler that changes last digits.
  With --sums FILE (module TAB SHA-256) nothing is kept: every text is held against its sum and the names that differ are printed.

THE MATHEMATICS.  The equations of the chart have thirteen complex unknowns and three real parameters (e, s, r), r = (m1 / m2)^(1/2).  A cell is a box of the parameters with
  cenSt     thirteen polynomials of degree 8 in the parameters, the approximate solution over the box,
  ySt       13 x 13 polynomials of degree 3, an approximate inverse of the derivative,
  radN      radii (real and imaginary parts) inside which the equations have exactly one solution for every parameter of the box,
  rinN      smaller radii in which this solution lies.
The polynomials are fitted in double precision to the solutions at 11^3 Chebyshev nodes, found by Newton's method from ONE start value, and rounded to whole multiples of
2^-64.  The radii come from a test in whole numbers (row_test.c) that Lean's kernel repeats.  So a cell is a function of the box and the start value.  Then the text shows
that no solution in the cell belongs to the problem: by an energy bound, on affine models of the unknowns (forms 3 to 6) or on parts of the box (forms 1 and 2, energy.py).

TABLES (folder data beside program):  cells/<sheet>.xz   one line a module: name, form of the text, kind of digits, cells (name, middle, half widths, start value)
        sums.xz       the SHA-256 sums of the published texts      chart.json   the equations of the chart as a straight-line program      energy.json   those of the energy bound
        words.json    the fixed parts of the texts                 fit.xz       the constant matrices of the fit
LAST DIGITS.  The texts were made with a matrix library whose last digits depend on the processor.  numbers.c does every such step in a fixed order, so the texts come out byte
for byte on every machine with ordinary double precision.  Needed: Python 3.9 or newer, no packages, and a C compiler.  (numbers.c, row_test.c and the functions around them
are those of the folder bundles-of-certified-tubes.)"""
import ctypes, hashlib, json, lzma, math, os, re, struct, subprocess, sys, tempfile
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import energy

getattr(sys, 'set_int_max_str_digits', lambda n: None)(0)
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), 'data')
S = 64                              # all numbers of a cell are whole multiples of 2^-S
FIELD = 96                          # bits of one coefficient in a packed number
N, DC, DY, LR, LM = 13, 8, 3, 10, 6 # unknowns, degree of the centre, degree of the inverse, kit of the rows, kit of the slopes
KINDS = {'a': (0, 256), 'b': (0, 128), 'c': (1, 192)}     # kind of digits: form of the linear algebra (0: AVX-512, 1: AVX2), numbers added up in one piece
FACTORS = {'': (4.,), 'b': (1.3, 1.7)}  # first radii: these multiples of the residual, one after the other (b: the few boxes that bridge two cells)
W = json.load(open(os.path.join(DATA, 'words.json'), encoding='utf-8'))
CHARTS = {'R': json.load(open(os.path.join(DATA, 'chart.json')))}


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
    """a C program of this folder, compiled at the first call; CELL_TEXTS_LIB = a folder that holds NAME.so already"""
    if name not in _lib:
        d = os.environ.get('CELL_TEXTS_LIB') or os.path.join(tempfile.gettempdir(), 'cell_texts_%s' % getattr(os, 'getuid', lambda: 0)())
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
    """the equations of a chart, for double precision and for the test in whole numbers"""

    def __init__(s, name, kind):
        c = CHARTS[name]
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
        rc = getattr(lib, what)(LR if what == 'pk2_A' else LM, N, *s.c, d[0], d[1], DC, d[2], DY, *more, ctypes.c_void_p(mem), ctypes.c_size_t(room), o)
        return [int.from_bytes(o.raw[16 * i:16 * i + 16], 'little') for i in range(n)] if rc == 0 else None

    def certificate(s, p0, H, x0, factors):
        """p0, H: middle and half width of the box; x0: start value; factors: see FACTORS.  Returns dict(c, h: the box in units of 2^-64; cen, inv: polynomials with whole coefficients, real and
        imaginary part, in the order of the texts; rad, rin: outer and inner radii), or None"""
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
        for f in factors:
            rad = [1.2 * f * a + 1e-18 for a in Af]
            for _ in range(5):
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
        return dict(c=c, h=h, cen=cen, inv=inv, rad=best[2], rin=best[3]) if best and best[1] else None


# ---------------------------------------------------------------------------------------------- the texts
UNIT = ('(1, 0, 0)', '(0, 1, 0)', '(0, 0, 1)')


def table(cen):
    """the packed table F: for every monomial the 26 coefficients (real parts, then imaginary parts) as one number, 256 bits each, with their signs"""
    return [sum(v[i] << (256 * k) for k, v in enumerate([p[0] for p in cen] + [p[1] for p in cen])) for i in range(len(cen[0][0]))]


def cell_text(form, name, c, h, q, ch):
    """c, h: middle and half widths as fractions (the comment names the exact box, the certificate has it in units of 2^-64)"""
    pair = lambda p: '[(nat_lit 0x%x, nat_lit 0x%x)]' % (packed(p[0]), packed(p[1]))
    three = lambda v: '![%s]' % ', '.join('(%d)' % x for x in v)
    d = dict(name=name, box=', '.join(c), half=', '.join(h), rad=', '.join(map(str, q['rad'])), rin=', '.join(map(str, q['rin'])), c=three(q['c']), h=three(q['h']),
             pcs=',\n  '.join('[((0, 0, 0), (nat_lit 0x%x)), (%s, (%d))]' % (q['c'][b], UNIT[b], q['h'][b]) for b in range(3)),
             cen=',\n  '.join(map(pair, q['cen'])), y=',\n  '.join('[' + ', '.join(map(pair, r)) + ']' for r in q['inv']))
    if form == 5: d['F'] = ', '.join('-0x%x' % -v if v < 0 else '0x%x' % v for v in table(q['cen']))
    if form == 6: d['F'] = ', '.join('Int.negSucc (nat_lit 0x%x)' % (-v - 1) if v < 0 else 'Int.ofNat (nat_lit 0x%x)' % v for v in table(q['cen']))
    if form <= 2:
        k = energy.Kill(q['c'], q['h'], q['rad'], q['cen'], ch.tsC)
        d['leaves'] = k.parts
        if form == 1:                       # the cell itself stands in a file of its own, PK2.<name>
            d['tree'] = energy.tree_short(k.tree, 4)
            return W['forms']['1'] % d
        if k.tree[0] == 'leaf': d['nums'] = energy.numbers(k.tree[1]); d['kill'] = W['forms']['kill_whole'] % d
        else: d['tree'] = energy.tree_text(k.tree, 4); d['kill'] = W['forms']['kill_parts'] % d
    return W['body'] % d + W['forms'][str(form)] % d


_charts = {}


def module_text(b):
    """b: a line of the tables, taken apart"""
    if b['kind'] not in _charts: _charts[b['kind']] = Chart('R', b['kind'])
    ch, parts = _charts[b['kind']], []
    for name, c, h, x in b['cells']:
        q = ch.certificate([float(Fraction(a)) for a in c], [float(Fraction(a)) for a in h], x, FACTORS[b.get('radii', '')])
        if q is None: raise ValueError('%s: cell %s has no certificate' % (b['name'], name))
        parts.append(cell_text(b['form'], name, c, h, q, ch))
    head = '' if b['form'] == 1 else ''.join('import %s\n' % m for m in W['imports'] + W['more'][str(b['form'])])
    return head + '\n'.join(parts)


# ---------------------------------------------------------------------------------------------- tables, calls
SHEET = re.compile(r'EPJP\.K[GR]\.EPJq(\w+?)[GC]\d+$')


def lines(wanted=None):
    """the lines of the tables, all of them or those of the sheets that the wanted names ask for"""
    D = os.path.join(DATA, 'cells')
    have = sorted(n[:-3] for n in os.listdir(D) if n.endswith('.xz'))
    if wanted is not None:
        ask = {m.group(1) for m in map(SHEET.match, wanted) if m}
        have = [n for n in have if n in ask]
    for n in have:
        with lzma.open(os.path.join(D, n + '.xz'), 'rt') as f:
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
    jobs = [l for l in lines(wanted) if wanted is None or NAME.match(l).group(1) in wanted]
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
