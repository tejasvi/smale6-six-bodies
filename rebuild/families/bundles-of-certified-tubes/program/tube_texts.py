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
"""tube_texts.py: writes the Lean texts of the certified tubes (packages C7T and C7L).

  python3 tube_texts.py MODULE OUT          the text of one module, at OUT/<path of the module>.lean
  python3 tube_texts.py --all OUT LANES     all texts (some 53,000), LANES processes side by side
  python3 tube_texts.py --list FILE OUT LANES   the modules named in FILE, one a line
  python3 tube_texts.py --names             the names of all modules that the tables describe
  With --sums FILE (module TAB SHA-256) nothing is kept: every text is held against its sum and the names that differ are printed.

THE MATHEMATICS.  The equations of a chart have N complex unknowns and three real parameters.  A tube is a box of the parameters together with
  centre    N polynomials in the parameters, the approximate solution over the box,
  inverse   N x N polynomials, an approximate inverse of the derivative,
  radN      radii (real and imaginary parts) inside which the equations have exactly one solution for every parameter of the box,
  rinN      smaller radii in which this solution lies.
The polynomials are fitted in double precision to the solutions at (DC + 3)^3 Chebyshev nodes, found by Newton's method from ONE start value, and rounded to whole
multiples of 2^-64.  The radii come from a test in whole numbers (row_test.c) that Lean's kernel repeats.  So a tube is a function of the chart, the box, the orders
and the start value; these four stand in the tables.

TEXTS.  C7T.T<family>B<number>   a bundle of up to ten tubes: data, tests, the theorems `tube` (exactly one solution) and `loc` (it lies within rinN)
        C7L.T<family>B<number>, C7L.LX<..>B<number>   the same data as short definitions with the test alone, for a faster check; the bundle then refers to them
        C7L.Ch<family>, C7L.Cse<family>, C7L.Cse<family>_ok   once for every family: the equations and the joined program of the test; they lie as they are in data/small
A family is a chart: PL plain, CO collapse, XO and XI outer and inner solutions near a triple collision, PB plain with a scaled unknown, L2 a scaled chart; 1, 2, 3 the
class of the equations, T or U the way the parameters are scaled; P<j> at the end: the chart of a pair of solutions (centre and half difference).

TABLES (folder data beside program):  tubes/<family>.xz   one line a bundle: name, form, first number, kind of digits, tubes (box, orders, start value)
        charts.json        the equations of every chart as a straight-line program
        words.json         the fixed heads of the texts
        small/             the texts that stand once for every family, and two joining texts
        fit.xz             the constant matrices of the fit
LAST DIGITS.  The texts were made with a matrix library on three kinds of processors, and its last digits depend on the processor: the order in which a sum is added, which
products are rounded alone.  numbers.c does every such step in the order of each kind; the constant matrices of the fit stand in fit.xz for each kind.  So the texts come out
byte for byte on every machine with ordinary double precision; the tables name the kind of each bundle.  Needed: Python 3.8 or newer, no packages, and a C compiler."""
import ctypes, hashlib, json, lzma, math, os, re, struct, subprocess, sys, tempfile
from fractions import Fraction

getattr(sys, 'set_int_max_str_digits', lambda n: None)(0)
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), 'data')
S = 64                              # all numbers in the texts are whole multiples of 2^-S
FIELD = 96                          # bits of one coefficient in a packed number
KINDS = {'a': (0, 256), 'b': (0, 128), 'c': (1, 192)}     # kind of digits: form of the linear algebra (0: AVX-512, 1: AVX2), numbers added up in one piece
W = json.load(open(os.path.join(DATA, 'words.json')))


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
    """a C program of this folder, compiled at the first call; TUBE_TEXTS_LIB = a folder that holds NAME.so already"""
    if name not in _lib:
        d = os.environ.get('TUBE_TEXTS_LIB') or os.path.join(tempfile.gettempdir(), 'tube_texts_%s' % getattr(os, 'getuid', lambda: 0)())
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


# ---------------------------------------------------------------------------------------------- the texts
OPTIONS = ['set_option autoImplicit false', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0']
OPEN = 'open MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.KG MixHoTM.Chk MixHoTM.Kill MixTM5 MixTMS MixTMKitsW192 PK2'
FAST = (5, 6, 8, 10, 12)            # kits with the fast check
NAT3, NAT2 = 'ℕ × ℕ × ℕ', 'ℕ × ℕ'
BIG = [('ts6', 'List (%s)' % NAT3), ('tsY', 'List (%s)' % NAT3), ('radN', 'List ℕ'), ('rinN', 'List ℕ'), ('pcs', 'List (List ((%s) × ℤ))' % NAT3), ('parSt', 'List (List (%s))' % NAT2),
       ('lamSt', 'List (List (%s))' % NAT2), ('cenSt', 'List (List (%s))' % NAT2), ('ySt', 'List (List (List (%s)))' % NAT2)]
ARGS = 'ts6 tsY pcs parSt lamSt cenSt ySt radN rinN'.split()


def short(t):
    """types without Mathlib's letters"""
    return t.replace('ℕ', 'Nat').replace('ℤ', 'Int')


def values_of(c, ch, num):
    """the nine lists of a certificate as Lean terms; num: how a long number is written"""
    lst = lambda v: '[' + ', '.join(v) + ']'
    pair = lambda f, ts: '(%s, %s)' % tuple(num(packed([f[q][t] for t in ts])) for q in (0, 1))
    tri = lambda ts: lst('(%d, %d, %d)' % t for t in ts)
    return {'ts6': tri(ch.tsC), 'tsY': tri(ch.tsY), 'radN': lst(num(r) for r in c['rad']), 'rinN': lst(num(r) for r in c['rin']),
            'pcs': '[' + ',\n  '.join(lst('((%d, %d, %d), (%d))' % (t + (v,)) for t, v in sorted(p.items())) for p in c['pcs']) + ']',
            'parSt': lst(['[]'] * ch.N), 'lamSt': '[]',
            'cenSt': '[' + ',\n  '.join('[' + pair(p, ch.tsC) + ']' for p in c['cen']) + ']',
            'ySt': '[' + ',\n  '.join(lst('[' + pair(p, ch.tsY) + ']' for p in row) for row in c['inv']) + ']'}


def standard(pcs):
    """the parameters are middle + half width times the variable, both not zero"""
    return all(len(p) == 2 for p in pcs)


def tube_text(name, c, ch, label, light):
    """the four parts of a tube in a bundle (data, small tests, row test, theorems) as lines; light: None, or the text that takes the place of the row test's proof"""
    N, KR, KM, V = ch.N, 'K%d' % ch.LR, 'K%d' % ch.LM, values_of(c, ch, str) if light is None else {n: 'C7L.%s.%s' % (name, n) for n, _ in BIG}
    chart = 'Ch%sV1' % ch.name
    ns = ['namespace C7T.%s' % name, '', OPEN, 'open PK2.%s' % chart, '']
    IR, IM = '(imix %s %s_lok)' % (KR, KR), '(imix %s %s_lok)' % (KM, KM)
    par, cv = 'parV2 %s wd ts6 tsY pcs parSt lamSt q' % KR, 'cenV %s wd ts6 cenSt q' % KR
    sy = '(progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (%s))' % par
    bx, te = 'inX %s (radR %s radN) (%s)' % (sy, KR, cv), '(tenv1 %s wd ts6 tsY pcs parSt lamSt NX q' % KR
    L = ['-- ==== %s ====' % name, '', '', W['cell'] % (name, label, chart), '',
         'Program `buildProg1 NX body` (PK2.XGSingleV1); kits `%s` / `%s`; all %d chart rows; Y degree %d. -/' % (KR, KM, N, ch.order[1]), ''] + ns + [
         'def wd : ℕ := 96', '', 'noncomputable def prog : List Ins := buildProg1 NX body', '', 'noncomputable def out : List ℕ := buildOut1 NX outB', '']
    for n, t in BIG: L += ['noncomputable def %s : %s := %s' % (n, t, V[n]), '']
    L += ['noncomputable def envR : List (XG CT) := genvR2 %s wd ts6 tsY pcs parSt lamSt cenSt' % KR, 'noncomputable def envM : List (XG CT) := genvM2 %s %s %s_lok wd ts6 tsY pcs parSt lamSt cenSt radN %d' % (KR, KM, KM, N),
          'noncomputable def YR : List (List (XG CT)) := gYR %s wd tsY ySt' % KR, 'noncomputable def YM : List (List (XG CT)) := gYM %s %s wd tsY ySt' % (KR, KM), '']
    if light and light[0]:
        L += ['def insOKb : Ins → Bool := C7L.ProgOKV1.insOKb', '', 'theorem progOK_of_b (p : List Ins) (h : p.all insOKb = true) : ProgOK p := C7L.ProgOKV1.progOK_of_b p h', '', 'end C7T.%s' % name]
    else:
        L += ['def insOKb : Ins → Bool', '  | .pow _ m => decide (2 ≤ m)', '  | _ => true', '', 'theorem progOK_of_b (p : List Ins) (h : p.all insOKb = true) : ProgOK p := by', '  intro ins hins',
              '  have := List.all_eq_true.mp h ins hins', '  cases ins <;> simp_all [insOKb, InsOK]', '', 'end C7T.%s' % name]
    std = standard(c['pcs']) and ch.LR in (8, 10, 12)
    L += ['-- ==== %sK ====' % name, '', '', W['check'] % (name, 'K'), ''] + ns + [
          'theorem prog_ok : ProgOK prog := progOK_of_b prog (by decide +kernel)', '',
          'theorem hpcs : ∀ i < pcs.length, inMF %s (pcs.getD i []) = true := ' % KR + ('PK2.StdPcsV1.hpcs_std %s PK2.StdPcsV1.mem_%s _ _ _ _ _ _' % (KR, KR) if std else 'by decide +kernel'), '',
          'theorem out_len : out.length = %d := by decide +kernel' % N, '', 'end C7T.%s' % name, ''] + ['#print axioms C7T.%s.%s' % (name, x) for x in ('prog_ok', 'hpcs', 'out_len')]
    L += ['-- ==== %sR ====' % name, '', '', W['check'] % (name, 'R'), ''] + ns + [
          'theorem check_row_rin : rowRinTestG %s.S %d' % (IR, N), '    (ANg %s 10 %d YR (resOuts (xopsG %s 10) envR prog out))' % (IR, N, IR),
          '    (BNg %s 6 %d YM (slopeOuts (xopsG %s 6) %d %d envM prog out)) radN rinN = true :=%s' % (IM, N, IM, N + 3, N, '' if light else ' by')] + (light[1] if light else ['  decide +kernel']) + [
          '', 'end C7T.%s' % name, '', '#print axioms C7T.%s.check_row_rin' % name]
    arg = '%s %s %s_lok %s_lok wd ts6 tsY pcs parSt lamSt cenSt ySt radN NX body outB rfl rfl hcen hpcs hk' % (KR, KM, KR, KM)
    row = lambda y: 'chartRow NX body outB (Xv1 NX %s %s)) %s %s) i = 0' % (te, y, te, y)
    L += ['-- ==== %sT ====' % name, '', '', W['theorems'] % (name, name), ''] + ns + [
          'theorem envR_eq : envR = genvR2 %s wd ts6 tsY pcs parSt lamSt cenSt := rfl' % KR, 'theorem envM_eq : envM = genvM2 %s %s %s_lok wd ts6 tsY pcs parSt lamSt cenSt radN NX := rfl' % (KR, KM, KM),
          'theorem YR_eq : YR = gYR %s wd tsY ySt := rfl' % KR, 'theorem YM_eq : YM = gYM %s %s wd tsY ySt := rfl' % (KR, KM), '',
          'theorem hcen : cenSt.length = NX := by decide +kernel', 'theorem hk : pcs.length + parSt.length + lamSt.length = NX + 3 := by decide +kernel', '',
          '/-- **the single-zero tube theorem in chart terms** -/', 'theorem tube (q : ℕ → ℝ) :', '    ∃ y : ℕ → ℂ,', '      (∀ j < NX, %s j (y j)) ∧' % bx, '      (∀ i < NX, %s) ∧' % row('y'),
          "      (∀ y' : ℕ → ℂ, (∀ j < NX, %s j (y' j)) →" % bx, "        (∀ i < NX, %s) → ∀ j < NX, y' j = y j) ∧" % row("y'"),
          '      (∀ a < 2 * NX, |zr %s y a - zr %s (%s) a| < radR %s radN a) := by' % (sy, sy, cv, KR), '  have h := (rowRin_split check_row_rin).1', '  rw [envR_eq, envM_eq, YR_eq, YM_eq] at h',
          '  exact chart_tube1 ' + arg, '    10 6 hwf hout prog_ok out_len h q', '', '/-- **inner location: every box zero of ALL chart rows lies in the inner box `rinN`** -/', 'theorem loc (q : ℕ → ℝ) (y : ℕ → ℂ)',
          '    (hy : ∀ j < NX, %s j (y j))' % bx, '    (hz : ∀ i < NX, %s) :' % row('y'), '    ∀ a < 2 * NX, |zr %s y a - zr %s (%s) a| ≤ (rinN.getD a 0 : ℝ) / 2 ^ %s.S := by' % (sy, sy, cv, KR),
          '  have h := (rowRin_split check_row_rin).1', '  have h2 := (rowRin_split check_row_rin).2', '  rw [envR_eq, envM_eq, YR_eq, YM_eq] at h h2', '  exact chart_loc1 ' + arg,
          '    10 6 hwf hout prog_ok out_len h rinN h2 q y hy hz', '', 'end C7T.%s' % name, '', '#print axioms C7T.%s.tube' % name, '#print axioms C7T.%s.loc' % name]
    return L


def bundle(b):
    """b: a line of the tables.  Returns {module: text} for the bundle and, in the light forms, the module with the short definitions.
    form 0: the bundle holds its data; form 1: light module C7L.T.., test rowRinF (rowRinL for kits without the fast check); form 2: light module C7L.L.., test rowRinT over registers in a tree"""
    fam, form, C, tubes = b['family'], b['form'], {}, []
    for n, (box, order, x) in enumerate(b['tubes']):
        ch = chart(fam, tuple(order), b['kind'])
        c = ch.certificate([float(Fraction(a)) for a in box[:3]], [float(Fraction(a)) for a in box[3:]], [complex(*z) for z in x])
        if c is not None: tubes.append(('T%sC%06d' % (fam, b['first'] + n), c, ch))         # a box without a certificate keeps its number and gives no tube
    name, N = b['name'], CHARTS[fam]['unknowns']
    dec, long = str, lambda v: str(v) if v < 10 ** 18 else 'nat_lit 0x%x' % v
    lightmod = 'L' + name[1:] if form == 2 else name
    body, short_defs, kits = [], [], set()
    for t, c, ch in tubes:
        KR, KM, light = 'K%d' % ch.LR, 'K%d' % ch.LM, None
        kits |= {KR, KM}
        if form:
            V = values_of(c, ch, long)
            defs = ['noncomputable def %s : %s := %s' % (n, short(ty), V[n]) for n, ty in BIG]
            fast = ch.LR in FAST and ch.LM in FAST
            data = ' '.join('C7L.%s.%s' % (t, n) for n in ARGS)
            eq = '  (PKL.rowRinL_eq %s %s %s_lok %s_lok 10 6 96 %s %d C7L.Ch%s.body C7L.Ch%s.outB).symm.trans' % (KR, KM, KR, KM, data, N, fam, fam)
            if form == 1:
                kit = lambda K: 'C7L.KitK12.kitF_K12' if K == 'K12' else 'PKL.Fast.kitF_%s' % K
                ok = 'theorem ok : %s %s %s 10 6 96 %s %d ' % ('rowRinF' if fast else 'rowRinL', KR, KM, ' '.join(ARGS), N) + ('C7L.Cse%s.prog2 C7L.Cse%s.out2' if fast else 'C7L.Ch%s.body C7L.Ch%s.outB') % (fam, fam) + ' = true := by decide +kernel'
                short_defs += ['namespace C7L.%s' % t, ''] + defs + ['', ok, '', 'end C7L.%s' % t, '']
                pr = '(PKL.Fast.rowRinL_of_F 10 6 96 %s %d %s %s C7L.Cse%s.cse C7L.%s.ok)' % (data, N, kit(KR), kit(KM), fam, t) if fast else 'C7L.%s.ok' % t
            else:
                ok = 'theorem ok : rowRinT %s %s 10 6 96 %s %d C7L.Cse%s.prog2 C7L.Cse%s.out2 = true := by decide +kernel' % (KR, KM, ' '.join(ARGS), N, fam, fam)
                short_defs += ['namespace C7L.%s' % t] + defs + [ok, 'end C7L.%s' % t, '']
                pr = '(PKL.Fast.rowRinL_of_T 10 6 96 %s %d PKL.Fast.kitF_%s PKL.Fast.kitF_%s C7L.Cse%s.cse C7L.%s.ok)' % (data, N, KR, KM, fam, t)
            light = (form == 1, [eq, '    ' + pr])
        body += tube_text(t, c, ch, b['label'], light)
    imp = ['PK2.XGMixV1', 'MixTMKitLok192V1', 'C7T.Ch%sV1' % fam, 'PK2.XGSingleV1', 'PK2.XGLocS1'] + (['PK2.StdPcsV1'] if any(standard(c['pcs']) and ch.LR in (8, 10, 12) for _, c, ch in tubes) else [])
    imp = ['import ' + m for m in imp]
    if form == 1: imp += ['import PKL.Bridge2', 'import PKLF.KitsV1', 'import C7L.ProgOKV1'] + (['import C7L.KitK12'] if 'K12' in kits else []) + ['import C7L.Ch%s' % fam, 'import C7L.Cse%s_ok' % fam, 'import C7L.' + name]
    if form == 2: imp += ['import PKL.Bridge2', 'import PKLF.KitsV1', 'import C7L.TreeH1', 'import C7L.Ch%s' % fam, 'import C7L.Cse%s_ok' % fam, 'import C7L.' + lightmod] + (['import C7L.KitK12V1'] if 'K12' in kits else [])
    first, last = b['first'], b['first'] + len(b['tubes']) - 1
    head = W['bundle'] % (name + (' (light form, check in C7L.%s)' % lightmod if form == 2 else ''), fam, first, fam, last, fam, CHARTS[fam]['source'], fam)
    C['C7T.' + name] = '\n'.join(imp + OPTIONS + [head] + body) + '\n'
    if form == 1: C['C7L.' + name] = '\n'.join(['import PKLF.FastV3', 'import C7L.Ch%s' % fam, 'import C7L.Cse%s' % fam, ''] + OPTIONS + ['', W['light1'] % (name, name), '', 'open MixTM5 MixTMKitsW192 PKL PKL.Fast', ''] + short_defs)
    if form == 2: C['C7L.' + lightmod] = '\n'.join(['import C7L.TreeV1', 'import C7L.Cse%s' % fam, ''] + OPTIONS + ['', W['light2'] % (lightmod, tubes[0][0], tubes[-1][0]), '', 'open MixTM5 MixTMKitsW192 PKL PKL.Fast', ''] + short_defs) + '\n'
    return C


# ---------------------------------------------------------------------------------------------- tables, calls
CHARTS = json.load(open(os.path.join(DATA, 'charts.json')))
_charts = {}


def chart(*key):
    if key not in _charts:
        if len(_charts) > 24: _charts.clear()
        _charts[key] = Chart(*key)
    return _charts[key]


def lines(fam):
    with lzma.open(os.path.join(DATA, 'tubes', fam + '.xz'), 'rt') as f:
        for l in f: yield l


def modules_of(b):
    return ['C7T.' + b['name']] + (['C7L.' + b['name']] if b['form'] == 1 else ['C7L.L' + b['name'][1:]] if b['form'] == 2 else [])


def small():
    """the texts that lie in the folder as they are"""
    d = os.path.join(DATA, 'small')
    return {'%s.%s' % (k, f[:-5]): os.path.join(d, k, f) for k in sorted(os.listdir(d)) for f in sorted(os.listdir(os.path.join(d, k)))}


def bundle_of(module):
    """family and name of the bundle that gives a module"""
    m = re.fullmatch(r'C7[TL]\.[TL](\w+?)B(\d+)', module)
    return (m.group(1), 'T%sB%s' % m.groups()) if m and m.group(1) in CHARTS and os.path.exists(os.path.join(DATA, 'tubes', m.group(1) + '.xz')) else (None, None)


def put(out, module, text):
    p = os.path.join(out, module.replace('.', '/') + '.lean')
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p + '.part', 'w', encoding='utf-8') as f: f.write(text)
    os.replace(p + '.part', p)


def work(jobs, out, sums, wanted):
    """a share of the bundles in this process"""
    good = bad = 0
    for l in jobs:
        for m, t in bundle(json.loads(l)).items():
            if wanted is not None and m not in wanted: continue
            if sums is None: put(out, m, t); good += 1; continue
            if m not in sums: continue
            if hashlib.sha256(t.encode()).hexdigest() == sums[m]: good += 1
            else: bad += 1; print('OTHER', m, flush=True)
    print('texts', good, 'other', bad, flush=True)
    return bad > 0


def run(jobs, out, sums, wanted, lanes):
    """gives each of LANES processes a share of the bundles"""
    if lanes < 2 or len(jobs) < 2: return work(jobs, out, sums, wanted)
    P = []
    for n in range(min(lanes, len(jobs))):
        with tempfile.NamedTemporaryFile('w', suffix='.json', delete=False) as f: json.dump({'jobs': jobs[n::lanes], 'out': out, 'sums': sums, 'wanted': wanted and sorted(wanted)}, f)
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
        return work(j['jobs'], j['out'], j['sums'], None if j['wanted'] is None else set(j['wanted']))
    fams = sorted(f[:-3] for f in os.listdir(os.path.join(DATA, 'tubes')))
    if a == ['--names']:
        for f in fams:
            for l in lines(f): print('\n'.join(modules_of(json.loads(l))))
        print('\n'.join(small()))
        return 0
    wanted, lanes = None, 1
    if a[0] == '--all': out, lanes = a[1], int(a[2])
    elif a[0] == '--list': wanted, out, lanes = [m for m in open(a[1]).read().split('\n') if m], a[2], int(a[3])
    else: wanted, out = [a[0]], a[1]
    need, sm = {}, small()
    for m in (sm if wanted is None else [m for m in wanted if m in sm]):
        x = open(sm[m], encoding='utf-8').read()
        if sums is None: put(out, m, x)
        elif m in sums: print('SMALL' if hashlib.sha256(x.encode()).hexdigest() == sums[m] else 'OTHER', m)
    for m in wanted or []:
        if m in sm: continue
        f, n = bundle_of(m)
        if f is None: print('not in the tables:', m); continue
        need.setdefault(f, set()).add(n)
    jobs = [l for f in (fams if wanted is None else sorted(need)) for l in lines(f) if wanted is None or re.match(r'\{"name": "(\w+)"', l).group(1) in need[f]]
    if not jobs: return 0
    for n in ('row_test', 'numbers'): library(n)                       # compiled once, before the processes start
    if trial() != W['trial']:
        print('STOP: the C compiler or the C library of this machine changes the last digits of numbers.c; the texts would not have the published sums', file=sys.stderr)
        return 3
    if sums is not None: sums = {m: sums[m] for l in jobs for m in modules_of(json.loads(l)) if m in sums}
    return run(jobs, out, sums, None if wanted is None else set(wanted), lanes)


if __name__ == '__main__':
    if len(sys.argv) < 2: sys.exit(__doc__)
    sys.exit(main(sys.argv[1:]))
