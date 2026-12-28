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
"""tubes.py: certificates of tubes, computed anew digit for digit.

THE MATHEMATICS.  The equations of a chart have N complex unknowns and three real parameters (t, x, y).  A tube is a box of the parameters together with
  centre    N polynomials in the parameters, the approximate solution over the box,
  inverse   N x N polynomials, an approximate inverse of the derivative,
  radN      radii (real and imaginary parts) inside which the equations have exactly one solution for every parameter of the box.
The polynomials are fitted in double precision to the solutions at (DC + 3)^3 Chebyshev nodes, found by Newton's method from ONE start value, and rounded to whole
multiples of 2^-64.  The radii are not computed here: they stand in data/radii/<place>.tsv.zst, the numbers of the published texts, and Lean's kernel tests them.
So the polynomials of a tube are a function of the chart, the box, the orders and the start value.
CHARTS (data/charts.json)  F, H: seven unknowns, one solution of moderate or of large size;  Fp: twelve unknowns, half sums and half differences of two solutions that
come close to each other, so that the pair is ONE regular zero.
DIGITS.  The searches ran on three kinds of processors, whose matrix libraries add in different orders: kind 1 = AMD with AVX-512, 2 = Intel with AVX-512, 3 = processors
with AVX2 only.  numbers.c holds these orders written out, data/fit.xz the constant matrices of the fit for each kind; so every machine gives the same bytes."""
import ctypes, hashlib, json, lzma, math, os, shutil, struct, subprocess, sys, tempfile
from fractions import Fraction as Q

sys.set_int_max_str_digits(0)
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), 'data')
S = 64                              # all numbers in the texts are whole multiples of 2^-S
FIELD = 96                          # bits of one coefficient in a packed number
KINDS = {'1': (0, 256), '2': (0, 128), '3': (1, 192)}     # kind of digits: form of the linear algebra (0: AVX-512, 1: AVX2), numbers added up in one piece
CHARTS = json.load(open(os.path.join(DATA, 'charts.json')))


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


OPS = dict(var=0, cst=1, add=2, sub=3, mul=4, neg=5, kmul=6, pow=7, cstD=8)
_lib = {}
Doubles = lambda v: (ctypes.c_double * len(v))(*v)
Ints = lambda v: (ctypes.c_int * len(v))(*v)


def library(name):
    """a C program of this folder, compiled at the first call; TUBE_LIB = a folder that holds NAME.so already"""
    if name not in _lib:
        d = os.environ.get('TUBE_LIB') or os.path.join(tempfile.gettempdir(), 'tubes_%s' % getattr(os, 'getuid', lambda: 0)())
        so = os.path.join(d, name + '.so')
        if not os.path.exists(so):
            os.makedirs(d, exist_ok=True)
            t = '%s.%d' % (so, os.getpid())
            for own in (['-march=native'], []):                            # the processor's own instructions: speed, not digits
                if not shutil.which(os.environ.get('CC', 'cc')): sys.exit('a C compiler is needed: cc, or CC=.. with its name')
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

    def certificate(s, p0, H, x0):
        """p0, H: middle and half width of the box; x0: start value.  Returns dict(cen, inv: whole coefficients of the polynomials, real and imaginary part, in the order of the texts;
        box: middle and half width in units of 2^-64), or None.  The radii are not computed: they stand in data/radii (make_files.py)"""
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
        cen = [[[cen[l][q][t] for t in s.tsC] for q in (0, 1)] for l in range(N)]; inv = [[[[inv[a][j][q][t] for t in s.tsY] for q in (0, 1)] for j in range(N)] for a in range(N)]
        return dict(chart=s.name, order=s.order, p0=list(p0), H=list(H), cen=cen, inv=inv, box=[(pcs[b].get((0, 0, 0), 0), pcs[b].get(unit[b], 0)) for b in range(3)])

    def value(s, cert, q):
        """values of the centre polynomials of a certificate at a point q of the unit box: the start of a piece.  The order of the additions counts for the last digits (numbers.c)"""
        p = [cert['p0'][i] + cert['H'][i] * q[i] for i in range(3)]; u = [(p[i] - cert['p0'][i]) / cert['H'][i] for i in range(3)]; w = [[1.] * 3]
        for _ in range(s.order[0]): w.append([x * y for x, y in zip(w[-1], u)])
        m = Doubles([w[t[0]][0] * w[t[1]][1] * w[t[2]][2] for t in s.tsC]); T = 2.0 ** S; n = len(s.tsC); c = Doubles([float(cert['cen'][l][q_][i]) / T for i in range(n) for l in range(s.N) for q_ in (0, 1)]); o = (ctypes.c_double * (2 * s.N))()
        library('numbers').at_point(n, s.N, m, c, o); return [complex(o[2 * l], o[2 * l + 1]) for l in range(s.N)]


# ---------------------------------------------------------------------------------------------- tubes and their pieces
_charts = {}


def chart(name, order, kind):
    if (name, order, kind) not in _charts: _charts[name, order, kind] = Chart(name, order, kind)
    return _charts[name, order, kind]


def cbrt(fr):
    def r(n):
        a = int(round(abs(n) ** (1.0 / 3.0)))
        for b in (a - 1, a, a + 1, a + 2):
            if b >= 0 and b ** 3 == abs(n): return b if n >= 0 else -b
        raise ValueError('no cube')
    return Q(r(fr.numerator), r(fr.denominator))


def half(c, h, ax, k):
    """lower (k = 0) or upper half of a box; the first axis, t = s^3, is cut at the cube of the middle of s"""
    lo, hi = c[ax] - h[ax], c[ax] + h[ax]; m = ((cbrt(lo) + cbrt(hi)) / 2) ** 3 if ax == 0 else c[ax]; lo, hi = (lo, m) if k == 0 else (m, hi)
    c, h = list(c), list(h); c[ax], h[ax] = (lo + hi) / 2, (hi - lo) / 2; return c, h


def widened(c, h):
    """the same box with the middle of t rounded to a double: the half width grows by this rounding, up to the next multiple of 2^-64"""
    m = Q(float(c[0])); return [m] + list(c[1:]), [Q(math.ceil((h[0] + abs(c[0] - m)) * 2 ** S), 2 ** S)] + list(h[1:])


def tube(kind, name, order, c, h, x):
    """certificate over the box c +- h (fractions) from the start x, or None"""
    e = chart(name, order, kind).certificate([float(v) for v in c], [float(v) for v in h], x)
    if e: e.update(c=c, h=h)
    return e


def piece(kind, whole_, halves, axes):
    """a piece of a tube: the box cut as many times as halves has digits (a w behind the axes: then widened), the search from the value of the whole tube's polynomials in its middle"""
    c, h = whole_['c'], whole_['h']
    for k, ax in zip(halves, axes): c, h = half(c, h, int(ax), int(k))
    if axes.endswith('w'): c, h = widened(c, h)
    q = [float((c[i] - whole_['c'][i]) / whole_['h'][i]) for i in range(3)]; return tube(kind, whole_['chart'], whole_['order'], c, h, chart(whole_['chart'], whole_['order'], kind).value(whole_, q))


# ---------------------------------------------------------------------------------------------- tubes whose search is not repeated
def near(f):
    """a tube from the constant terms of its text: chart, orders, box in units of 2^-64, start (kind 1).  Its numbers differ from the text's only in the last digits, or None"""
    ch, o, bx, x = f; bx = [int(v) for v in bx.split()]; x = [float(v) for v in x.split(';')[0].split(',')]
    try: return tube('1', ch, tuple(int(v) for v in o.split(',')), [Q(v, 2 ** S) for v in bx[::2]], [Q(v, 2 ** S) for v in bx[1::2]], [complex(a, b) for a, b in zip(x[::2], x[1::2])])
    except (ValueError, ZeroDivisionError): return None


def corrected(f):
    """the tube of a row of data/numbers: near() plus the corrections of every coefficient of the centre and of the inverse (empty = 0); its radii stand in data/radii"""
    ch, o, bx, x, c = f; o = tuple(int(v) for v in o.split(',')); N = CHARTS[ch]['unknowns']; nC, nY = len(monos(o[0])), len(monos(o[1])); e = None if x.endswith(';none') else near(f[:4]); c = [int(v) if v else 0 for v in c.split(' ')]; bx = [int(v) for v in bx.split()]
    if e is None: e = dict(cen=[[[0] * nC, [0] * nC] for _ in range(N)], inv=[[[[0] * nY, [0] * nY] for _ in range(N)] for _ in range(N)])
    i = iter(c); cen = [[[v + next(i) for v in q] for q in u] for u in e['cen']]; inv = [[[[v + next(i) for v in q] for q in z] for z in r] for r in e['inv']]
    return dict(chart=ch, order=o, box=list(zip(bx[::2], bx[1::2])), cen=cen, inv=inv)
