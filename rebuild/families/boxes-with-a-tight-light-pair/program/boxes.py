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
"""boxes.py OUT GROUP CELLS.jsonl [BOX ...]     the Lean texts PK2.<GROUP>C<nnnn> of all boxes of a group, or of the named ones, at OUT/PK2/<box>.lean

THE MATHEMATICS.  The chart (rows_kprime_v1.py) has twelve equations in twelve complex unknowns and three real parameters.  For a box of the parameters a text holds
  centre    twelve polynomials of degree 8 in the parameters: the approximate solution over the box,
  inverse   12 x 12 polynomials of degree 3: an approximate inverse of the derivative,
  radN      radii (12 for the real parts, 12 for the imaginary parts) inside which the equations have exactly one solution for every point of the box,
  rinN      smaller radii in which this solution lies.
The polynomials are fitted in double precision to the solutions at 11^3 Chebyshev nodes, found by Newton's method from ONE start value, and rounded to whole multiples of
2^-64.  The radii come from a test in whole numbers (row_test.c) that Lean's kernel repeats.  So a text is a function of the box and the start value; these stand in the
tables (data/cells.tar.xz).

LAST DIGITS.  The files were made with numpy; its linear algebra adds up in an order that depends on the processor.  numbers.c does every such step in the order of the
machine that made the files, and data/fit.xz holds the constant matrices of the fit.  So the texts are the same byte for byte on every machine with ordinary double
precision.  Needed: Python 3.8 or newer without packages, and the two C programs as libraries in the folder BOX_LIBS (make.py puts them there)."""
import ctypes, hashlib, json, lzma, math, os, struct, sys
from fractions import Fraction

getattr(sys, 'set_int_max_str_digits', lambda n: None)(0)
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import chart_program as C

S, FIELD = 64, 96                             # numbers are whole multiples of 2^-S; a coefficient takes FIELD bits of a packed number
N, DC, DY, LR, LM = 12, 8, 3, 10, 6           # unknowns; degrees of centre and inverse; orders of the test for the equations and for the slopes
FORM, PIECE = 0, 128                          # order of the steps in numbers.c, numbers added up in one piece
OPS = dict(var=0, cst=1, add=2, sub=3, mul=4, neg=5, kmul=6, pow=7, cstD=8)
Doubles = lambda v: (ctypes.c_double * len(v))(*v)
Ints = lambda v: (ctypes.c_int * len(v))(*v)
Longs = lambda v: (ctypes.c_int64 * len(v))(*v)
TRIAL = 'b427f422ac8e07f7'                    # the sum that trial() gives when the C compiler keeps the order of the steps


def libraries():
    d = os.environ['BOX_LIBS']
    a, b = ctypes.CDLL(os.path.join(d, 'numbers.so')), ctypes.CDLL(os.path.join(d, 'row_test.so'))
    b.pk2_mem.restype, b.pk2_mem.argtypes = ctypes.c_void_p, [ctypes.c_size_t]
    return a, b, b.pk2_mem(1 << 30)


def trial(num):
    """does numbers.c, as this machine's compiler built it, keep the order of the operations?  Small systems, all numbers of the results in one sum"""
    h, a = hashlib.sha256(), [((k * k * 7919 + 31 * k + 13) % 10007) / 10007 - .5 for k in range(600)]
    for n in (6, 7, 12, 16):
        o = (ctypes.c_double * (2 * n * n))()
        num.inverse(1, n, Doubles(a[:2 * n * n]), o, FORM)
        h.update(struct.pack('<%dd' % len(o), *o))
    for n in (12, 14, 24):
        o = Doubles(a[-n:])
        num.solution(n, Doubles(a[:n * n]), o, FORM)
        h.update(struct.pack('<%dd' % n, *o))
    return h.hexdigest()[:16]


def monos(d):
    """monomials in three variables up to degree d, in the order of the texts"""
    return [(k - i, i - j, j) for k in range(d + 1) for i in range(k + 1) for j in range(i + 1)]


def monos_fit(d):
    """the same monomials in the order of the rows of the matrices of the fit"""
    return [(a, b, g - a - b) for g in range(d + 1) for a in range(g + 1) for b in range(g - a + 1)]


def packed(digits):
    """whole numbers as fields of one number, lowest first; a field is 2 |v|, plus 1 for a negative v"""
    return sum((2 * abs(v) + (v < 0)) << (FIELD * n) for n, v in enumerate(digits) if v)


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
    def __init__(s):
        s.num, s.test, s.room = libraries()
        if trial(s.num) != TRIAL:
            print('STOP: the C compiler or the C library of this machine changes the last digits of numbers.c; the texts would have other last digits than the published ones', file=sys.stderr)
            sys.exit(3)
        body, s.outs = C.chart(os.path.join(HERE, 'rows_kprime_v1.py'), N)
        prog, out = C.around(N, body, s.outs)
        pq = [(t[1], 0, 0, 0) if t[0] in ('var', 'neg') else (0, 0, t[1], t[2]) if t[0] == 'cst' else (t[3], 0, t[1], t[2]) if t[0] == 'cstD'
              else (t[1], 0, t[2], t[3]) if t[0] == 'kmul' else (t[1], t[2], 0, 0) for t in prog]
        s.prog = (len(prog), Ints([OPS[t[0]] for t in prog]), Ints([a[0] for a in pq]), Ints([a[1] for a in pq]), Longs([a[2] for a in pq]), Longs([a[3] for a in pq]), Ints(out))
        s.fit = {}
        for l in lzma.open(os.path.join(os.path.dirname(HERE), 'data', 'fit.xz'), 'rt'):
            name, m, k, x = l.split()
            s.fit[name] = int(m), int(k), Doubles(struct.unpack('<%dd' % (int(m) * int(k)), bytes.fromhex(x)))
        U = s.fit['U_8']
        s.U = [U[2][3 * i:3 * i + 3] for i in range(U[0])]
        s.U27 = [(u, v, w) for u in (-.9, 0., .9) for v in (-.9, 0., .9) for w in (-.9, 0., .9)]
        s.tsC, s.tsY, s.fitC, s.fitY = monos(DC), monos(DY), monos_fit(DC), monos_fit(DY)
        # the equations for numbers.c, constants worked out beforehand
        K, e = {}, []
        for i, t in enumerate(C.varsP(N + 3) + body):
            o, v = t[0], None
            if o == 'cst': v = complex(t[1], t[2])
            elif o == 'cstD': v = complex(t[1], t[2]) / 2.0 ** t[3]
            elif o in ('add', 'sub', 'mul') and t[1] in K and t[2] in K: v = K[t[1]] + K[t[2]] if o == 'add' else K[t[1]] - K[t[2]] if o == 'sub' else K[t[1]] * K[t[2]]
            elif o == 'neg' and t[1] in K: v = -K[t[1]]
            elif o == 'kmul' and t[1] in K: v = complex(t[2], t[3]) * K[t[1]]
            if v is not None: K[i] = v; e.append((1, 0, 0, v.real, v.imag))
            else: e.append((OPS[o], t[1], t[2] if o in ('add', 'sub', 'mul') else 0, float(t[2]) if o == 'kmul' else 0., float(t[3]) if o == 'kmul' else 0.))
        e = list(zip(*e))
        s.eqs = (len(e[0]), Ints(e[0]), Ints(e[1]), Ints(e[2]), Doubles(e[3]), Doubles(e[4]), N)

    def product(s, name, B, n):
        """a constant matrix times the complex matrix B with n columns, added up in pieces"""
        m, k, a = s.fit[name]
        cut = [0]
        while cut[-1] < k:
            r = k - cut[-1]
            cut.append(cut[-1] + (PIECE if r >= 2 * PIECE else (r // 2 + 3) // 4 * 4 if r > PIECE else r))
        o = (ctypes.c_double * (2 * m * n))()
        if s.num.product(m, k, n, a, B, len(cut), Ints(cut), o): raise MemoryError
        return o

    def newton(s, X, P, its, tol):
        """Newton's method at the points P from the start values X (changed in place); returns the largest value of an equation, or infinity, and the derivatives"""
        res, J = (ctypes.c_double * len(P))(), (ctypes.c_double * (2 * len(P) * N * N))()
        bad = s.num.newton(*s.eqs, len(P), X, Doubles([v for p in P for v in p]), Ints(s.outs), its, ctypes.c_double(tol), res, J, FORM)
        if bad > 1: raise ValueError('newton')
        return math.inf if bad else max(res), J

    def rows(s, what, d, *more):
        """the test in whole numbers: pk2_A norms of the rows of inverse x equations at the centre, pk2_B norms of the rows of 1 - inverse x slopes at given radii"""
        n = N if what == 'pk2_A' else N * N
        o = ctypes.create_string_buffer(16 * n)
        rc = getattr(s.test, what)(LR if what == 'pk2_A' else LM, N, *s.prog, d[0], d[1], DC, d[2], DY, *more, ctypes.c_void_p(s.room), ctypes.c_size_t(1 << 30), o)
        if rc: raise ValueError('range of the test')
        return [int.from_bytes(o.raw[16 * i:16 * i + 16], 'little') for i in range(n)]

    def certificate(s, p0, H, x0):
        """p0, H: middle and half width of the box, x0: start value"""
        n, whole = len(s.U), lambda v: int(round(v * 2 ** S))
        x = Doubles([v for z in x0 for v in z])
        if not s.newton(x, [p0], 30, 1e-15)[0] < 1e-9: raise ValueError('no solution at the middle')
        Z = Doubles(list(x) * 27)
        for t in (.5, 1.): res, _ = s.newton(Z, [[p0[b] + H[b] * t * u[b] for b in range(3)] for u in s.U27], 12, 1e-12)
        if not res <= 1e-6: raise ValueError('no solutions at the 27 nodes')
        Z = s.product('Q_8', s.product('P27', Z, N), N)
        res, J = s.newton(Z, [[p0[b] + H[b] * u[b] for b in range(3)] for u in s.U], 8, 1e-14)
        if not res <= 1e-6 * max(1., max(math.hypot(Z[i], Z[i + 1]) for i in range(0, len(Z), 2))): raise ValueError('no solutions at the nodes')
        Y = (ctypes.c_double * (2 * n * N * N))()
        if s.num.inverse(n, N, J, Y, FORM): raise ValueError('inverse')
        sc, sy = s.product('PC_8', Z, N), s.product('PY_8_3', Y, N * N)
        cen = [[{m: whole(sc[2 * (i * N + l) + q]) for i, m in enumerate(s.fitC)} for q in (0, 1)] for l in range(N)]
        inv = [[[{m: whole(sy[2 * (i * N * N + a * N + j) + q]) for i, m in enumerate(s.fitY)} for q in (0, 1)] for j in range(N)] for a in range(N)]
        unit = [tuple(int(i == b) for i in range(3)) for b in range(3)]
        pcs = [{t: v for t, v in (((0, 0, 0), whole(p0[b])), (unit[b], whole(H[b]))) if v} for b in range(3)]
        n, as_bytes = len(s.tsC), lambda v: b''.join(int(a).to_bytes(16, 'little', signed=True) for a in v)
        co = [w for b in range(3) for w in [pcs[b].get(t, 0) for t in s.tsC] + [0] * n] + [0] * (2 * n * N) + [cen[l][q][t] for l in range(N) for q in (0, 1) for t in s.tsC]
        d = Ints([1] * 3 + [0] * N + [1] * N), as_bytes(co), as_bytes([inv[a][j][q][t] for a in range(N) for j in range(N) for q in (0, 1) for t in s.tsY])
        A = s.rows('pk2_A', d)
        Af, best = [a / 2.0 ** S for a in A] * 2, None
        for f in (1.3, 1.7):
            rad = [1.2 * f * a + 1e-18 for a in Af]
            for _ in range(5):
                R = [max(1, math.ceil(r * 2.0 ** S) + 1) for r in rad]
                B = s.rows('pk2_B', d, as_bytes([R[l] + R[N + l] for l in range(N)]))
                left = [(A[a % N] << S) + sum(B[(a % N) * N + b % N] * R[b] for b in range(2 * N)) for a in range(2 * N)]
                ok, w = all(l < r << S for l, r in zip(left, R)), max(l / (r << S) for l, r in zip(left, R))
                if best is None or w < best[0]: best = w, ok, R, [-(-l >> S) for l in left]
                b = [[B[i * N + j] / 2.0 ** S for j in range(N)] for i in range(N)]
                if ok or not below(b, .5): break
                M = Doubles([(i == j) - b[i % N][j % N] for i in range(2 * N) for j in range(2 * N)])       # 1 - (b b; b b)
                y = Doubles(Af)
                if s.num.solution(2 * N, M, y, FORM): raise ValueError('solution')
                rad = [f * v for v in y]
            if best[1]: break
        if not best[1]: raise ValueError('no radii')
        return dict(cen=cen, inv=inv, rad=best[2], rin=best[3], pcs=pcs)


CHART = 'KPT0RowsV1'
OPEN = 'open MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.KG MixHoTM.Chk MixHoTM.Kill MixTM5 MixTMS MixTMKitsW192 PK2'


def text(n, c, ch, middle, half):
    """the Lean text of box n; c: its certificate; middle, half: the box as it stands in the table"""
    KR, KM = 'K%d' % LR, 'K%d' % LM
    lst = lambda v, sep=', ': '[' + sep.join(v) + ']'
    tri = lambda ts: lst('(%d, %d, %d)' % t for t in ts)
    pair = lambda f, ts: '[(%d, %d)]' % tuple(packed([f[q][t] for t in ts]) for q in (0, 1))
    part = lambda s: ['-- ==== %s%s ====' % (n, s), '', '']
    ns = ['namespace PK2.' + n, '', OPEN, 'open PK2.' + CHART, '']
    IR, IM = '(imix %s %s_lok)' % (KR, KR), '(imix %s %s_lok)' % (KM, KM)
    par, cv = 'parV2 %s wd ts6 tsY pcs parSt lamSt q' % KR, 'cenV %s wd ts6 cenSt q' % KR
    sy = '(progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (%s))' % par
    bx, te = 'inX %s (radR %s radN) (%s)' % (sy, KR, cv), '(tenv1 %s wd ts6 tsY pcs parSt lamSt NX q' % KR
    row = lambda y: 'chartRow NX body outB (Xv1 NX %s %s)) %s %s) i = 0' % (te, y, te, y)
    arg = '%s %s %s_lok %s_lok wd ts6 tsY pcs parSt lamSt cenSt ySt radN NX body outB rfl rfl hcen hpcs hk' % (KR, KM, KR, KM)
    data = [('ts6', 'List (ℕ × ℕ × ℕ)', tri(ch.tsC)), ('tsY', 'List (ℕ × ℕ × ℕ)', tri(ch.tsY)), ('radN', 'List ℕ', lst(map(str, c['rad']))), ('rinN', 'List ℕ', lst(map(str, c['rin']))),
            ('pcs', 'List (List ((ℕ × ℕ × ℕ) × ℤ))', lst([lst('((%d, %d, %d), (%d))' % (t + (v,)) for t, v in sorted(p.items())) for p in c['pcs']], ',\n  ')),
            ('parSt', 'List (List (ℕ × ℕ))', lst(['[]'] * N)), ('lamSt', 'List (List (ℕ × ℕ))', '[]'), ('cenSt', 'List (List (ℕ × ℕ))', lst([pair(p, ch.tsC) for p in c['cen']], ',\n  ')),
            ('ySt', 'List (List (List (ℕ × ℕ)))', lst([lst(pair(p, ch.tsY) for p in r) for r in c['inv']], ',\n  '))]
    L = ['import ' + m for m in ('PK2.XGMixV1', 'MixTMKitLok192V1', 'PK2.' + CHART, 'PK2.XGSingleV1', 'PK2.XGLocS1')]
    L += ['set_option autoImplicit false', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0', '/-! # PK2.%s: chart %s, box centre %s, half-widths %s -/' % (n, CHART, ', '.join(middle), ', '.join(half))]
    L += part('') + ['/-! # PK2.%s (pairKit2, generated by py/emit_lean1_v2.py from tmp_%s.json): one SINGLE-ZERO cell on chart PK2.%s' % (n, n, CHART), '',
          'Program `buildProg1 NX body` (PK2.XGSingleV1); kits `%s` / `%s`; all %d chart rows; Y degree %d. -/' % (KR, KM, N, DY), ''] + ns + [
          'def wd : ℕ := %d' % FIELD, '', 'noncomputable def prog : List Ins := buildProg1 NX body', '', 'noncomputable def out : List ℕ := buildOut1 NX outB', '']
    for d in data: L += ['noncomputable def %s : %s := %s' % d, '']
    L += ['noncomputable def envR : List (XG CT) := genvR2 %s wd ts6 tsY pcs parSt lamSt cenSt' % KR, 'noncomputable def envM : List (XG CT) := genvM2 %s %s %s_lok wd ts6 tsY pcs parSt lamSt cenSt radN %d' % (KR, KM, KM, N),
          'noncomputable def YR : List (List (XG CT)) := gYR %s wd tsY ySt' % KR, 'noncomputable def YM : List (List (XG CT)) := gYM %s %s wd tsY ySt' % (KR, KM), '',
          'def insOKb : Ins → Bool', '  | .pow _ m => decide (2 ≤ m)', '  | _ => true', '', 'theorem progOK_of_b (p : List Ins) (h : p.all insOKb = true) : ProgOK p := by', '  intro ins hins',
          '  have := List.all_eq_true.mp h ins hins', '  cases ins <;> simp_all [insOKb, InsOK]', '', 'end PK2.' + n]
    L += part('K') + ['/-! # PK2.%sK (pairKit2, generated by py/emit_lean1_v2.py): kernel check -/' % n, ''] + ns + ['theorem prog_ok : ProgOK prog := progOK_of_b prog (by decide +kernel)', '',
          'theorem hpcs : ∀ i < pcs.length, inMF %s (pcs.getD i []) = true := by decide +kernel' % KR, '', 'theorem out_len : out.length = %d := by decide +kernel' % N, '', 'end PK2.' + n, '']
    L += ['#print axioms PK2.%s.%s' % (n, x) for x in ('prog_ok', 'hpcs', 'out_len')]
    L += part('R') + ['/-! # PK2.%sR (pairKit2, generated by py/emit_lean1_v2.py): kernel check -/' % n, ''] + ns + ['theorem check_row_rin : rowRinTestG %s.S %d' % (IR, N),
          '    (ANg %s 10 %d YR (resOuts (xopsG %s 10) envR prog out))' % (IR, N, IR), '    (BNg %s 6 %d YM (slopeOuts (xopsG %s 6) %d %d envM prog out)) radN rinN = true := by' % (IM, N, IM, N + 3, N),
          '  decide +kernel', '', 'end PK2.' + n, '', '#print axioms PK2.%s.check_row_rin' % n]
    L += part('T') + ['/-! # PK2.%sT (pairKit2, generated by py/emit_lean1_v2.py): the single-zero tube and inner-location theorems of PK2.%s in CHART terms -/' % (n, n), ''] + ns + [
          'theorem envR_eq : envR = genvR2 %s wd ts6 tsY pcs parSt lamSt cenSt := rfl' % KR, 'theorem envM_eq : envM = genvM2 %s %s %s_lok wd ts6 tsY pcs parSt lamSt cenSt radN NX := rfl' % (KR, KM, KM),
          'theorem YR_eq : YR = gYR %s wd tsY ySt := rfl' % KR, 'theorem YM_eq : YM = gYM %s %s wd tsY ySt := rfl' % (KR, KM), '',
          'theorem hcen : cenSt.length = NX := by decide +kernel', 'theorem hk : pcs.length + parSt.length + lamSt.length = NX + 3 := by decide +kernel', '',
          '/-- **the single-zero tube theorem in chart terms** -/', 'theorem tube (q : ℕ → ℝ) :', '    ∃ y : ℕ → ℂ,', '      (∀ j < NX, %s j (y j)) ∧' % bx, '      (∀ i < NX, %s) ∧' % row('y'),
          "      (∀ y' : ℕ → ℂ, (∀ j < NX, %s j (y' j)) →" % bx, "        (∀ i < NX, %s) → ∀ j < NX, y' j = y j) ∧" % row("y'"),
          '      (∀ a < 2 * NX, |zr %s y a - zr %s (%s) a| < radR %s radN a) := by' % (sy, sy, cv, KR), '  have h := (rowRin_split check_row_rin).1', '  rw [envR_eq, envM_eq, YR_eq, YM_eq] at h',
          '  exact chart_tube1 ' + arg, '    10 6 hwf hout prog_ok out_len h q', '', '/-- **inner location: every box zero of ALL chart rows lies in the inner box `rinN`** -/', 'theorem loc (q : ℕ → ℝ) (y : ℕ → ℂ)',
          '    (hy : ∀ j < NX, %s j (y j))' % bx, '    (hz : ∀ i < NX, %s) :' % row('y'), '    ∀ a < 2 * NX, |zr %s y a - zr %s (%s) a| ≤ (rinN.getD a 0 : ℝ) / 2 ^ %s.S := by' % (sy, sy, cv, KR),
          '  have h := (rowRin_split check_row_rin).1', '  have h2 := (rowRin_split check_row_rin).2', '  rw [envR_eq, envM_eq, YR_eq, YM_eq] at h h2', '  exact chart_loc1 ' + arg,
          '    10 6 hwf hout prog_ok out_len h rinN h2 q y hy hz', '', 'end PK2.' + n, '', '#print axioms PK2.%s.tube' % n, '#print axioms PK2.%s.loc' % n]
    return '\n'.join(L) + '\n'


def main(out, group, file, names):
    ch, k = Chart(), 0
    os.makedirs(os.path.join(out, 'PK2'), exist_ok=True)
    for l in open(file):
        for middle, half, x, _, order in json.loads(l)['cells']:
            n = '%sC%04d' % (group, k)
            k += 1
            if names and n not in names: continue
            assert tuple(order) == (DC, DY, LR, LM)
            c = ch.certificate([float(Fraction(a)) for a in middle], [float(Fraction(a)) for a in half], x)
            with open(os.path.join(out, 'PK2', n + '.lean'), 'w', encoding='utf-8') as f: f.write(text(n, c, ch, middle, half))


if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2], sys.argv[3], set(sys.argv[4:]))
