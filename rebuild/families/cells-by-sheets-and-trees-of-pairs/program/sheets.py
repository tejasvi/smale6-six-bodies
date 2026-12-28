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
"""sheets.py: the files S0, S1, .. of a cell out of their table, in plain Python.

One leaf is 455 whole numbers k standing for k / 2^80:  4 for its box | 7 x 21 for the polynomial of its zero (ten complex coefficients and an
error bound, here always 0) | 7 x 7 x 3 complex numbers for the inverse of the derivative, linear in the box | two radii | seven scales | a kind.
Kept of a leaf: the step from the box before, the last digits of the zero (Newton's method started from the leaf before, or from rough values,
gives the others), the two radii, the kind, the scales where they are not simply the absolute values of the zero, and, for zeros that are their own
mirror image, some bits of the rounding noise in parts that would be 0 without rounding, or single corrections. All other numbers are computed."""
import math
from small_inverse import fma, inverse, product
from zeros import SC, BL, FINE, before, by_signs, centre, i80, newton, order, start, two, zero_ints, mul, neg

HB = 32; Q = (0, 8, 16, 24, 32)
STEP = {0: 0, 1: 98, 2: 112, 3: 126, 4: 140, 5: 154, 6: 168, 7: 182, 8: 196, 9: 210, 11: 224, 12: 322}      # number of the first entry of every step
TERMS = [[(0, 0)], [(0, 1), (1, 0)], [(0, 2), (2, 0)], [(0, 3), (1, 1), (3, 0)], [(0, 4), (1, 2), (2, 1), (4, 0)], [(0, 5), (2, 2), (5, 0)], [(0, 6), (1, 3), (3, 1), (6, 0)],
         [(0, 7), (1, 4), (2, 3), (3, 2), (4, 1), (7, 0)], [(0, 8), (1, 5), (2, 4), (4, 2), (5, 1), (8, 0)], [(0, 9), (2, 5), (5, 2), (9, 0)]]


def pmul(a, b):
    """product of two polynomials in the two parameters, terms 1, u, v, u^2, uv, v^2, u^3, u^2 v, u v^2, v^3, cut off at 3, 6 or 10 terms"""
    r = []
    for T in TERMS[:len(a)]:
        i, j = T[0]; x, y = a[i], b[j]; p = x[0] * y[0] - x[1] * y[1]; q = x[0] * y[1] + x[1] * y[0]
        for i, j in T[1:]: x, y = a[i], b[j]; p += x[0] * y[0] - x[1] * y[1]; q += x[0] * y[1] + x[1] * y[0]
        r.append((p, q))
    return r


def padd(a, b): return [(x[0] + y[0], x[1] + y[1]) for x, y in zip(a, b)]
def psub(a, b): return [(x[0] - y[0], x[1] - y[1]) for x, y in zip(a, b)]
def pneg(a): return [(-x[0], -x[1]) for x in a]
def prl(r, a): return [(r * x[0], r * x[1]) for x in a]
def pti(a): return [(-x[1], x[0]) for x in a]
def cst(c, n): return [c] + [(0.0, 0.0)] * (n - 1)


def equations(z, x2, x3):
    """the seven equations on polynomials of 3, 6 or 10 terms"""
    n = len(x2); I, M, four, one = cst((0.0, 1.0), n), cst((0.0, -1.0), n), cst((4.0, 0.0), n), cst((1.0, 0.0), n); W2, W3, v02, v12, v03, v13, v23 = z
    q02, q12, q03, q13, q23 = pmul(v02, v02), pmul(v12, v12), pmul(v03, v03), pmul(v13, v13), pmul(v23, v23)
    a, b, c, d, e = pmul(q02, v02), pmul(q12, v12), pmul(q03, v03), pmul(q13, v13), pmul(q23, v23)
    F0 = padd(pmul(q02, pmul(psub(I, x2), psub(I, W2))), four); F1 = padd(pmul(q12, pmul(psub(M, x2), psub(M, W2))), four)
    F2 = padd(pmul(q03, pmul(psub(I, x3), psub(I, W3))), four); F3 = padd(pmul(q13, pmul(psub(M, x3), psub(M, W3))), four)
    F4 = padd(pmul(q23, pmul(psub(x2, x3), psub(W2, W3))), four)
    A = padd(psub(psub(W2, W3), x2), x3); iB = pti(psub(pmul(x3, W2), pmul(x2, W3))); d0 = prl(0.5, psub(A, iB)); d1 = prl(0.5, padd(A, iB)); N = psub(pmul(d1, a), pmul(d0, b))
    F5 = psub(pmul(d1, psub(a, c)), pmul(d0, psub(b, d))); F6 = psub(pmul(iB, psub(pmul(a, d), e)), pmul(N, psub(psub(padd(a, d), e), one)))
    return F0, F1, F2, F3, F4, F5, F6


def slopes(z, x2, x3):
    """the parts of the derivative that are linear in the box (coefficients of u and of v)"""
    W2, W3, v02, v12, v03, v13, v23 = [t[:3] for t in z]; x2, x3 = x2[:3], x3[:3]; o = (0.0, 0.0); I, M, one = cst((0.0, 1.0), 3), cst((0.0, -1.0), 3), cst((1.0, 0.0), 3)
    I2, M2, I3, M3, x23 = psub(I, x2), psub(M, x2), psub(I, x3), psub(M, x3), psub(x2, x3)
    L02, L12, L03, L13, L23 = pmul(I2, psub(I, W2)), pmul(M2, psub(M, W2)), pmul(I3, psub(I, W3)), pmul(M3, psub(M, W3)), pmul(x23, psub(W2, W3))
    q02, q12, q03, q13, q23 = pmul(v02, v02), pmul(v12, v12), pmul(v03, v03), pmul(v13, v13), pmul(v23, v23)
    a, b, c, d, e = pmul(q02, v02), pmul(q12, v12), pmul(q03, v03), pmul(q13, v13), pmul(q23, v23)
    A = padd(psub(psub(W2, W3), x2), x3); iB = pti(psub(pmul(x3, W2), pmul(x2, W3))); d0 = prl(0.5, psub(A, iB)); d1 = prl(0.5, padd(A, iB)); N = psub(pmul(d1, a), pmul(d0, b))
    S = psub(psub(padd(a, d), e), one); g = psub(pmul(a, d), e); ix2, ix3 = pti(x2), pti(x3)
    e12 = prl(0.5, padd(one, ix3)); e02 = prl(0.5, psub(one, ix3)); e13 = prl(0.5, psub(pneg(one), ix2)); e03 = prl(0.5, padd(pneg(one), ix2)); k2, k3 = ix3, pneg(ix2)
    n2 = psub(pmul(e12, a), pmul(e02, b)); n3 = psub(pmul(e13, a), pmul(e03, b)); t02, t12, t03, t13, t23 = [prl(3.0, q) for q in (q02, q12, q03, q13, q23)]; t = pmul(q23, x23)
    J = [[None] * 7 for _ in range(7)]
    J[0][0] = pneg(pmul(q02, I2)); J[0][2] = pmul(prl(2.0, v02), L02); J[1][0] = pneg(pmul(q12, M2)); J[1][3] = pmul(prl(2.0, v12), L12)
    J[2][1] = pneg(pmul(q03, I3)); J[2][4] = pmul(prl(2.0, v03), L03); J[3][1] = pneg(pmul(q13, M3)); J[3][5] = pmul(prl(2.0, v13), L13)
    J[4][0] = t; J[4][1] = pneg(t); J[4][6] = pmul(prl(2.0, v23), L23)
    J[5][0] = psub(pmul(e12, psub(a, c)), pmul(e02, psub(b, d))); J[5][1] = psub(pmul(e13, psub(a, c)), pmul(e03, psub(b, d)))
    J[5][2] = pmul(d1, t02); J[5][3] = pneg(pmul(d0, t12)); J[5][4] = pneg(pmul(d1, t03)); J[5][5] = pmul(d0, t13)
    J[6][0] = psub(pmul(k2, g), pmul(n2, S)); J[6][1] = psub(pmul(k3, g), pmul(n3, S)); J[6][2] = pmul(psub(psub(pmul(iB, d), pmul(d1, S)), N), t02); J[6][3] = pmul(pmul(d0, S), t12)
    J[6][5] = pmul(psub(pmul(iB, a), N), t13); J[6][6] = pmul(psub(N, iB), t23)
    return [[[(J[i][j][k] if J[i][j] else o) for j in range(7)] for i in range(7)] for k in (1, 2)]


def times(Y, v, sky):
    """Y v for seven rows and columns, as the matrix library of the makers formed it: four entries in two lanes with fused steps, the other three one after the other"""
    out = []; v0, v1, v2, v3, v4, v5, v6 = v
    for r in Y:
        a, b, c, d = r[0], r[1], r[2], r[3]
        p = fma(c[0], v2[0], a[0] * v0[0]) - fma(c[1], v2[1], a[1] * v0[1]); q = fma(c[0], v2[1], a[0] * v0[1]) + fma(c[1], v2[0], a[1] * v0[0])
        p += fma(d[0], v3[0], b[0] * v1[0]) - fma(d[1], v3[1], b[1] * v1[1]); q += fma(d[0], v3[1], b[0] * v1[1]) + fma(d[1], v3[0], b[1] * v1[0]); s = t = 0.0
        for x, y in ((r[4], v4), (r[5], v5), (r[6], v6)):
            if sky: s += fma(x[0], y[0], -(x[1] * y[1])); t += fma(x[0], y[1], x[1] * y[0])
            else: s += x[0] * y[0] - x[1] * y[1]; t += x[0] * y[1] + x[1] * y[0]
        out.append((p + s, q + t))
    return out


def size(x, y):                      # sqrt(x^2 + y^2) as the C library of the makers gave it
    x, y = abs(x), abs(y); a, b = (y, x) if x < y else (x, y)
    if b <= a * 2.0 ** -54: return a + b
    return math.sqrt(fma(b + b, a, (a - b) * (a - b))) if b + b >= a else math.sqrt(fma(a, a, b * b))


def scales(z): return [max(1, i80(max(size(x, y), 0.1))) for x, y in z]


def model(zm, b, sky, fix):
    """polynomial of order 3 of the zero over the box b, and the approximate inverse Y0 + Y1 u + Y2 v. fix(step, rows): corrects the numbers of a step before the next one uses them"""
    o = (0.0, 0.0); x2c, hw2, x3c, hw3 = b; Y0 = inverse(centre(zm, x2c, x3c)[1], sky); fix(0, Y0)
    x2 = [(x2c, 0.0), (hw2, 0.0)] + [o] * 8; x3 = [(x3c, 0.0), o, (hw3, 0.0)] + [o] * 7; z = [[p] + [o] * 9 for p in zm]
    for n, new in ((3, (1, 2)), (6, (3, 4, 5)), (10, (6, 7, 8, 9))):
        F = equations([r[:n] for r in z], x2[:n], x3[:n])
        for k in new:
            w = [[neg(p)] for p in times(Y0, [f[k] for f in F], sky)]; fix(k, w)
            for i in range(7): z[i][k] = w[i][0]
    Y = [Y0]
    for step, J in zip((11, 12), slopes(z, x2, x3)): A = [[neg(p) for p in r] for r in product(product(Y0, J, sky), Y0, sky)]; fix(step, A); Y.append(A)
    return z, Y


def corrector(todo):                 # todo: step -> [(entry, value, in units of the last place)]
    def fix(step, A):
        for e, v, u in todo.get(step, ()):
            k = e >> 1; n = len(A[0]); x = list(A[k // n][k % n]); t = i80(x[e & 1]); x[e & 1] = float(t + (v << max(0, abs(t).bit_length() - 53) if u else v)) * 2.0 ** -80; A[k // n][k % n] = tuple(x)
    return fix


def small(z, zeros_too): return [a for a in range(14) if abs(z[a]) < 1 << 53 and (zeros_too or z[a])]


def decode(n, s, sky):               # number of leaves, streams -> the leaves, 455 whole numbers each
    R = []; box = []; rad = (0, 0)
    for i in range(n):
        j = before(i); pb = box[j] if j >= 0 else [0, 0, 0, 0]; f = [0] * 4; sw = {}
        for k in (1, 3): m0, s0 = two(pb[k]); m = m0 + s.i('box'); sw[k] = s0 + s.i('box'); f[k] = m << sw[k]
        for k in (0, 2): m = s.i('box'); e = s.i('box') + sw[k + 1]; f[k] = pb[k] + (m << e if e >= 0 else m >> -e)
        box.append(f); way = s.u('mode'); rough = ([s.i('raw') for _ in range(4)], s.u('sg')) if way > 1 else None
        if way: z = [s.i('z') for _ in range(14)]
        else:
            z = []
            for _ in range(14): m = s.i('raw'); z.append(m << s.u('raw'))
        q = s.u('q'); c = q & 7; hid = [s.i('hid') << (HB - Q[c]) for _ in range(q >> 4)]; rad = (rad[0] + s.i('r0'), rad[1] + s.i('r1')); sc = None
        if s.u('sf'):
            sc = []
            for _ in range(7): m = s.i('sc'); sc.append(m << s.u('sc'))
        kind = s.i('kind'); todo = {}; at = 0
        for _ in range(s.u('fix')):
            e = s.u('fix'); v = s.i('fix'); at += e >> 1; step = max(q for q in STEP if STEP[q] <= at); todo.setdefault(step, []).append((at - STEP[step], v, e & 1))
        R.append((way, rough, z, (bool(q & 8), hid) if c else None, rad, sc, kind, todo))
    B = [[x * 2.0 ** -80 for x in f] for f in box]; P = [None] * n; out = [None] * n
    for i in order(n):
        way, rough, z, hidden, rad, sc, kind, todo = R[i]; b = B[i]
        if way:
            q = start(P[before(i)], B[before(i)], b) if way == 1 else by_signs([x * 2.0 ** -FINE[way] for x in rough[0]], rough[1], b[0], b[2])
            z = zero_ints([i80(x) for p in newton(q, b[0], b[2]) for x in p], z)
        h = [0] * 14
        if hidden:
            for c, v in zip(small(z, hidden[0]), hidden[1]): h[c] = v
        x = [float(k) * 2.0 ** -80 if not g else float((k << HB) + g) * 2.0 ** -(80 + HB) for k, g in zip(z, h)]; zm = [(x[2 * k], x[2 * k + 1]) for k in range(7)]
        p, Y = model(zm, b, sky, corrector(todo)); P[i] = p; f = list(box[i])
        for r in p:
            for c in r: f += (i80(c[0]), i80(c[1]))
            f.append(0)
        for r in range(7):
            for c in range(7):
                for A in Y: f += (i80(A[r][c][0]), i80(A[r][c][1]))
        out[i] = f + list(rad) + (sc or scales(zm)) + [kind]
    return out


def pack(f):                         # whole numbers -> hexadecimal digits of the packed number
    z = [2 * k if k >= 0 else -2 * k - 1 for k in f]; w = max(1, max(z).bit_length()); fm = '0%db' % w
    return '%x' % (int(''.join([format(k, fm) for k in reversed(z)]), 2) << 8 | w)


def text(name, hexs, flag, imports, proof):      # the text round the numbers; some files use a faster lemma for the single tests
    f = 'true' if flag else 'false'; n = len(hexs)
    a = 'import HpG354L.PackV3\n' + ''.join('import %s\n' % m for m in imports) + '\nset_option Elab.async false\n\nnamespace %s\nopen HpG354L.PackV1 HpG354L.PackV3\n\nnoncomputable def D : List Nat := [' % name
    t = ''.join('theorem c%d : tileOkK %s (nthD D %d) = true := %s\n' % (i, f, i, proof) for i in range(n))
    e = 'theorem e : (D.drop %d).all (tileOk %s) = true := by decide +kernel\n' % (n, f)
    k = 'set_option maxRecDepth 100000 in\ntheorem ok : D.all (tileOk %s) = true :=\n  ' % f + ''.join('all_stepK (D := D) (k := %d) c%d (' % (i, i) for i in range(n)) + 'e' + ')' * n + '\n'
    return a + ',\n  '.join('0x' + h for h in hexs) + ']\n\n' + t + e + k + '\nend %s\n' % name
