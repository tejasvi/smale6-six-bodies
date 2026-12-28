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
"""tiles.py: the files S<k> of a cell. Such a file holds a list D of whole numbers. Each of them packs the 455 whole numbers of one tile, scale 2^80:
   centre and half widths of a small box in two parameters (4); a cubic polynomial model of one solution of the seven equations over it (7 x 20, and 7 radii that are 0);
   an approximate inverse of the matrix of derivatives, its entries linear polynomials (294); the radii of the tube (9); the kind of the test (1).
The solution at the centre and the box determine all but the radii. They were computed in one of two ways, and are computed here again, digit for digit, on every machine:
   FIRST KIND, double arithmetic, with the last digits of the library OpenBLAS (series_plain.py). SECOND KIND, where Newton's method in double arithmetic did not settle: 60 digits (exact.py).
A line of the table keeps, tile by tile: the box; the solution at the centre; the few numbers that differ in the last place; the radii. The solution stands there as
   n1 .. n14     first kind: small differences to the true solution next to the cubic model of the tile before (@j: of the j-th tile before; ~e q1 .. q14: next to a start with e binary places)
   =j , =~e q    second kind: found in the same way, no difference, the solution stands in the text with all its digits
decode(line, sky) -> text. encode(text, sky) -> line, the way back. sky: the kind of processor of the first computation (letter S: AVX-512, letter H: AVX2)."""
import math, re
import exact as X60
import series_plain as E
SC = 1 << 80; HEAD = 'import HpG354L.PackV3\n\nset_option Elab.async false\n\nnamespace %s\nopen HpG354L.PackV1 HpG354L.PackV3\n\nnoncomputable def D : List Nat := [%s]\n\n'
BACK = 8
zig = lambda n: 2 * n if n >= 0 else -2 * n - 1
unzig = lambda z: z // 2 if z % 2 == 0 else -(z // 2) - 1
back = lambda n: n / SC                 # the nearest double
J = lambda c: ' '.join('%d' % x for x in c)
def f80(x):                             # a double as a multiple of 2^-80, rounded
    if x == 0.0: return 0
    m, e = math.frexp(x); m = int(m * 9007199254740992.0); s = e + 27
    return m << s if s >= 0 else (m + (1 << (-s - 1))) >> -s
def unpack(N):
    w = N % 256; m = (1 << w) - 1; return [unzig((N >> (8 + w * i)) & m) for i in range(455)]
def pack(v):
    z = [zig(x) for x in v]; w = k = max(1, max(x.bit_length() for x in z))
    while len(z) > 1:                       # neighbours put together, again and again: the same as the sum of z[i] 2^(w i)
        if len(z) & 1: z.append(0)
        z = [x | y << k for x, y in zip(z[::2], z[1::2])]; k *= 2
    return w | z[0] << 8
def frame(mod, flag, ns):
    n = len(ns); f = 'true' if flag else 'false'; ch = ['  ']; ch += ['all_stepK (D := D) (k := %d) c%d (' % (k, k) for k in range(n)]
    return HEAD % (mod, ',\n  '.join('0x%x' % N for N in ns)) + ''.join('theorem c%d : tileOkK %s (nthD D %d) = true := by decide +kernel\n' % (k, f, k) for k in range(n)) + \
        'theorem e : (D.drop %d).all (tileOk %s) = true := by decide +kernel\nset_option maxRecDepth 100000 in\ntheorem ok : D.all (tileOk %s) = true :=\n' % (n, f, f) + ''.join(ch) + 'e' + ')' * n + '\n\nend %s\n' % mod
def size(a):                            # sqrt(re^2 + im^2) in the steps of the C library of the first computation
    x, y = abs(a[0]), abs(a[1])
    if x < y: x, y = y, x
    if y <= x * 2.0 ** -54: return x + y
    return math.sqrt(E.fma(2.0 * y, x, (x - y) * (x - y)) if 2.0 * y >= x else E.fma(x, x, y * y))
def scales(zm): return [max(1, f80(max(size(p), 0.1))) for p in zm]
def digits(n): return abs(n).bit_length() - ((n & -n).bit_length() - 1) if n else 0
def middle(h): return [(back(h[2 * i]), back(h[2 * i + 1])) for i in range(7)]
def at(z, u, v):                        # the cubic model at another point: a start for Newton's method
    t = (1.0, u, v, u * u, u * v, v * v, u * u * u, u * u * v, u * v * v, v * v * v); return [(sum(c * p[0] for c, p in zip(t, r)), sum(c * p[1] for c, p in zip(t, r))) for r in z]
def start(code, past, b):               # '3' the third tile before, '~20 q1 .. q14' a start with 20 binary places
    if code[0] == '~': e = int(code[1:]); return None, e
    z, o = past[-int(code)]; return at(z, (b[0] - o[0]) / o[1], (b[2] - o[2]) / o[3]), None
def true_root(s, bi):                   # the solution next to s, as fixed point numbers, or None
    if not all(abs(t) < 1e9 for p in s for t in p): return None
    return X60.newton(X60.fixed([t for p in s for t in p]), bi[0] << (X60.P - 80), bi[2] << (X60.P - 80))
def rough(q, e): return [(math.ldexp(float(q[2 * i]), -e), math.ldexp(float(q[2 * i + 1]), -e)) for i in range(7)]
def nearest(r): return [X60.r80(t) for p in r for t in p]
def ulp(n): return max(0, abs(n).bit_length() - 53)
def second(root, bi): return X60.numbers(X60.series(root, *[t << (X60.P - 80) for t in bi]))
def cubic(h): return [[(math.ldexp(float(h[20 * i + 2 * k]), -80), math.ldexp(float(h[20 * i + 2 * k + 1]), -80)) for k in range(10)] for i in range(7)]
def first(zm, b, sky):
    z, Y0, Y1, Y2 = E.series(zm, *b, sky); return [f80(t) for r in z for p in r for t in p] + [f80(t) for i in range(7) for j in range(7) for Y in (Y0, Y1, Y2) for t in Y[i][j]], z
def differences(r, zi):                 # in units of the last place of a double where the number is large, else as they are; None if they are not small
    d = []
    for a, n in zip(r, zi):
        s = ulp(a); k = n - ((a + (1 << s >> 1)) >> s << s)
        if k & ((1 << s) - 1): return None
        d.append(k >> s)
    return d if sum(abs(k).bit_length() for k in d) < 0.6 * sum(abs(n).bit_length() for n in zi) - 40 else None
def with_differences(r, d): return [((a + (1 << ulp(a) >> 1)) >> ulp(a) << ulp(a)) + (k << ulp(a)) for a, k in zip(r, d)]
def shift(col):
    s = 0
    for c in col: s |= c
    return (s & -s).bit_length() - 1 if s else 0
def deltas(col): return [col[0]] + [b - a for a, b in zip(col, col[1:])]
R1 = re.compile(r'\Aimport HpG354L\.PackV3\n\nset_option Elab\.async false\n\nnamespace (\S+)\n'); R2 = re.compile(r'0x([0-9a-f]+)')
def encode(text, sky):
    m = R1.match(text); mod = m.group(1); d = text[text.index(' := [') + 5:text.index(']\n')]; ns = [int(h, 16) for h in R2.findall(d)]; flag = 'tileOkK true' in text
    if frame(mod, flag, ns) != text: return None, 'frame'
    V = [unpack(N) for N in ns]
    if any(pack(v) != N for v, N in zip(V, ns)): return None, 'packing'
    out = []
    for c in range(4):
        col = [v[c] for v in V]; s = shift(col); col = [x >> s for x in col]; out.append('%d %s' % (s, J(deltas(col) if c in (0, 2) else col)))
    Z, X, S = [], [], []; past = []; st = [0, 0, 0, 0]
    for v in V:
        bi = v[:4]; b = [back(t) for t in bi]; zi = [v[4 + 21 * i + s] for i in range(7) for s in range(2)]; two = any(digits(t) > 53 for t in zi); code = None
        for j in range(1, min(BACK, len(past)) + 1):
            r = true_root(start('%d' % j, past, b)[0], bi)
            if r is None: continue
            if two: code = '=%d' % j if nearest(r) == zi else None
            else: k = differences(nearest(r), zi); code = None if k is None else ('' if j == 1 else '@%d ' % j) + J(k)
            if code is not None: break
        if code is None:
            st[0] += 1
            for e in (14, 20, 26, 32, 44):
                q = [(x + (1 << (79 - e))) >> (80 - e) for x in zi]; r = true_root(rough(q, e), bi)
                if r is None: continue
                if two: code = '=~%d %s' % (e, J(q)) if nearest(r) == zi else None
                else: k = differences(nearest(r), zi); code = None if k is None else '~%d %s %s' % (e, J(q), J(k))
                if code is not None: break
        if two and code is not None: h = second(r, bi); old = cubic(h); st[3] += 1
        else:
            if code is None: code = '! ' + J(zi)
            h, old = first(middle(zi), b, sky)
        want = [v[4 + 21 * i + k] for i in range(7) for k in range(20)] + v[151:445]; e = [(i, w - q) for i, (w, q) in enumerate(zip(want, h)) if w != q]; e += [(434 + i, v[4 + 21 * i + 20]) for i in range(7) if v[4 + 21 * i + 20]]
        X.append(' '.join('%d:%d' % t for t in e)); st[1] += len(e); Z.append(code); sc = v[447:454]; own = sc != scales(middle(zi)); S.append(J(sc) if own else ''); st[2] += own; past.append((old, b)); past = past[-BACK:]
    out += [','.join(Z), ','.join(X), J([v[445] for v in V]), J([v[446] for v in V]), ','.join(S), J([v[454] for v in V])]
    return '\t'.join([mod, '1' if flag else '0'] + out), (len(V), st)
def decode(line, sky):
    t = line.rstrip('\n').split('\t'); mod, flag = t[0], t[1] == '1'; box = []
    for c in range(4):
        w = [int(x) for x in t[2 + c].split(' ')]; s, col = w[0], w[1:]
        if c in (0, 2):
            for i in range(1, len(col)): col[i] += col[i - 1]
        box.append([x << s for x in col])
    Z, X, rc, rt, S, kk = t[6].split(','), t[7].split(','), t[8].split(' '), t[9].split(' '), t[10].split(','), t[11].split(' '); ns = []; past = []
    for n in range(len(kk)):
        bi = [box[c][n] for c in range(4)]; b = [back(q) for q in bi]; w = Z[n].split(' ')
        if w[0] == '!': zi = [int(x) for x in w[1:]]; two = False
        else:
            two = w[0][0] == '='; c = w[0][1:] if w[0][0] in '=@' else w[0] if w[0][0] == '~' else '1'; w = w[1:] if w[0][0] in '=@~' else w; s, e = start(c, past, b)
            if s is None: s = rough([int(x) for x in w[:14]], e); w = w[14:]
            r = true_root(s, bi); zi = nearest(r) if two else with_differences(nearest(r), [int(x) for x in w])
        if two: h = second(r, bi); old = cubic(h)
        else: h, old = first(middle(zi), b, sky)
        h += [0] * 7
        for q in X[n].split(' ') if X[n] else []: i, d = q.split(':'); h[int(i)] += int(d)
        v = bi + [t for i in range(7) for t in h[20 * i:20 * i + 20] + [h[434 + i]]] + h[140:434] + [int(rc[n]), int(rt[n])] + ([int(x) for x in S[n].split(' ')] if S[n] else scales(middle(zi))) + [int(kk[n])]
        ns.append(pack(v)); past.append((old, b)); past = past[-BACK:]
    return frame(mod, flag, ns)
