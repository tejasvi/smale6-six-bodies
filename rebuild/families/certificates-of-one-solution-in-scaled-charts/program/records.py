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
"""records.py: a certificate for one solution over a small box in two parameters (s, d), rho2 = s - d, rho3 = s + d, in a scaled chart with six unknowns: whole numbers at 2^-80, namely centre and half widths of the box (2 + 2), centres (12), radii (12),
slopes (12 x 2), an approximate inverse of the matrix of derivatives and its two derivatives (3 x 72: real and imaginary parts). Given are the box, the radii and a start.
The centre is the exact solution, rounded: Newton's method on whole numbers. The rest is a computation in double precision with the steps of numpy and its library OpenBLAS, written out in inverse.c and small_products.c.
link: seven boxes that lead from the chart to the plain unknowns (57 whole numbers), exact."""
import ctypes, math, os, re, subprocess
from exact import Q, SH, double, whole
SC = 1 << 80; HERE = os.path.dirname(os.path.abspath(__file__)); LIB = None


def fast():
    """a processor with fused steps; without them the C library's fma gives the same digits, only slower"""
    try: f = set(re.findall(r'\w+', open('/proc/cpuinfo').read())); return os.uname().machine == 'x86_64' and {'fma', 'avx2'} <= f
    except OSError: return False


def library(out):
    global LIB
    if LIB is None:
        so = os.path.join(os.environ.get('SLAB_LIB') or out, 'linear.so')
        if not os.path.exists(so):
            os.makedirs(os.path.dirname(so), exist_ok=True); t = so + '.%d' % os.getpid()
            subprocess.run([os.environ.get('CC', 'cc'), '-O2', '-ffp-contract=off', '-shared', '-fPIC', '-o', t] + (['-march=x86-64-v3'] if fast() else []) + [HERE + '/inverse.c', HERE + '/small_products.c', '-lm'], check=True); os.replace(t, so)
        LIB = ctypes.CDLL(so)
    return LIB


def flat(A): return (ctypes.c_double * (2 * len(A) * len(A[0])))(*[v for r in A for z in r for v in (z.real, z.imag)])
def rows(b, n, m): return [[complex(b[2 * (i * m + j)], b[2 * (i * m + j) + 1]) for j in range(m)] for i in range(n)]
def inverse(A, form): n = len(A); X = (ctypes.c_double * (2 * n * n))(); LIB.zinv(1, n, flat(A), X, 1 - form); return rows(X, n, n)
def product(A, B, form): n, k, m = len(A), len(B), len(B[0]); X = (ctypes.c_double * (2 * n * m))(); LIB.small_product(n, k, m, flat(A), flat(B), X, form); return rows(X, n, m)
def scaled(v): return int(round(v * 1208925819614629174706176.0))


def solve(EQ, pc, start):
    """the solution near the start (12 whole numbers at 2^-80), as exact numbers, over the centre pc of the box"""
    up = SH - 80; p = [Q((pc[0] - pc[1]) << up, 0), Q((pc[0] + pc[1]) << up, 0)]; x = [Q(start[j] << up, start[6 + j] << up) for j in range(6)]; n = 6
    for it in range(60):
        if it < 6: Y = [[(whole(z.real), whole(z.imag)) for z in r] for r in inverse([[double(v) for v in r] for r in EQ.J(*p, *x)], 0)]
        F = EQ.F(*p, *x); big = 0; y = []
        for j in range(n):
            a = sum(Y[j][i][0] * F[i].r - Y[j][i][1] * F[i].i for i in range(n)) >> SH; b = sum(Y[j][i][0] * F[i].i + Y[j][i][1] * F[i].r for i in range(n)) >> SH; big = max(big, abs(a), abs(b)); y.append(Q(x[j].r - a, x[j].i - b))
        x = y
        if big >> (SH - 170) == 0: return p, x
    raise RuntimeError('no solution near the start')


def certificate(EQ, pc, h, start, radii, form=0, out='.'):
    """the numbers in the order of the packed form: pc, h, centres, radii, slopes; then the inverse and its derivatives"""
    library(out); n = 6; p, x = solve(EQ, pc, start); up = SH - 80; near = lambda v: (v + (1 << (up - 1))) >> up; J = [[double(v) for v in r] for r in EQ.J(*p, *x)]; Z = [[double(v) for v in r] for r in EQ.P(*p, *x)]; P = [[a + b, -a + b] for a, b in Z]
    Y0 = inverse(J, form); N = [[-z for z in r] for r in Y0]; dx = product(N, P, form); V = [scaled(dx[j][t].real) for j in range(n) for t in range(2)] + [scaled(dx[j][t].imag) for j in range(n) for t in range(2)]; parts = lambda A: [scaled(z.real) for r in A for z in r] + [scaled(z.imag) for r in A for z in r]
    sc, dc = pc[0] / SC, pc[1] / SC; xf = [double(z) for z in x]; hh = 1e-6 * sc; f = 1.0 / (2 * hh); y = parts(Y0)
    for t in range(2):
        def at(g): s, d = sc + g * (hh if t == 0 else 0.0), dc + g * (hh if t == 1 else 0.0); return EQ.J(s - d, s + d, *[xf[j] + complex(g * dx[j][t].real * hh, g * dx[j][t].imag * hh) for j in range(n)])
        D = [[double(u) - double(v) for u, v in zip(a, b)] for a, b in zip(at(1), at(-1))]; D = [[complex(z.real * f, z.imag * f) for z in r] for r in D]; y += parts(product(product(N, D, form), Y0, form))
    return list(pc) + list(h) + [near(z.r) for z in x] + [near(z.i) for z in x] + list(radii) + V, y


# ---- boxes for products and a quotient: (centre, slopes along s and d, radius real, radius imaginary), centre and slopes pairs of whole numbers
one = lambda z: abs(z[0]) + abs(z[1]); mul = lambda a, b: (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]); div = lambda x, d: (2 * x + d) // (2 * d)


def terms(a, al, ra, b, be, rb, h, given=None):
    ab = mul(a, b); s = []
    for t in (0, 1): u, v = mul(a, be[t]), mul(b, al[t]); s.append((u[0] + v[0], u[1] + v[1]))
    c, g = given or ((div(ab[0], SC), div(ab[1], SC)), [(div(z[0], SC), div(z[1], SC)) for z in s]); r0 = one((ab[0] - c[0] * SC, ab[1] - c[1] * SC)); r1 = sum(one((s[t][0] - g[t][0] * SC, s[t][1] - g[t][1] * SC)) * h[t] for t in (0, 1))
    A, B = sum(one(al[t]) * h[t] for t in (0, 1)), sum(one(be[t]) * h[t] for t in (0, 1)); am, bm = one(a) * SC + A, one(b) * SC + B; base = r0 * SC * SC + r1 * SC + A * B + ra * bm * SC; return c, g, base + am * rb * SC + ra * rb * SC * SC, base


def box_product(A, B, h): c, g, t, _ = terms(A[0], A[1], A[2] + A[3], B[0], B[1], B[2] + B[3], h); r = t // SC ** 3 + 1; return (c, g, r, r)
def eight(b): return [b[0][0], b[0][1], b[1][0][0], b[1][1][0], b[1][0][1], b[1][1][1], b[2], b[3]]


def link(g):
    """g: the first list of a certificate"""
    pc, h = g[0:2], g[2:4]; U = lambda j: ((g[4 + j], g[10 + j]), [(g[28 + 2 * j + t], g[40 + 2 * j + t]) for t in (0, 1)], g[16 + j], g[22 + j]); a, e, v = U(0), U(1), U(2); r2 = ((pc[0] - pc[1], 0), [(SC, 0), (-SC, 0)], 0, 0); r3 = ((pc[0] + pc[1], 0), [(SC, 0), (SC, 0)], 0, 0)
    P = box_product(r2, a, h); p = ((P[0][0] + SC, P[0][1]), *P[1:]); S = box_product(p, p, h); H = box_product(S, e, h); T = box_product(r3, r3, h); A = box_product(a, a, h); K = box_product(T, A, h); k, ks = K[0], K[1]; w = math.isqrt(k[0] ** 2 + k[1] ** 2)
    m = w * SC - sum(one(ks[t]) * h[t] for t in (0, 1)) - (K[2] + K[3]) * SC; assert m > 0; n = (v[0][0] - H[0][0], v[0][1] - H[0][1]); ns = [(v[1][t][0] - H[1][t][0], v[1][t][1] - H[1][t][1]) for t in (0, 1)]; nr = v[2] + H[2] + v[3] + H[3]
    d = k[0] ** 2 + k[1] ** 2; u = mul(n, (k[0], -k[1])); c = (div(u[0] * SC, d), div(u[1] * SC, d)); k2 = mul(k, k); d2 = k2[0] ** 2 + k2[1] ** 2; cs = []
    for t in (0, 1): x, y = mul(ns[t], k), mul(n, ks[t]); q = mul((x[0] - y[0], x[1] - y[1]), (k2[0], -k2[1])); cs.append((div(q[0] * SC, d2), div(q[1] * SC, d2)))
    r = (terms(k, ks, K[2] + K[3], c, cs, 0, h, (n, ns))[3] + nr * SC ** 3) // (m * SC) + 1; return [z for b in (P, S, H, T, A, K, (c, cs, r, r)) for z in eight(b)] + [w]


def link_ratio(g, k, qs):
    """charts with two distances held as multiples of the unknown k: radii of the box with the centre of the first list in which the plain unknowns are used (6 + 6), the boxes of the two products, a lower bound of the modulus of k (29 whole numbers)"""
    h = g[2:4]; U = lambda j: ((g[4 + j], g[10 + j]), [(g[28 + 2 * j + t], g[40 + 2 * j + t]) for t in (0, 1)], g[16 + j], g[22 + j]); a, al, r, i = U(k); r += i; w = math.isqrt(a[0] ** 2 + a[1] ** 2); m = w * SC - sum(one(al[t]) * h[t] for t in (0, 1)) - r * SC; assert m > 0; u = g[16:28]; B = []
    for j in qs: b = U(j); c, s, t, base = terms(a, al, r, b[0], b[1], b[2] + b[3], h); q = t // SC ** 3 + 1; v = (base + 2 * q * SC ** 3) // (m * SC) + 1; u[j] = max(v, u[j]); u[6 + j] = max(v, u[6 + j]); B += eight((c, s, q, q))
    return u + B + [w]


def link_corner(g):
    """the chart at the corner: radii of the box in which the unknowns are used (6 + 6), the boxes of rho2 a2, of the plain unknown d35 and of rho3 d35 (36 whole numbers)"""
    pc, h = g[0:2], g[2:4]; U = lambda j: ((g[4 + j], g[10 + j]), [(g[28 + 2 * j + t], g[40 + 2 * j + t]) for t in (0, 1)], g[16 + j], g[22 + j]); r2 = ((pc[0] - pc[1], 0), [(SC, 0), (-SC, 0)], 0, 0); r3 = ((pc[0] + pc[1], 0), [(SC, 0), (SC, 0)], 0, 0); p = pc[0] + pc[1]; m = p * SC - SC * h[0] - SC * h[1]; assert m > 0
    a, e, v = U(0), U(1), U(2); P = box_product(r2, a, h); n = (v[0][0] + SC + P[0][0], v[0][1] + P[0][1]); ns = [(v[1][t][0] + P[1][t][0], v[1][t][1] + P[1][t][1]) for t in (0, 1)]; nr = v[2] + P[2] + v[3] + P[3]
    c = (div(n[0] * SC, p), div(n[1] * SC, p)); cs = [tuple(div((ns[t][x] * p - n[x] * SC) * SC, p * p) for x in (0, 1)) for t in (0, 1)]; q = (terms(r3[0], r3[1], 0, c, cs, 0, h, (n, ns))[3] + nr * SC ** 3) // (m * SC) + 1; D = (c, cs, q, q); K = box_product(r3, D, h); u = g[16:28]
    for x, o in ((0, 0), (1, 6)):
        u[o + 1] = max(u[o + 1], e[2 + x] + 2 * a[2 + x]); s = sum(abs(K[1][t][x] - P[1][t][x] - v[1][t][x]) * h[t] for t in (0, 1)); u[o + 2] = max(u[o + 2], (abs(K[0][x] - (SC if x == 0 else 0) - P[0][x] - v[0][x]) * SC + s) // SC + K[2 + x] + P[2 + x] + 1)
    return u + eight(P) + eight(D) + eight(K)


# name of the test in the texts: file of equations, the second list, its length
CHARTS = {'gcOK3': ('a', link, 57), 'gcOK4': ('b', link, 57), 'scOK': ('c', lambda g: link_ratio(g, 1, (3, 5)), 29), 'scOK35': ('d', lambda g: link_ratio(g, 2, (4, 5)), 29), 'ccOK': ('e', link_corner, 36)}
