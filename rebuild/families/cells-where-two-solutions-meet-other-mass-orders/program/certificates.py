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
"""certificates.py: a certificate for two solutions that meet, over a small box in three parameters: 2052 whole numbers at 2^-80, namely centre and half widths of the box (3 + 3), centres of the 11 unknowns (22), their radii (22), slopes (22 x 3),
an approximate inverse of the matrix of derivatives (22 x 22) and its three derivatives. Given are the box, the radii and a start with some correct binary places.
The centre is the exact solution, rounded: Newton's method on whole numbers with SH binary places. The other numbers are a computation in double precision whose order of steps is that of the first one (numpy with its own library OpenBLAS):
the inverse and the products are written out step by step in inverse.c and small_products.c, for processors with AVX-512 (form 0) and without it (form 1)."""
import ctypes, os, re, subprocess
SC = 1 << 80; SH = 260; ONE = 1 << SH; HERE = os.path.dirname(os.path.abspath(__file__)); LIB = None


class Q:
    """a complex number r + i j with SH binary places"""
    __slots__ = ('r', 'i')
    def __init__(s, r, i): s.r = r; s.i = i
    def __add__(s, o):
        if type(o) is Q: return Q(s.r + o.r, s.i + o.i)
        if type(o) is int: return Q(s.r + (o << SH), s.i)
        return Q(s.r + (int(o.real) << SH), s.i + (int(o.imag) << SH))
    __radd__ = __add__
    def __neg__(s): return Q(-s.r, -s.i)
    def __sub__(s, o): return s + (-o)
    def __rsub__(s, o): return (-s) + o
    def __mul__(s, o):
        if type(o) is Q: return Q((s.r * o.r - s.i * o.i) >> SH, (s.r * o.i + s.i * o.r) >> SH)
        if type(o) is int: return Q(s.r * o, s.i * o)
        a, b = int(o.real), int(o.imag); return Q(s.r * a - s.i * b, s.r * b + s.i * a)
    __rmul__ = __mul__
    def __pow__(s, n):
        r = None
        while n:
            if n & 1: r = s if r is None else r * s
            n >>= 1
            if n: s = s * s
        return r


def fast():
    """a processor with fused steps; without them the C library's fma gives the same digits, only slower"""
    try: f = set(re.findall(r'\w+', open('/proc/cpuinfo').read())); return os.uname().machine == 'x86_64' and {'fma', 'avx2'} <= f
    except OSError: return False


def library(out):
    global LIB
    if LIB is None:
        so = os.path.join(os.environ.get('CLUSTER_LIB') or out, 'linear.so')
        if not os.path.exists(so):
            os.makedirs(os.path.dirname(so), exist_ok=True); t = so + '.%d' % os.getpid()
            subprocess.run([os.environ.get('CC', 'cc'), '-O2', '-ffp-contract=off', '-shared', '-fPIC', '-o', t] + (['-march=x86-64-v3'] if fast() else []) + [HERE + '/inverse.c', HERE + '/small_products.c', '-lm'], check=True); os.replace(t, so)
        LIB = ctypes.CDLL(so)
    return LIB


def flat(A): return (ctypes.c_double * (2 * len(A) * len(A[0])))(*[v for r in A for z in r for v in (z.real, z.imag)])
def rows(b, n, m): return [[complex(b[2 * (i * m + j)], b[2 * (i * m + j) + 1]) for j in range(m)] for i in range(n)]


def inverse(A, form): n = len(A); X = (ctypes.c_double * (2 * n * n))(); LIB.zinv(1, n, flat(A), X, 1 - form); return rows(X, n, n)
def product(A, B, form): n, k, m = len(A), len(B), len(B[0]); X = (ctypes.c_double * (2 * n * m))(); LIB.small_product(n, k, m, flat(A), flat(B), X, form); return rows(X, n, m)
def double(z): return complex(z.r / ONE, z.i / ONE) if type(z) is Q else complex(z)          # whole numbers divided: the nearest double
def scaled(v): return int(round(v * 1208925819614629174706176.0))


def certificate(EQ, pc, h, start, radii, form=0, out='.'):
    """EQ: module with the equations; pc, h: the box at 2^-80; start: 11 + 11 numbers at 2^-80 near the centre; radii: 22 whole numbers"""
    library(out); n = 11; p = [Q(v << (SH - 80), 0) for v in pc]; x = [Q(start[j] << (SH - 80), start[n + j] << (SH - 80)) for j in range(n)]; up = SH - 80; Y = None
    for it in range(40):
        if it < 2: Y = [[(int(z.real * SC), int(z.imag * SC)) for z in r] for r in inverse([[double(v) for v in r] for r in EQ.J(*p, *x)], 0)]
        F = EQ.F(*p, *x); big = 0; y = []
        for j in range(n):
            a = sum(Y[j][i][0] * F[i].r - Y[j][i][1] * F[i].i for i in range(n)) >> 80; b = sum(Y[j][i][0] * F[i].i + Y[j][i][1] * F[i].r for i in range(n)) >> 80; big = max(big, abs(a), abs(b)); y.append(Q(x[j].r - a, x[j].i - b))
        x = y
        if big >> (SH - 160) == 0: break
    else: raise RuntimeError('no solution near the start')
    near = lambda v: (v + (1 << (up - 1))) >> up; cR, cI = [near(z.r) for z in x], [near(z.i) for z in x]
    J = [[double(v) for v in r] for r in EQ.J(*p, *x)]; P = [[double(v) for v in r] for r in EQ.P(*p, *x)]; Y0 = inverse(J, form); N = [[-z for z in r] for r in Y0]; dx = product(N, P, form)
    real = lambda A: [[z.real for z in r] + [-z.imag for z in r] for r in A] + [[z.imag for z in r] + [z.real for z in r] for r in A]
    V = [scaled(dx[j][t].real) for j in range(n) for t in range(3)] + [scaled(dx[j][t].imag) for j in range(n) for t in range(3)]; o = list(pc) + list(h) + cR + cI + list(radii) + V + [scaled(v) for r in real(Y0) for v in r]; pf = [v / SC for v in pc]; xf = [double(z) for z in x]
    for t in range(3):
        hh = 1e-6 * max(abs(pf[t]), 1e-3); a, b = list(pf), list(pf); a[t] = pf[t] + hh; b[t] = pf[t] - hh; w = [complex(dx[j][t].real * hh, dx[j][t].imag * hh) for j in range(n)]; f = 1.0 / (2 * hh)
        A = EQ.J(*a, *[u + v for u, v in zip(xf, w)]); B = EQ.J(*b, *[u - v for u, v in zip(xf, w)]); D = [[complex(u) - complex(v) for u, v in zip(r, s)] for r, s in zip(A, B)]; D = [[complex(z.real * f, z.imag * f) for z in r] for r in D]
        o += [scaled(v) for r in real(product(product(N, D, form), Y0, form)) for v in r]
    return o
