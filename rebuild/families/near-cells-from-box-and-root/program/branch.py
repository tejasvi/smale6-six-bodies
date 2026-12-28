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
"""branch.py: the numbers of many records at once, out of the equations of their chart, their boxes and the 14 doubles of their roots.

A record encloses one solution branch z(p) (seven complex unknowns z, three real parameters p) of a polynomial system F(p, z) = 0 over a box with centre pc and half-widths h: the solution at the centre, its slopes in
the parameters, an approximate inverse Y of dF/dz with its first derivatives (centred differences), and 14 radii. Given the root at the centre as 14 double numbers, everything but the radii follows in double
precision. All numbers of a record are whole numbers in units of 2^-80.

The equations are evaluated by numpy, step by step in the order of the maker's program. numpy forms the product of two complex numbers with fused steps on every processor that has them (AVX2 and FMA, since about 2013);
where it does not, cmul below writes these steps out. The inverse, the solution of a linear system and the matrix products are written out in small_matrices.py. So the last digits do not depend on the processor or on a
setting of numpy's library."""
import numpy as np
import small_matrices as SM
np.seterr(all='ignore')
SC = 2 ** 80; F80 = 2.0 ** 80


def two_sum(a, b): s = a + b; t = s - a; return s, (a - (s - t)) + (b - t)


def two_product(a, b):
    p = a * b; t = 134217729.0 * a; x = t - (t - a); t = 134217729.0 * b; y = t - (t - b); u, v = a - x, b - y; return p, ((x * y - p) + x * v + u * y) + u * v


def fused(a, b, c):
    """a b + c with one rounding, for arrays, in plain steps (Boldo and Melquiond: the small parts are added with rounding to odd)"""
    uh, ul = two_product(a, b); th, tl = two_sum(c, ul); vh, vl = two_sum(uh, th); s, e = two_sum(tl, vl); i = s.view(np.int64); s = np.where((e != 0) & (i & 1 == 0), i + np.where((e > 0) == (s > 0), 1, -1), i).view(np.float64)
    return vh + s


def cmul_steps(x, v):
    """the product of a stack of complex numbers (B x 1) with rows of slopes (B x n) as numpy forms it on processors with fused steps"""
    a, b = np.broadcast_to(x.real, v.shape), np.broadcast_to(x.imag, v.shape); r = np.empty(v.shape, complex); r.real = fused(a, v.real.copy(), -(b * v.imag)); r.imag = fused(a, v.imag.copy(), b * v.real); return r


_x = np.exp(1j * np.arange(1, 65)).reshape(64, 1); _v = np.exp((.3 + 1.7j) * np.arange(640) / 640).reshape(64, 10)
cmul = np.multiply if np.array_equal(_x * _v, cmul_steps(_x, _v)) else cmul_steps


class Chart:
    """a polynomial system as a straight list of steps (equal terms once), evaluated for many boxes at once, with gradients.
    Terms: ('cst', re, im) | ('var', i) | ('add' | 'sub' | 'mul', a, b) | ('neg', a); var 0..2 = parameters, var 3..9 = unknowns"""
    def __init__(self, rows, k=3):
        self.k, self.steps, seen = k, [], {}

        def add(e):
            op = e[0]
            q = (op, int(e[1]), int(e[2])) if op == 'cst' else (op, int(e[1])) if op == 'var' else (op,) + tuple(add(x) for x in e[1:])
            if q not in seen: seen[q] = len(self.steps); self.steps.append(q)
            return seen[q]
        self.rows = [add(tuple(r)) for r in rows]; assert len(self.rows) == 7

    def jac(self, p, z):
        """F and the slopes (parameters first, then unknowns) at the points (p, z): p B x k real, z B x 7 complex"""
        R, K, B = [], self.k, len(z)
        for q in self.steps:
            op = q[0]
            if op == 'cst': r = (np.full(B, q[1] / SC), np.full(B, q[2] / SC), None)
            elif op == 'var':
                g = np.zeros((B, K + 7), dtype=complex); g[:, q[1]] = 1.0
                r = (p[:, q[1]].copy(), np.zeros(B), g) if q[1] < K else (z[:, q[1] - K].real.copy(), z[:, q[1] - K].imag.copy(), g)
            elif op == 'mul':
                (a, b, u), (c, d, v) = R[q[1]], R[q[2]]; g = None
                if v is not None: x = np.empty((B, 1), complex); x[:, 0].real = a; x[:, 0].imag = b; g = cmul(x, v)
                if u is not None: y = np.empty((B, 1), complex); y[:, 0].real = c; y[:, 0].imag = d; y = cmul(y, u); g = y if g is None else g + y
                r = (a * c - b * d, a * d + b * c, g)
            elif op == 'add':
                (a, b, u), (c, d, v) = R[q[1]], R[q[2]]; r = (a + c, b + d, u if v is None else v if u is None else u + v)
            elif op == 'sub':
                (a, b, u), (c, d, v) = R[q[1]], R[q[2]]; r = (a - c, b - d, u if v is None else -v if u is None else u - v)
            else:
                a, b, u = R[q[1]]; r = (-a, -b, None if u is None else -u)
            R.append(r)
        F, J = np.zeros((B, 7), dtype=complex), np.zeros((B, 7, K + 7), dtype=complex)
        for i, q in enumerate(self.rows):
            F[:, i].real = R[q][0]; F[:, i].imag = R[q][1]
            if R[q][2] is not None: J[:, i, :] = R[q][2]
        return F, J

    def newton(self, p, z):
        """the solutions near z at the parameters p"""
        z = z.copy(); B = len(z); last = np.full(B, np.nan); act = np.arange(B); K = self.k
        for _ in range(40):
            F, J = self.jac(p[act], z[act]); dz = SM.solves(J[:, :, K:], -F); w = z[act] + dz; z[act] = w
            fin = np.all(np.isfinite(w), axis=1); s = np.max(np.abs(dz), axis=1); m = np.maximum(1.0, np.max(np.abs(w), axis=1)); l = last[act]
            end = ~fin | (s <= 1e-16 * m) | (~np.isnan(l) & (s > 0.5 * l) & (s < 1e-11 * m)); last[act] = s; act = act[~end]
            if not len(act): break
        return z


def numbers(chart, pc, h, z0):
    """pc, h: B x 3 doubles, z0: B x 7 complex. F: B x 14 x 4 (value and slopes; real parts, then imaginary parts), Y: B x 14 x 14, Y1: B x 3 x 14 x 14, all as doubles in units of 2^-80, whole"""
    K = chart.k; B = len(z0); _, J = chart.jac(pc, z0); Yc = SM.inverses(J[:, :, K:]); V = SM.products(-Yc, J[:, :, :K])
    P, Z, D = [], [], []
    for t in range(K):
        d = np.where(h[:, t] > 0, 1e-6 * h[:, t], 1e-6); dp = np.zeros((B, K)); dp[:, t] = d; s = SM.applied(V, dp); D.append(d)
        P += [pc + dp, pc - dp]; Z += [z0 + s, z0 - s]
    P = np.concatenate(P); Z = chart.newton(P, np.concatenate(Z)); I = SM.inverses(chart.jac(P, Z)[1][:, :, K:]).reshape(2 * K, B, 7, 7)
    Y1 = np.stack([(I[2 * t] - I[2 * t + 1]) / (2 * D[t])[:, None, None] for t in range(K)], axis=1); T = np.concatenate([z0[:, :, None], V], axis=2)
    return np.rint(np.concatenate([T.real, T.imag], axis=1) * F80), np.rint(_real(Yc) * F80), np.rint(_real(Y1) * F80)


def _real(M):
    """a complex matrix as a real one of twice the size"""
    R = np.zeros(M.shape[:-2] + (14, 14)); R[..., :7, :7] = M.real; R[..., :7, 7:] = -M.imag; R[..., 7:, :7] = M.imag; R[..., 7:, 7:] = M.real
    return R
