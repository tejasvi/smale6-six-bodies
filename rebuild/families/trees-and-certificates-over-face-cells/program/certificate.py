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
"""certificate.py: the 642 whole numbers of a Krawczyk certificate, computed again from the box and a rough start.

A certificate proves that over a box of the three parameters (centre pc, half widths h) one zero of the six equations of a chart exists and moves continuously.
Its numbers, scale 2^80:  pc, h (3 + 3) | centre of the zero, real and imaginary parts (6 + 6) | radii (6 + 6) | slope V of the zero (12 x 3) |
inverse Y of the Jacobian matrix (12 x 12, real form) | derivatives Y1 of the inverse by the three parameters (3 x 12 x 12).
The centre comes from Newton's method with 40 digits, V, Y and Y1 are computed in double precision, the radii with whole numbers.

THE LAST DIGITS of V, Y and Y1 depend on the order of the steps in the inverse and the products of 6 x 6 matrices.  Ours were computed with numpy, whose library takes them in another
order on processors with AVX-512 (kernel SkylakeX) than on those without (Haswell); the tables say which one a file needs.  linear.py takes the steps one by one in that order, so nothing
hangs on the processor or on numpy's library.  Versions used: numpy 2.5.3, sympy 1.14.0, mpmath 1.3.0.
"""
import os
import subprocess

import mpmath as mp
import numpy as np

import linear
import radius
from face_chart import SC


def refine(ch, X, q, it=60):
    """the zero at the parameters q, 40 digits"""
    mp.mp.dps = 40
    X = [mp.mpc(v) for v in X]
    for _ in range(it):
        dx = mp.lu_solve(mp.matrix(ch.fJ(*q, *X)), mp.matrix(ch.fF(*q, *X)))
        X = [X[i] - dx[i] for i in range(6)]
        if max(abs(v) for v in dx) < mp.mpf(10) ** -35 * max(1, max(abs(v) for v in X)):
            break
    return X


ZERO = []


def zero(ch, start, pcI):
    """the zero near the start and the two matrices of first derivatives there, rounded to double, by the compiled helper (zero.cpp, 113-bit numbers; set ZERO_HELPER to
    "program folder-with-the-graphs"); None when Newton's method does not settle; the last value is the size of the last correction.
    Same rounded values as refine and the 40-digit matrices, a hundred times faster."""
    if not ZERO or ZERO[0] != os.getpid():
        ZERO[:] = [os.getpid(), subprocess.Popen(os.environ['ZERO_HELPER'].split(), stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1)]
    p = ZERO[1]
    s = [complex(v) for v in start]
    p.stdin.write('%s %d %d %d %s\n' % (ch.name[:-2], *pcI, ' '.join('%r %r' % (v.real, v.imag) for v in s)))
    r = p.stdout.readline().split()
    if not r or r[0] == '?':
        return None
    noise = float(r.pop(0))
    old = mp.mp.dps
    mp.mp.dps = 40
    y = [mp.ldexp(int(r[2 * i], 16), int(r[2 * i + 1])) for i in range(12)]
    X = [mp.mpc(y[2 * i], y[2 * i + 1]) for i in range(6)]
    mp.mp.dps = old
    d = [float.fromhex(v) for v in r[24:]]
    z = [complex(d[i], d[i + 1]) for i in range(0, 108, 2)]
    return X, np.array(z[:36], dtype=complex).reshape(6, 6), np.array(z[36:], dtype=complex).reshape(6, 3), noise


def build(ch, x, pc, J0=None, P0=None):
    """centre, V, Y, Y1 at the zero x (parameters pc)"""
    if J0 is None:
        Jm, Fp = ch.fJ(*pc, *x), ch.fP(*pc, *x)
        J0 = np.array([[complex(v) for v in row] for row in Jm], dtype=complex)
        P0 = np.array([[complex(v) for v in row] for row in Fp], dtype=complex)
    Y0 = linear.inverse(J0)
    dx = linear.product(-Y0, P0)

    def real(M):
        return np.block([[M.real, -M.imag], [M.imag, M.real]])
    D = dict(k=3, n=6, F=ch.CE, cR=[int(mp.nint(mp.re(v) * SC)) for v in x], cI=[int(mp.nint(mp.im(v) * SC)) for v in x])
    D['V'] = [[int(round(dx[j, t].real * SC)) for t in range(3)] for j in range(6)] + [[int(round(dx[j, t].imag * SC)) for t in range(3)] for j in range(6)]
    D['Y'] = [[int(round(v * SC)) for v in row] for row in real(Y0)]
    xf, D['Y1'] = [complex(v) for v in x], []
    for t in range(3):                                      # derivative of the Jacobian matrix along the zero, central difference
        hh = 1e-6 * max(abs(float(pc[t])), 1e-3)
        d = [0.0, 0.0, 0.0]
        d[t] = hh
        pp, pn = [float(pc[s]) + d[s] for s in range(3)], [float(pc[s]) - d[s] for s in range(3)]
        Jp = np.array([[complex(v) for v in row] for row in ch.fJ(*pp, *[xf[j] + dx[j, t] * hh for j in range(6)])], dtype=complex)
        Jn = np.array([[complex(v) for v in row] for row in ch.fJ(*pn, *[xf[j] - dx[j, t] * hh for j in range(6)])], dtype=complex)
        D['Y1'].append([[int(round(v * SC)) for v in row] for row in real(linear.product(linear.product(-Y0, (Jp - Jn) / (2 * hh)), Y0))])
    return D


def certificate(ch, pcI, hI, start, digits=40, near=None, fast=True):
    """all numbers; pcI, hI whole numbers, start = six complex numbers near the zero, digits = digits in force when centre and slope were rounded;
    near: the centre when it is known, another zero gives (None, X); fast: with the compiled helper for the zero, whose matrices can differ in the last bit"""
    mp.mp.dps = digits
    pc = [mp.mpf(v) / SC for v in pcI]
    J0 = P0 = None
    if fast and os.environ.get('ZERO_HELPER'):
        z = zero(ch, start, pcI)
        if z is None:
            X = refine(ch, start, pc)
        elif z[3] > 1e-28:                                  # badly conditioned zero: 113 bits do not settle the last digit
            X = refine(ch, z[0], pc)
        else:
            X = z[0]
            if digits == 40:
                J0, P0 = z[1:3]
    else:
        X = refine(ch, start, pc)
    if near and max(abs(mp.re(X[i]) * SC - near[i]) + abs(mp.im(X[i]) * SC - near[6 + i]) for i in range(6)) > 1 << 40:
        return None, X
    mp.mp.dps = digits
    D = build(ch, X, pc, J0, P0)
    D['pc'], D['h'] = list(pcI), list(hI)
    ok, worst, r = radius.tune(D, ch.slopes, 3)
    D['rR'], D['rI'] = list(r[:6]), list(r[6:])
    return D, X


def exact_fields(D):
    return list(D['pc']) + list(D['h']) + list(D['cR']) + list(D['cI']) + list(D['rR']) + list(D['rI']) + [x for a in range(12) for x in D['V'][a]]


def inverse_fields(D):
    return [x for a in range(12) for x in D['Y'][a]] + [x for t in range(3) for a in range(12) for x in D['Y1'][t][a]]


def pack_fixed(vals, W):
    off, P = 1 << (W - 1), 0
    for i, v in enumerate(vals):
        P |= (v + off) << (W * i)
    return P


def short_float(v, M, E=7):
    """sign, E bits of exponent, M bits of mantissa, rounded half up"""
    a = abs(v)
    e = max(a.bit_length() - M, 0)
    m = (a + (1 << (e - 1))) >> e if e > 0 else a
    if m >> M:
        e += 1
        m = (a + (1 << (e - 1))) >> e
    return (1 if v < 0 else 0) | (e << 1) | (m << (1 + E))


def pack(D, M):
    """(W, P): width and packed number as they stand in the Lean text; M = 0: all 642 numbers with W bits, M = 12, 16, 24: Y and Y1 with M bits of mantissa"""
    a, b = exact_fields(D), inverse_fields(D)
    if not M:
        W = max(abs(f) for f in a + b).bit_length() + 2
        return W, pack_fixed(a + b, W)
    W = max(abs(f).bit_length() for f in a) + 2
    P, o = pack_fixed(a, W), W * 66
    for j, v in enumerate(b):
        P |= short_float(v, M) << (o + (8 + M) * j)
    return W, P


# ---- radius.parts by a compiled helper (radius_helper.c, needs GMP): the same whole numbers, some thirty times faster.  Set RADIUS_HELPER to the program.
PROCS = {}


def _serialize(roots):
    idx, lines, res = {}, [], []
    for r in roots:
        stack = [(r, False)]
        while stack:
            e, done = stack.pop()
            if id(e) in idx:
                continue
            t = e[0]
            if t in ('cst', 'var'):
                idx[id(e)] = len(lines)
                lines.append('C %d %d' % (e[1], e[2]) if t == 'cst' else 'V %d' % e[1])
                continue
            kids = e[1:2] if t in ('neg', 'conj') else e[1:3]
            if not done:
                stack.append((e, True))
                stack += [(c, False) for c in kids if id(c) not in idx]
                continue
            idx[id(e)] = len(lines)
            lines.append('%s %s' % ({'neg': 'N', 'conj': 'J', 'add': 'A', 'sub': 'S', 'mul': 'M'}[t], ' '.join(str(idx[id(c)]) for c in kids)))
        res.append(idx[id(r)])
    return lines, res


def _parts(D, slopes, deg):
    key = (os.getpid(), id(slopes))
    p = PROCS.get(key)
    if p is None:
        lf, rf = _serialize(D['F'][:6])
        ls, rs = _serialize([slopes[i][j] for i in range(6) for j in range(6)])
        p = subprocess.Popen([os.environ['RADIUS_HELPER']], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1 << 20)
        p.stdin.write('DAG F %d\n%s\nDAG S %d\n%s\nROOTF %s\nROOTS %s\n' % (len(lf), '\n'.join(lf), len(ls), '\n'.join(ls), ' '.join(map(str, rf)), ' '.join(map(str, rs))))
        p.stdin.flush()
        if not p.stdout.readline().startswith('READY'):
            raise RuntimeError('the helper did not start')
        PROCS[key] = p
    v = [deg, 3, 6] + D['pc'] + D['h'] + D['cR'] + D['cI'] + [x for r in D['V'] for x in r] + inverse_fields(D) + list(D['rR']) + list(D['rI'])
    p.stdin.write('PARTS ' + ' '.join(map(str, v)) + '\n')
    p.stdin.flush()
    a, b = p.stdout.readline().split(), p.stdout.readline().split()
    m = [int(x) for x in b[1:]]
    return [int(x) for x in a[1:]], [m[12 * i:12 * i + 12] for i in range(12)]


if os.environ.get('RADIUS_HELPER'):
    radius.parts = _parts
