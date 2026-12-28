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
"""One certificate over one box: polynomials for the zero and for the inverse of the Jacobian, and radii that the exact test accepts.

The polynomials are fitted to the zeros at Chebyshev nodes in double precision and rounded to units of 2^-64.  The two norms of the
test (residual and contraction) are whole numbers, computed without any rounding of their own by rowtest.c.

The files were made with a matrix library on three kinds of processors, and the last binary digits of the fit depend on the kind: on
the order in which a sum is added and on which products are rounded alone.  numbers.c does each such step in the order of each kind,
and the constant matrices of the fit stand in data/fit.xz for each kind.  So the digits do not depend on the machine.
"""
import ctypes
import lzma
import math
import os
import struct

from numbers_c import LIB, doubles, ints, library, size
from zeros import UNIT

N = 7
CODES = dict(var=0, cst=1, add=2, sub=3, mul=4, neg=5, kmul=6, pow=7, cstD=8)
KINDS = {'a': (0, 256), 'b': (0, 128), 'd': (1, 192)}      # letter in the table: order in the linear systems, length of the pieces in which a sum is added
FIT = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data', 'fit.xz')


# ---- the equations as a straight-line program ----
class Program:
    def __init__(self):
        self.lines, self.constants = [], {}

    def add(self, line):
        self.lines.append(line)
        return len(self.lines) - 1

    def constant(self, line):
        if line not in self.constants:
            self.constants[line] = self.add(line)
        return self.constants[line]


def binary(c):
    """whole numbers a, b, e with (a + i b) / 2^e = c"""
    c = complex(c)
    a, u = float(c.real).as_integer_ratio()
    b, v = float(c.imag).as_integer_ratio()
    e = max(u.bit_length() - 1, v.bit_length() - 1)
    return a * (2 ** e // u), b * (2 ** e // v), e


class Register:
    """a line of a program; arithmetic with it writes further lines"""
    __slots__ = ('program', 'i')

    def __init__(self, program, i):
        self.program, self.i = program, i

    def new(self, *line):
        return Register(self.program, self.program.add(line))

    def index(self, other):
        if isinstance(other, Register):
            return other.i
        a, b, e = binary(other)
        return self.program.constant(('cst', a, b)) if e == 0 else self.program.constant(('cstD', a, b, e))

    def __add__(self, other):
        return self if not isinstance(other, Register) and other == 0 else self.new('add', self.i, self.index(other))

    def __radd__(self, other):
        return self if not isinstance(other, Register) and other == 0 else self.new('add', self.index(other), self.i)

    def __sub__(self, other):
        return self if not isinstance(other, Register) and other == 0 else self.new('sub', self.i, self.index(other))

    def __rsub__(self, other):
        return self.new('sub', self.index(other), self.i)

    def __mul__(self, other):
        if isinstance(other, Register):
            return self.new('mul', self.i, other.i)
        if other == 1:
            return self
        a, b, e = binary(other)
        return self.new('kmul', self.i, a, b) if e == 0 else self.new('mul', self.program.constant(('cstD', a, b, e)), self.i)

    __rmul__ = __mul__

    def __neg__(self):
        return self.new('neg', self.i)


def trace(tree, env):
    op = tree[0]
    if op == 'var':
        return env[tree[1]]
    if op == 'cst':
        re, im = tree[1] / UNIT, tree[2] / UNIT
        return complex(re, im) if im != 0 else re
    if op == 'neg':
        return -trace(tree[1], env)
    a, b = trace(tree[1], env), trace(tree[2], env)
    return a + b if op == 'add' else a - b if op == 'sub' else a * b


def body_of(rows):
    """(lines behind the ten inputs z_0 .. z_6, p_0 .. p_2; the lines that hold the seven rows)"""
    P = Program()
    x = [Register(P, P.add(('var', a))) for a in range(N)]
    p = [Register(P, P.add(('var', N + b))) for b in range(3)]
    out = [trace(r, p + x).i for r in rows]
    return P.lines[N + 3:], out


def test_program(body, out):
    """the program of the exact test: inputs p, centre c, deviation y; unknowns c + y; then the body with its inputs renamed"""
    move = lambda r: (2 * N + 3 + r if r < N else r - N) if r < N + 3 else 3 * N + 3 + (r - N - 3)

    def renamed(line):
        op = line[0]
        if op in ('var', 'cst', 'cstD'):
            return line
        if op == 'neg':
            return op, move(line[1])
        if op == 'kmul':
            return op, move(line[1]), line[2], line[3]
        return op, move(line[1]), move(line[2])
    first = [('var', i) for i in range(2 * N + 3)] + [('add', 3 + j, N + 3 + j) for j in range(N)]
    return first + [renamed(line) for line in body], [move(o) for o in out]


# ---- polynomials in the three parameters, |u| <= 1 ----
def monomials(degree):
    """the order of the fits"""
    return [(a, b, g - a - b) for g in range(degree + 1) for a in range(g + 1) for b in range(g - a + 1)]


def monomials_of_lean(degree):
    """the order of the lists in the Lean files"""
    return [(d - i, i - j, j) for d in range(degree + 1) for i in range(d + 1) for j in range(i + 1)]


def packed(numbers):
    """one whole number: 96 binary digits a coefficient, size times two plus sign, lowest first (a size of 2^95 or more is an OverflowError)"""
    return int.from_bytes(b''.join([(abs(v) << 1 | (v < 0)).to_bytes(12, 'little') for v in numbers]), 'little')


longs = lambda a: (ctypes.c_int64 * len(a))(*a)
wide = lambda a: b''.join([int(x).to_bytes(16, 'little', signed=True) for x in a])
unwide = lambda b, n: [int.from_bytes(b.raw[16 * i:16 * i + 16], 'little') for i in range(n)]


def unpack(folder):
    """data/fit.xz: the constant matrices of the fit as each kind of processor computed them; one file of plain double numbers for each.
    A line: name, kinds, rows, columns, base, numbers.  Base -: the numbers as they are, 16 hexadecimal digits each; base a: how many
    double numbers further than in the matrix of kind a (the kinds differ only in the last digits)"""
    first = {}
    for line in lzma.open(FIT, 'rt'):
        name, kinds, rows, columns, base, x = line.rstrip('\n').split(' ', 5)
        if base == '-':
            b = first[name] = bytes.fromhex(x)
        else:
            n = len(first[name]) // 8
            b = struct.pack('<%dq' % n, *[u + int(v) for u, v in zip(struct.unpack('<%dq' % n, first[name]), x.split())])
        for kind in kinds:
            with open(os.path.join(folder, 'fit.%s.%s.%s.%s' % (kind, name, rows, columns)), 'wb') as f:
                f.write(b)


def matrices(kind, dc, dy):
    """{name: (rows, columns, numbers by rows)}"""
    r, folder = {}, os.environ['BOXES_LIB']
    want = {'few': 'few', 'nodes%d' % dc: 'nodes', 'start%d' % dc: 'start', 'centre%d' % dc: 'centre', 'inverse%d-%d' % (dc, dy): 'inverse'}
    for f in os.listdir(folder):
        q = f.split('.')
        if q[0] == 'fit' and q[1] == kind and q[2] in want:
            with open(os.path.join(folder, f), 'rb') as g:
                b = g.read()
            r[want[q[2]]] = int(q[3]), int(q[4]), doubles(struct.unpack('<%dd' % (len(b) // 8), b))
    return r


def product(A, B, n, piece=1 << 20):
    """A B for a constant matrix A and a complex matrix B with n columns, added up in pieces of a fixed length"""
    m, k, a = A
    cut = [0]
    while cut[-1] < k:
        r = k - cut[-1]
        cut.append(cut[-1] + (piece if r >= 2 * piece else (r // 2 + 3) // 4 * 4 if r > piece else r))
    C = (ctypes.c_double * (2 * m * n))()
    if library('numbers').product(m, k, n, a, B, len(cut), ints(cut), C):
        raise MemoryError
    return C


def below_one(b):
    """is the largest eigenvalue of (b b; b b), all numbers >= 0, below 1?  (the least and the greatest quotient of b x and x for a positive x enclose it)"""
    x = [1.] * len(b)
    for _ in range(100000):
        y = [sum(u * v for u, v in zip(r, x)) for r in b]
        q = [u / v for u, v in zip(y, x)]
        if max(q) < .5 or min(q) >= .5:
            break
        m = max(y)
        x = [u / m + 1e-9 * v for u, v in zip(y, x)]
    return max(q) < .5


class Certifier:
    fits = {}

    def __init__(self, rows, degrees, kind):
        """degrees: degree of the centre, of the inverse, of the arithmetic of the residual and of the slopes; kind: letter of the processor"""
        self.degrees, (self.form, self.piece) = degrees, KINDS[kind]
        body, out = body_of(rows)
        prog, places = test_program(body, out)
        q = []
        for t in prog:
            o = t[0]
            q.append((t[1], 0, 0, 0) if o in ('var', 'neg') else (0, 0, t[1], t[2]) if o == 'cst' else (t[3], 0, t[1], t[2]) if o == 'cstD' else (t[1], 0, t[2], t[3]) if o == 'kmul' else (t[1], t[2], 0, 0))
        a, b, kr, ki = zip(*q)
        self.program = (len(prog), ints([CODES[t[0]] for t in prog]), ints(a), ints(b), longs(kr), longs(ki), ints(places))
        # the equations in double precision, constants worked out beforehand
        known, e = {}, []
        for i, t in enumerate([('var', i) for i in range(N + 3)] + body):
            o, v = t[0], None
            if o == 'cst':
                v = complex(t[1], t[2])
            elif o == 'cstD':
                v = complex(t[1], t[2]) / 2.0 ** t[3]
            elif o in ('add', 'sub', 'mul') and t[1] in known and t[2] in known:
                x, y = known[t[1]], known[t[2]]
                v = x + y if o == 'add' else x - y if o == 'sub' else x * y
            elif o == 'neg' and t[1] in known:
                v = -known[t[1]]
            elif o == 'kmul' and t[1] in known:
                v = complex(t[2], t[3]) * known[t[1]]
            if v is not None:
                known[i] = v
                e.append((CODES['cst'], 0, 0, v.real, v.imag))
            else:
                e.append((CODES[o], t[1], t[2] if o in ('add', 'sub', 'mul') else 0, float(t[2]) if o == 'kmul' else 0., float(t[3]) if o == 'kmul' else 0.))
        a, b, c, kr, ki = zip(*e)
        self.equations, self.out = (len(e), ints(a), ints(b), ints(c), doubles(kr), doubles(ki), N), ints(out)
        self.orderC = monomials_of_lean(degrees[0])
        self.placeC, self.placeY = ([monomials(d).index(m) for m in monomials_of_lean(d)] for d in degrees[:2])
        key = (kind,) + degrees[:2]
        if key not in Certifier.fits:
            Certifier.fits[key] = matrices(*key)
        self.fit = Certifier.fits[key]
        n, _, u = self.fit['nodes']
        self.nodes = [u[3 * i:3 * i + 3] for i in range(n)]
        self.few = [(u, v, w) for u in (-.9, 0., .9) for v in (-.9, 0., .9) for w in (-.9, 0., .9)]

    def newton(self, X, P, steps, tol):
        """Newton's method at many points: X, start values, is changed in place; the largest value of an equation at the end, and the derivatives"""
        n = len(P)
        r, J = (ctypes.c_double * n)(), (ctypes.c_double * (2 * n * N * N))()
        bad = library('numbers').newton(*self.equations, n, X, doubles([v for p in P for v in p]), self.out, steps, ctypes.c_double(tol), r, J, self.form)
        if bad > 1:
            raise MemoryError
        return float('inf') if bad else max(r), J

    def norms(self, data, radii=None):
        """residual norms (radii None) or slope norms at given radii, whole numbers in units of 2^-64"""
        dc, dy, dr, ds = self.degrees
        L, n = library('rowtest'), N if radii is None else N * N
        room, out = LIB['room'], ctypes.create_string_buffer(16 * n)
        head = (dr if radii is None else ds, N) + self.program + (data[0], data[1], dc, data[2], dy)
        rc = L.residual(*head, *room, out) if radii is None else L.slopes(*head, wide([radii[l] + radii[N + l] for l in range(N)]), *room, out)
        return unwide(out, n) if rc == 0 else None

    def certificate(self, p0, H, z):
        """the certificate over the box p0 +- H above the zero near z"""
        x = doubles([v for c in z for v in (c.real, c.imag)])
        if not self.newton(x, [p0], 30, 1e-15)[0] < 1e-9:
            raise ArithmeticError('no zero at the middle of the box')
        Z = doubles(list(x) * 27)
        for t in (.5, 1.):
            worst, _ = self.newton(Z, [[p0[b] + H[b] * t * u[b] for b in range(3)] for u in self.few], 12, 1e-12)
        if not worst <= 1e-6:
            raise ArithmeticError('no zeros at the few nodes')
        Z = product(self.fit['start'], product(self.fit['few'], Z, N), N)
        n = len(self.nodes)
        worst, J = self.newton(Z, [[p0[b] + H[b] * u[b] for b in range(3)] for u in self.nodes], 8, 1e-14)
        if not worst <= 1e-6 and not worst <= 1e-6 * max(1., max(size(complex(Z[i], Z[i + 1])) for i in range(0, len(Z), 2))):
            raise ArithmeticError('no zeros at the nodes')
        Y = (ctypes.c_double * (2 * n * N * N))()
        if library('numbers').inverse(n, N, J, Y, self.form):
            raise ValueError('inverse')
        sc, sy = product(self.fit['centre'], Z, N, self.piece), product(self.fit['inverse'], Y, N * N, self.piece)
        c, y = [round(v * 2.0 ** 64) for v in sc], [round(v * 2.0 ** 64) for v in sy]
        centre = [[[c[2 * (i * N + l) + k] for i in self.placeC] for k in (0, 1)] for l in range(N)]
        inverse = [[[[y[2 * (i * N * N + a * N + j) + k] for i in self.placeY] for k in (0, 1)] for j in range(N)] for a in range(N)]
        unit = [tuple(int(i == b) for i in range(3)) for b in range(3)]
        par = [{t: round(v * 2.0 ** 64) for t, v in (((0, 0, 0), p0[b]), (unit[b], H[b])) if round(v * 2.0 ** 64)} for b in range(3)]
        nc = len(self.orderC)
        e = [v for b in range(3) for v in [par[b].get(t, 0) for t in self.orderC] + [0] * nc] + [0] * (2 * nc * N) + [v for c in centre for q in c for v in q]
        data = (ints([1] * 3 + [0] * N + [1] * N), wide(e), wide([v for row in inverse for c in row for q in c for v in q]))
        radii, inner = self.radii(data)
        both = lambda c: (packed(c[0]), packed(c[1]))
        return dict(degrees=self.degrees, radii=radii, inner=inner, parameters=[sorted(q.items()) for q in par], centre=[both(c) for c in centre], inverse=[[both(c) for c in row] for row in inverse])

    def radii(self, data):
        """radii r with A + B r < r in whole numbers, and the inner radii A + B r"""
        A = self.norms(data)
        if A is None:
            raise OverflowError('residual')
        Af, best = [a / 2.0 ** 64 for a in A] * 2, None
        for f in (1.3, 1.7):
            r = [1.2 * f * a + 1e-18 for a in Af]
            for _ in range(5):
                R = [max(1, math.ceil(x * 2.0 ** 64) + 1) for x in r]
                B = self.norms(data, R)
                if B is None:
                    break
                left = [(A[a % N] << 64) + sum(B[(a % N) * N + b % N] * R[b] for b in range(2 * N)) for a in range(2 * N)]
                good = all(a < b << 64 for a, b in zip(left, R))
                worst = max(a / (b << 64) for a, b in zip(left, R))
                if best is None or worst < best[0]:
                    best = (worst, good, R, [-(-a >> 64) for a in left])
                b = [[B[i * N + j] / 2.0 ** 64 for j in range(N)] for i in range(N)]
                if good or not below_one(b):
                    break
                M = doubles([(i == j) - b[i % N][j % N] for i in range(2 * N) for j in range(2 * N)])
                y = doubles(Af)
                if library('numbers').solution(2 * N, M, y, self.form):
                    raise ValueError('solution')
                r = [f * v for v in y]
            if best and best[1]:
                break
        if not (best and best[1]):
            raise ArithmeticError('no radii found')
        return best[2], best[3]
