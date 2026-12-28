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
"""tube.py: the numbers of one box.

Three heavy bodies near an equilateral triangle, unknowns x = (a, S, T, V, Z, r, R03, X12, X13, X23), parameters
b = m1^(-1/6), c = m2/m3, k = (m1/m2)^(1/3).  Given are a box of the parameters and an approximate zero of the ten
equations at its centre.  Newton steps carry the zero to 9 x 9 x 9 nodes of the box; the ten unknowns are fitted by
polynomials of degree 6 in the three directions, the inverse of the derivative by polynomials of degree 3, and all
coefficients are rounded to multiples of 2^-64.  Nothing here has to be believed: the theorem in the Lean file tests these
numbers exactly.

Last digits.  The files were made with a matrix library on three kinds of processors (a, b, c), and its last digits depend on
the processor: the order in which a sum is added, which products are rounded alone.  numbers.c does every such step in the
order of each kind, and data/fit.txt.zst holds the constant matrices of the fit as each kind computed them.  So the numbers
come out to the last digit on every machine with ordinary double precision."""
import atexit, ctypes, math, os, shutil, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
N, DC, DY = 10, 6, 3
KIND = {'a': (0, 256), 'b': (0, 128), 'c': (1, 192)}      # form of the elimination (0: AVX-512, 1: AVX2), numbers added up in one piece


def rows(x, p):
    """the ten equations.  With m1 = b^(-6): the ring condition a a + a + 1 = 0 for the shape of the triangle, the six
    distance equations and the three equilibrium equations, each divided by its power of b, c and k"""
    b, c, k = p
    a, S, T, V, Z, r, R03, X12, X13, X23 = x
    b2 = b * b
    h = b2 * b2
    k2 = k * k
    k3 = k2 * k
    ck = c * k3
    kk = ck * h
    e = 1 + a
    E0 = a * T + V
    F1 = e * S + b2 * V
    W2 = a * S - b2 * (e * T)
    W3 = S + b2 * T
    R01 = k2 * r
    U = (a + a * R01) - e * (b2 * Z + R03)
    t1 = k3 - E0 * F1
    t2 = 1 + E0 * W2
    t3 = 1 + c * (E0 * W3)
    s12 = F1 * W2
    s13 = c * (F1 * W3)
    s23 = W2 * W3
    y12 = X12 * X12
    y13 = X13 * X13
    y23 = X23 * X23
    A12 = 3 * (a * X12) + h * (h * (y12 * X12) - 3 * (e * y12))
    A13 = h * (3 * (a * y13) + h * (y13 * X13)) - 3 * (e * X13)
    A23 = 3 * X23 + kk * (3 * y23 + kk * (y23 * X23))
    B12 = h * (s12 * s12) - 2 * s12
    B13 = h * (s13 * s13) - 2 * s13
    B23 = 2 * s23 + kk * (s23 * s23)
    G = W2 * X12 + W3 * X13
    G2 = (G + F1 * X12) - ck * (W3 * X23)
    G3 = (G + F1 * X13) - ck * (W2 * X23)
    return [a * a + e,
            r * r * r * (t1 * t1) - 1,
            U * U * U * (t2 * t2) + 1,
            R03 * R03 * R03 * (t3 * t3) - 1,
            (A12 + B12) + h * (A12 * B12),
            (A13 + B13) + h * (A13 * B13),
            (A23 + B23) + kk * (A23 * B23),
            ((S * Z + T * ((a * (2 + R01) - e * U) - R03)) + 2 * (V * R01)) + b2 * G,
            (T * (a * ((2 + R01) + U) - 1) + V * ((R01 + U) - e)) + b2 * G2,
            Z * E0 + (G3 + a * G2)]


# ---------------------------------------------------------------- the equations as a list of steps
class Step:
    """a value of the straight-line program: its number in the list"""
    todo = []

    def __init__(s, *t):
        s.i = len(Step.todo)
        Step.todo.append(t + (0,) * (4 - len(t)))

    def __add__(s, o): return Step('add', s.i, (o if isinstance(o, Step) else Step('cst', 0, 0, o)).i)

    def __radd__(s, o): return Step('add', Step('cst', 0, 0, o).i, s.i)

    def __sub__(s, o): return Step('sub', s.i, (o if isinstance(o, Step) else Step('cst', 0, 0, o)).i)

    def __mul__(s, o): return Step('mul', s.i, o.i) if isinstance(o, Step) else Step('kmul', s.i, 0, o)
    __rmul__ = __mul__


Doubles = lambda v: (ctypes.c_double * len(v))(*v)
Ints = lambda v: (ctypes.c_int * len(v))(*v)
_x = [Step('var', i) for i in range(N + 3)]
_out = Ints([s.i for s in rows(_x[:N], _x[N:])])
_op = dict(var=0, cst=1, add=2, sub=3, mul=4, neg=5, kmul=6)
PROGRAM = (len(Step.todo), Ints([_op[t[0]] for t in Step.todo]), Ints([t[1] for t in Step.todo]), Ints([t[2] for t in Step.todo]),
           Doubles([float(t[3]) for t in Step.todo]), Doubles([0.] * len(Step.todo)), N)


# ---------------------------------------------------------------- the C part
def compiled():
    """folder with numbers.so: the one named in TUBE_LIB, or a new one that goes when the program ends"""
    d = os.environ.get('TUBE_LIB')
    if d and os.path.exists(os.path.join(d, 'numbers.so')): return d
    d = tempfile.mkdtemp(prefix='tubes')
    atexit.register(shutil.rmtree, d, True)
    for own in (['-march=native'], []):                   # the processor's own instructions: speed, not digits
        try: r = subprocess.run([os.environ.get('CC', 'cc'), '-O3', '-ffp-contract=off'] + own + ['-shared', '-fPIC', '-o', os.path.join(d, 'numbers.so'), os.path.join(HERE, 'numbers.c'), '-lm'], stderr=subprocess.PIPE)
        except FileNotFoundError: sys.exit('a C compiler is needed (cc, or CC=...)')
        if r.returncode == 0: return d
    sys.exit(r.stderr.decode())


def monomials(d):
    """exponents, the order of the rows of the matrices of the fit"""
    return [(i, j, g - i - j) for g in range(d + 1) for i in range(g + 1) for j in range(g - i + 1)]


def printed(d):
    """exponents, the order in the Lean file"""
    return [(g - i, i - j, j) for g in range(d + 1) for i in range(g + 1) for j in range(i + 1)]


ORDER_X = [monomials(DC).index(m) for m in printed(DC)]
ORDER_Y = [monomials(DY).index(m) for m in printed(DY)]
START = [(u, v, w) for u in (-.9, 0., .9) for v in (-.9, 0., .9) for w in (-.9, 0., .9)]


def setup(kind, fit):
    """kind: a, b or c; fit: the lines of data/fit.txt.zst (matrix, kinds, rows, columns, numbers)"""
    global LIB, FORM, PIECE, M, NODES
    LIB = ctypes.CDLL(os.path.join(compiled(), 'numbers.so'))
    FORM, PIECE = KIND[kind]
    M = {}
    for l in fit.split('\n'):
        t = l.split()
        if t and kind in t[1]: M[t[0]] = int(t[2]), int(t[3]), Doubles(struct.unpack('<%dd' % (int(t[2]) * int(t[3])), bytes.fromhex(t[4])))
    u = M['U_6'][2]
    NODES = [tuple(u[i:i + 3]) for i in range(0, len(u), 3)]


def product(name, B, n, piece=1 << 20):
    """a constant matrix times a complex matrix with n columns, added up in pieces of a fixed length"""
    m, k, a = M[name]
    cut = [0]
    while cut[-1] < k:
        r = k - cut[-1]
        cut.append(cut[-1] + (piece if r >= 2 * piece else (r // 2 + 3) // 4 * 4 if r > piece else r))
    C = (ctypes.c_double * (2 * m * n))()
    if LIB.product(m, k, n, a, B, len(cut), Ints(cut), C): raise MemoryError
    return C


def newton(X, P, steps, tol):
    """X: approximate zeros one after the other, changed in place; P: the parameters.  Largest value of an equation (infinity when a
    number is not finite) and the derivatives"""
    n = len(P)
    f, J = (ctypes.c_double * n)(), (ctypes.c_double * (2 * n * N * N))()
    bad = LIB.newton(*PROGRAM, n, X, Doubles([v for p in P for v in p]), _out, steps, ctypes.c_double(tol), f, J, FORM)
    if bad > 1: raise MemoryError
    return math.inf if bad or any(v != v for v in f) else max(f), J


def distance(A, B):
    return max(math.hypot(A[i] - B[i], A[i + 1] - B[i + 1]) for i in range(0, len(A), 2))


def at_nodes(p, h, x, two):
    """the zero and the derivative at the nodes; two steps out from the centre, eight where two are not enough.
    two: the two steps are kept without a look at the first (the rule under which the boxes marked so were made)"""
    for n in (2, 8):
        Z = Doubles(list(x) * 27)
        for k in range(1, n + 1):
            r = newton(Z, [[p[j] + h[j] * (k / n) * u[j] for j in range(3)] for u in START], 12, 1e-12)[0]
            if r > 1e-6 and not (two and k == 1 and r < math.inf): break
        else:
            Z0 = product('Q_6', product('P27', Z, N), N)
            Z = Doubles(list(Z0))
            r, J = newton(Z, [[p[j] + h[j] * u[j] for j in range(3)] for u in NODES], 8, 1e-14)
            if two: return Z, J
            if r > 1e-6 * max(1., max(math.hypot(Z[i], Z[i + 1]) for i in range(0, len(Z), 2))): continue
            if n == 8 or distance(Z, Z0) <= .1 * distance(Z0, list(x) * len(NODES)) + 1e-9: return Z, J
        if two: break
    raise ValueError('no zero at the nodes')


def pack(v):
    """real numbers -> one integer: 96 bits each, first number lowest, last bit of a field = sign, unit 2^-64"""
    o = []
    for t in v:
        t = int(round(t * 2. ** 64))
        o.append((-2 * t + 1 if t < 0 else 2 * t).to_bytes(12, 'little'))
    return int.from_bytes(b''.join(o), 'little')


def numbers(p, h, x, two=False):
    """box (centre p, half widths h), approximate zero x (20 numbers: real part, imaginary part, ..) -> the 10 pairs of the centre
    polynomials, the 10 x 10 pairs of the inverse"""
    x = Doubles(x)
    if not newton(x, [p], 30, 1e-15)[0] < 1e-9: raise ValueError('no zero at the centre')
    Z, J = at_nodes(p, h, x, two)
    Y = (ctypes.c_double * (2 * len(NODES) * N * N))()
    if LIB.inverse(len(NODES), N, J, Y, FORM): raise ValueError('inverse')
    c, y = product('PC_6', Z, N, PIECE), product('PY_6_3', Y, N * N, PIECE)
    part = lambda m, order, columns, l: tuple(pack([m[2 * (i * columns + l) + q] for i in order]) for q in (0, 1))
    return [part(c, ORDER_X, N, l) for l in range(N)], [[part(y, ORDER_Y, N * N, N * i + j) for j in range(N)] for i in range(N)]
