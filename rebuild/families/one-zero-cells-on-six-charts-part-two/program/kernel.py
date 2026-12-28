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
"""kernel.py: the certificate of one solution over one box of three parameters.

Given: a chart (charts/<name>.py: ten polynomial equations in ten complex unknowns and three real parameters), a box, and the solution at the middle of the box in double
precision.  The certificate consists of whole numbers at the scale 2^64: the centres of the ten unknowns as polynomials of degree 6 in the box coordinates (each from -1 to 1),
an approximate inverse of the linear part with entries of degree 3, and radii.  The first two are guesses: the solution is followed to 9 x 9 x 9 points of the box by Newton's
method, there the linear part is inverted, and polynomials are fitted.  The radii come from the exact test in whole numbers that Lean repeats (row_test.c).

The last digits of the guesses hang on numpy's library for matrices: on its kernels, and on the length of the pieces in which it takes a long sum, which follows the processor's
cache.  The files were made on processors of three kinds: a = AMD with AVX-512 (pieces of 256 terms), b = Intel with AVX-512 (128), c = processors without AVX-512 (192).  The
kind is chosen by the environment (DIGITS) before numpy starts.  Here the long sums are taken in product.c in pieces of that length, and the fixed matrices of the fit are stored
(data/fit.xz), so one machine with AVX-512 writes all three kinds."""
import ctypes, lzma, os, struct
KIND = os.environ.get('DIGITS', 'a')
PIECE = dict(a=256, b=128, c=192)[KIND]
for _k, _v in ((('OPENBLAS_CORETYPE', 'HASWELL'), ('NPY_DISABLE_CPU_FEATURES', 'X86_V4 AVX512_ICL AVX512_SPR')) if KIND == 'c' else (('OPENBLAS_CORETYPE', 'SkylakeX'),)) + (
        ('OPENBLAS_NUM_THREADS', '1'), ('OMP_NUM_THREADS', '1'), ('MKL_NUM_THREADS', '1')):
    os.environ[_k] = _v
import warnings
warnings.filterwarnings('ignore', message='.*NPY_DISABLE_CPU_FEATURES.*')      # numpy says so when there is no AVX-512 to be switched off
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
N, DC, DY, LR, LM = 10, 6, 3, 8, 6                 # unknowns; degrees of the centres, of the inverse, of the two evaluations of the test
ONE = 1 << 64
UNITS = {(1, 0, 0): 0, (0, 1, 0): 1, (0, 0, 1): 2}


def fit_order(d):
    """exponents of degree up to d in the order of the columns of the fit"""
    return [(a, b, g - a - b) for g in range(d + 1) for a in range(g + 1) for b in range(g - a + 1)]


def file_order(d):
    """exponents of degree up to d in the order of the Lean files"""
    return [(g - i, i - j, j) for g in range(d + 1) for i in range(g + 1) for j in range(i + 1)]


# ---------------------------------------------------------------- the equations as a list of steps
class Reg:
    """the result of a step; + - * write further steps"""
    __slots__ = ('P', 'i')

    def __init__(self, P, i):
        self.P, self.i = P, i

    def constant(self, o):
        """a number with a power of two below it"""
        n, d = float(o).as_integer_ratio()
        t = ('cst', n, 0) if d == 1 else ('cstD', n, 0, d.bit_length() - 1)
        if t not in self.P['known']:
            self.P['known'][t] = self.step(*t)
        return self.P['known'][t]

    def step(self, *t):
        self.P['steps'].append(t)
        return len(self.P['steps']) - 1

    def of(self, o):
        return o.i if isinstance(o, Reg) else self.constant(o)

    def __add__(self, o):
        return self if not isinstance(o, Reg) and o == 0 else Reg(self.P, self.step('add', self.i, self.of(o)))

    def __radd__(self, o):
        return self if o == 0 else Reg(self.P, self.step('add', self.of(o), self.i))

    def __sub__(self, o):
        return self if not isinstance(o, Reg) and o == 0 else Reg(self.P, self.step('sub', self.i, self.of(o)))

    def __rsub__(self, o):
        return Reg(self.P, self.step('sub', self.of(o), self.i))

    def __mul__(self, o):
        if isinstance(o, Reg):
            return Reg(self.P, self.step('mul', self.i, o.i))
        if o == 1:
            return self
        n, d = float(o).as_integer_ratio()
        return Reg(self.P, self.step('kmul', self.i, n, 0) if d == 1 else self.step('mul', self.constant(o), self.i))
    __rmul__ = __mul__

    def __neg__(self):
        return Reg(self.P, self.step('neg', self.i))


def steps_of(rows):
    """the equations rows(y, p) traced once: the steps behind the 13 inputs, and the numbers of the ten results"""
    P = dict(steps=[('var', i) for i in range(N + 3)], known={})
    y = [Reg(P, i) for i in range(N + 3)]
    out = [r.i for r in rows(y[:N], y[N:])]
    return P['steps'][N + 3:], out


def for_the_test(body, out):
    """the same steps with the inputs of the test: parameters, centres and distances from the centres apart"""
    at = lambda r: 2 * N + 3 + r if r < N else r - N if r < N + 3 else 2 * N + r        # noqa: E731
    move = {'var': lambda t: t, 'cst': lambda t: t, 'cstD': lambda t: t, 'neg': lambda t: ('neg', at(t[1])), 'kmul': lambda t: ('kmul', at(t[1]), t[2], t[3])}
    two = lambda t: (t[0], at(t[1]), at(t[2]))                                          # noqa: E731
    return [('var', i) for i in range(2 * N + 3)] + [('add', 3 + j, N + 3 + j) for j in range(N)] + [move.get(t[0], two)(t) for t in body], [at(r) for r in out]


def evaluate(steps, env):
    """values and derivatives by the first ten inputs at many points at once; None is a derivative that vanishes"""
    v, g = [], []
    for t in steps:
        op = t[0]
        if op == 'var':
            a, d = env[t[1]], None
            if t[1] < N:
                d = np.zeros((N, a.shape[0]), complex)
                d[t[1]] = 1
        elif op == 'cst':
            a, d = complex(t[1], t[2]), None
        elif op == 'cstD':
            a, d = complex(t[1], t[2]) / 2.0 ** t[3], None
        elif op == 'neg':
            a, d = -v[t[1]], None if g[t[1]] is None else -g[t[1]]
        elif op == 'kmul':
            c = complex(t[2], t[3])
            a, d = c * v[t[1]], None if g[t[1]] is None else c * g[t[1]]
        else:
            x, y, gx, gy = v[t[1]], v[t[2]], g[t[1]], g[t[2]]
            if op == 'add':
                a, d = x + y, gy if gx is None else gx if gy is None else gx + gy
            elif op == 'sub':
                a, d = x - y, (None if gy is None else -gy) if gx is None else gx if gy is None else gx - gy
            else:
                a, d = x * y, (None if gy is None else x * gy) if gx is None else gx * y if gy is None else gx * y + x * gy
        v.append(a)
        g.append(d)
    return v, g


# ---------------------------------------------------------------- the two C programs
CODE = dict(var=0, cst=1, add=2, sub=3, mul=4, neg=5, kmul=6, cstD=8)
_lib = os.environ.get('CELL_LIB', HERE)
TEST, PRODUCT = ctypes.CDLL(_lib + '/row_test.so'), ctypes.CDLL(_lib + '/product.so')
TEST.room.restype, TEST.room.argtypes = ctypes.c_void_p, [ctypes.c_size_t]
SPACE = 1 << 30
ROOM = TEST.room(SPACE)


def int32(a):
    return (ctypes.c_int * len(a))(*a)


def int64(a):
    return (ctypes.c_int64 * len(a))(*a)


def int128(a):
    return b''.join([int(x).to_bytes(16, 'little', signed=True) for x in a])


def product(A, B):
    """A B for a real matrix A and a complex matrix B, the sums taken in pieces of the length that belongs to the kind"""
    k, cut, piece = A.shape[1], [0], PIECE
    while cut[-1] < k:
        m = k - cut[-1]
        cut.append(cut[-1] + (piece if m >= 2 * piece else (m // 2 + 3) // 4 * 4 if m > piece else m))
    A, B, p = np.ascontiguousarray(A, float), np.ascontiguousarray(B, complex), ctypes.c_void_p
    C = np.empty((A.shape[0], B.shape[1]), complex)
    PRODUCT.product(A.shape[0], k, B.shape[1], p(A.ctypes.data), p(B.ctypes.data), len(cut), int32(cut), p(C.ctypes.data))
    return C


# ---------------------------------------------------------------- the fixed matrices of the fit
def _fit():
    b, o = lzma.open(os.path.join(os.path.dirname(HERE), 'data', 'fit.xz')).read(), 0
    M = {}
    while o < len(b):
        name, r, c = struct.unpack_from('<4sii', b, o)
        M[name.decode().strip()] = np.frombuffer(b, '<f8', r * c, o + 12).reshape(r, c)
        o += 12 + 8 * r * c
    return {k: M.get(k + 'c', M[k]) if KIND == 'c' else M[k] for k in ('PC', 'PY', 'P27', 'Q', 'U')}


FIT = _fit()
# U: the 729 points of the box; PC, PY: values there -> coefficients of degree 6 and 3; P27: values at the 27 points of CORNERS -> a quadratic polynomial; Q: its terms at U
CORNERS = np.array([[u, v, w] for u in (-.9, 0, .9) for v in (-.9, 0, .9) for w in (-.9, 0, .9)])


def whole(coefficients, order):
    """coefficients (complex numbers) as whole numbers at the scale 2^64: {exponents: number} for the real and for the imaginary part, zeros left out"""
    re, im = {}, {}
    for t, c in zip(order, coefficients):
        a, b = int(round(float(c.real) * 2.0 ** 64)), int(round(float(c.imag) * 2.0 ** 64))
        if a:
            re[t] = a
        if b:
            im[t] = b
    return re, im


class Chart:
    def __init__(self, rows):
        self.steps, self.out = steps_of(rows)
        P, self.test_out = for_the_test(self.steps, self.out)
        self.steps = [('var', i) for i in range(N + 3)] + self.steps
        a, b, kr, ki = [], [], [], []
        for t in P:
            o = t[0]
            q = (t[1], 0, 0, 0) if o in ('var', 'neg') else (0, 0, t[1], t[2]) if o == 'cst' else (t[3], 0, t[1], t[2]) if o == 'cstD' else (t[1], 0, t[2], t[3]) if o == 'kmul' else (t[1], t[2], 0, 0)
            for s, x in zip((a, b, kr, ki), q):
                s.append(x)
        self.program = (N, len(P), int32([CODE[t[0]] for t in P]), int32(a), int32(b), int64(kr), int64(ki), int32(self.test_out))

    def equations(self, X, P):
        """values (points x 10) and linear parts (points x 10 x 10)"""
        v, g = evaluate(self.steps, [X[:, j] for j in range(N)] + [P[:, b].astype(complex) for b in range(3)])
        n = X.shape[0]
        zero = np.zeros((N, n), complex)
        return np.stack([np.broadcast_to(v[o], (n,)) for o in self.out], 1), np.stack([(zero if g[o] is None else g[o]) for o in self.out], 0).transpose(2, 0, 1)

    def newton(self, X, P, most, small):
        X = X.copy()
        for _ in range(most):
            f, J = self.equations(X, P)
            d = np.linalg.solve(J, f[..., None])[..., 0]
            X = X - d
            if np.all(np.max(np.abs(d), 1) <= small * np.maximum(1., np.max(np.abs(X), 1))) or not np.all(np.isfinite(X)):
                break
        return X, self.equations(X, P)[1]

    def certificate(self, p, h, x):
        """p, h: middle and half widths of the box; x: the solution at the middle.  Returns box, centres, inverse as {exponents: whole number}, radii, inner radii"""
        c, w = np.array(p, float), np.array(h, float)
        Z = np.tile(x, (27, 1))
        for t in (.5, 1.):
            Z = self.newton(Z, c + w * t * CORNERS, 12, 1e-12)[0]
        Z, J = self.newton(FIT['Q'] @ (FIT['P27'] @ Z), c + w * FIT['U'], 8, 1e-14)
        inverse = np.linalg.inv(J)
        sc, sy = product(FIT['PC'], Z), product(FIT['PY'], inverse.reshape(len(Z), N * N))
        centres = [whole(sc[:, j], fit_order(DC)) for j in range(N)]
        Y = [[whole(sy[:, a * N + j], fit_order(DY)) for j in range(N)] for a in range(N)]
        box = [{k: v for k, v in (((0, 0, 0), int(round(float(p[b]) * 2.0 ** 64))), (tuple(int(i == b) for i in range(3)), int(round(float(h[b]) * 2.0 ** 64)))) if v} for b in range(3)]
        radii, inner = self.radii(box, centres, Y)
        return box, centres, Y, radii, inner

    def radii(self, box, centres, Y):
        """the radii with which the exact test passes, and the inner radii"""
        o6, o3 = file_order(DC), file_order(DY)
        e = []
        for b in range(3):
            e += [box[b].get(t, 0) for t in o6] + [0] * len(o6)
        e += [0] * (2 * len(o6) * N)
        for re, im in centres:
            e += [re.get(t, 0) for t in o6] + [im.get(t, 0) for t in o6]
        y = [z.get(t, 0) for row in Y for entry in row for z in entry for t in o3]
        data = (int32([1] * 3 + [0] * N + [1] * N), int128(e), DC, int128(y), DY)
        A = self.sizes(TEST.values, LR, data, N)
        a = np.array([v / 2.0 ** 64 for v in A] * 2)
        best = None
        for f in (1.3, 1.7):
            r = 1.2 * f * a + 1e-18
            for _ in range(5):
                R = [max(1, int(np.ceil(v * 2.0 ** 64)) + 1) for v in r]
                B = self.sizes(TEST.slopes, LM, data, N * N, int128([R[j] + R[N + j] for j in range(N)]))
                left = [(A[i % N] << 64) + sum(B[(i % N) * N + j % N] * R[j] for j in range(2 * N)) for i in range(2 * N)]
                worst, passed, inner = max(l / (s << 64) for l, s in zip(left, R)), all(l < s << 64 for l, s in zip(left, R)), [-(-l >> 64) for l in left]
                M = np.array([v / 2.0 ** 64 for v in B]).reshape(N, N)
                M = np.block([[M, M], [M, M]])
                if best is None or worst < best[0]:
                    best = (worst, passed, R, inner)
                if passed or not np.max(np.abs(np.linalg.eigvals(M))) < 1:
                    break
                r = f * np.linalg.solve(np.eye(2 * N) - M, a)
            if best[1]:
                return best[2], best[3]
        raise ArithmeticError('no radii')

    def sizes(self, f, degree, data, n, *radii):
        o = ctypes.create_string_buffer(16 * n)
        if f(degree, *self.program, *data, *radii, ctypes.c_void_p(ROOM), ctypes.c_size_t(SPACE), o):
            raise ArithmeticError('a number is too large for the test in 128 bits')
        return [int.from_bytes(o.raw[16 * i:16 * i + 16], 'little') for i in range(n)]
