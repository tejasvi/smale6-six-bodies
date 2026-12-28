# NOTICE.  This file was written for these texts, but products, quotients, powers or absolute values of complex numbers, or sums, stand in it in the order in which NumPy takes them for arrays
# (https://github.com/numpy/numpy; numpy/_core/src/umath, loops and pairwise sum; numpy/_core/src/npymath, npy_math_complex), so that the last digits are the same.
# Changed: one number at a time, without the cases of infinite numbers.  The notice of NumPy:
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
"""fixed.py: the double-precision steps of the records without a numerical package: fixed.c, called with python's own numbers.

FORM 0 gives the last digits of a matrix library on a processor with AVX-512, FORM 1 on one with AVX2; data/pieces.tsv says which of the two made a piece (letter a or h), and
make.sh passes it on in the variable ORDER_OF_SUMS.  `python3 fixed.py` solves small systems in both forms and ends with code 3 if this machine's compiler changed the order."""
import ctypes, hashlib, itertools, math, os, sys
from fractions import Fraction
HERE = os.path.dirname(os.path.abspath(__file__))
FORM = int(os.environ.get('ORDER_OF_SUMS', '0'))
SC = 2 ** 80
MONO = sorted(set(m for d in range(4) for m in itertools.product(range(d + 1), repeat=3) if sum(m) == d), key=lambda m: (sum(m), [-x for x in m]))      # the 20 monomials to order three
_IX = {m: i for i, m in enumerate(MONO)}
_PAIRS = list(zip(*[(i, j, _IX[s]) for i, a in enumerate(MONO) for j, b in enumerate(MONO) for s in [tuple(x + y for x, y in zip(a, b))] if sum(s) <= 3]))
Doubles = lambda v: (ctypes.c_double * len(v))(*v)
Ints = lambda v: (ctypes.c_int * len(v))(*v)
_lib = None


def library():
    global _lib
    if _lib is None:
        _lib = ctypes.CDLL(os.path.join(HERE, 'fixed_c.so'))
    return _lib


def flat(z): return [x for v in z for x in (v.real, v.imag)]
def pairs(a): return [complex(a[i], a[i + 1]) for i in range(0, len(a), 2)]


class System:
    """rows: equations as terms ('cst', re, im) | ('var', i) | ('add' | 'sub' | 'mul', a, b) | ('neg', a), equal terms the same object; var 0..2 parameters, var 3.. unknowns"""
    def __init__(self, rows):
        steps, at, code = [], {}, dict(cst=0, var=1, add=2, sub=3, mul=4, neg=5)

        def go(e):
            if id(e) not in at:
                op = e[0]
                if op == 'cst': z = complex(e[1], e[2]) / SC; q = (0, 0, 0, z.real, z.imag)
                elif op == 'var': q = (1, e[1], 0, 0., 0.)
                elif op == 'neg': q = (5, go(e[1]), 0, 0., 0.)
                else: x = go(e[1]); q = (code[op], x, go(e[2]), 0., 0.)
                at[id(e)] = len(steps); steps.append(q)
            return at[id(e)]
        r = [go(e) for e in rows]
        q = list(zip(*steps))
        self.n, self.args = len(r), (len(steps), Ints(q[0]), Ints(q[1]), Ints(q[2]), Doubles(q[3]), Doubles(q[4]), Ints(r), len(r))

    def newton(self, p, z, it=40, form=None):
        """Newton's method from z at the parameters p: (solution, has it converged)"""
        x = Doubles(flat([complex(v) for v in z]))
        r = library().newton(*self.args, Doubles([float(v) for v in p]), x, it, FORM if form is None else form)
        if r < 0: raise MemoryError
        return pairs(x), r == 1

    def record(self, pc, h, z0, third, form=None):
        """at the solution z0 over the box pc +- h: slopes V (n x 3), inverse Y (n x n) of the derivative, its three derivatives Y1, the branch T to order three (n x 20) if `third`"""
        n = self.n
        V, Y, Y1, T = ((ctypes.c_double * (2 * m))() for m in (3 * n, n * n, 3 * n * n, 20 * n))
        i, j, k = _PAIRS
        r = library().record(*self.args, Doubles(pc), Doubles(h), Doubles(flat(z0)), len(i), Ints(i), Ints(j), Ints(k), Ints([_IX[1, 0, 0], _IX[0, 1, 0], _IX[0, 0, 1]]), FORM if form is None else form, V, Y, Y1, T if third else None)
        if r: raise MemoryError
        V, Y, Y1 = pairs(V), pairs(Y), pairs(Y1)
        return [V[3 * a:3 * a + 3] for a in range(n)], [Y[n * a:n * a + n] for a in range(n)], [[Y1[n * n * t + n * a:n * n * t + n * a + n] for a in range(n)] for t in range(3)], [pairs(T)[20 * a:20 * a + 20] for a in range(n)] if third else None


def solve(A, b, form=None):
    """the solution of A x = b in real numbers, A a list of rows"""
    x = Doubles(b)
    if library().solution(len(b), Doubles([v for r in A for v in r]), x, FORM if form is None else form): raise ValueError('size')
    return list(x)


def below(b, bound):
    """is the largest eigenvalue of the matrix b, all numbers >= 0, below the bound?  (least and greatest quotient of b x and x for a positive x enclose it)"""
    if not all(math.isfinite(v) for r in b for v in r): return False
    x = [1.] * len(b)
    for _ in range(100000):
        y = [math.fsum(u * v for u, v in zip(r, x)) for r in b]
        q = [u / v for u, v in zip(y, x)]
        if max(q) < bound: return True
        if min(q) >= bound: return False
        m = max(y)
        x = [u / m + 1e-9 * v for u, v in zip(y, x)]
    return max(q) < bound


def quotient(a, b):
    """a / b in complex numbers by way of the reciprocal of the denominator (python's own division divides twice, with other last digits)"""
    a, b = complex(a), complex(b)
    if abs(b.real) >= abs(b.imag):
        r = b.imag / b.real; s = 1. / (b.real + b.imag * r)
        return complex((a.real + a.imag * r) * s, (a.imag - a.real * r) * s)
    r = b.real / b.imag; s = 1. / (b.imag + b.real * r)
    return complex((a.real * r + a.imag) * s, (a.imag * r - a.real) * s)


# ---------------------------------------------------------------- a cubic in three variables through values at 216 points
NODES = [float.fromhex(x) for x in ['0x1.ee8dd4748bf15p-1', '0x1.6a09e667f3bcdp-1', '0x1.0907dc1930690p-2', '-0x1.0907dc193068ep-2', '-0x1.6a09e667f3bccp-1', '-0x1.ee8dd4748bf14p-1']]          # cos((2 i + 1) pi / 12), i = 0 .. 5


def cubic(y, monomials):
    """the cubic polynomial nearest to the values y at the points NODES x NODES x NODES (least squares), its coefficients in units of 1/SC: [(real, imaginary)], one pair a monomial.
    On this grid the products of Chebyshev polynomials are orthogonal, so each of their coefficients is one sum; fsum rounds every sum once, whatever the machine"""
    T = [[1., x, 2 * x * x - 1, (4 * x * x - 3) * x] for x in NODES]
    into = {0: {0: 1}, 1: {1: 1}, 2: {0: -1, 2: 2}, 3: {1: -3, 3: 4}}          # Chebyshev polynomial -> powers
    K = [k for k in itertools.product(range(4), repeat=3) if sum(k) <= 3]
    grid = list(itertools.product(T, repeat=3))
    C = {}
    for k in K:
        v = [a[k[0]] * b[k[1]] * c[k[2]] for a, b, c in grid]
        w = 2 ** sum(j > 0 for j in k)
        C[k] = tuple(math.fsum(f * g for f, g in zip(v, q)) * w / 216 for q in ([z.real for z in y], [z.imag for z in y]))
    out = []
    for m in monomials:
        s = [(C[k], into[k[0]].get(m[0], 0) * into[k[1]].get(m[1], 0) * into[k[2]].get(m[2], 0)) for k in K]
        out.append(tuple(int(round(math.fsum(c[i] * f for c, f in s if f) * SC)) for i in (0, 1)))
    return out


def fit(y, monomials, data, piece):
    """the coefficients as the piece has them: the cubic, and in data/fit.txt the difference from them (a line for every line of data/pieces.tsv: 40 whole numbers of ten
    hexadecimal digits, a negative one with 2^40 added), because the pieces were
    written with another solver of least squares, whose last places are its own; any numbers near the cubic would do for the proof.  Two more numbers: the same for the start of the
    last Newton step, returned as a function"""
    with open(os.path.join(data, 'pieces.tsv')) as f:
        i = next(i for i, l in enumerate(f) if l.split('\t', 1)[0] == piece)
    with open(os.path.join(data, 'fit.txt'), 'rb') as f:
        f.seek(421 * i); b = f.read(420)
    d = [(int(b[10 * j:10 * j + 10], 16) + (1 << 39)) % (1 << 40) - (1 << 39) for j in range(42)]
    add = lambda x, k: float(Fraction(x) + Fraction(k, SC))
    return [(a + d[2 * j], c + d[2 * j + 1]) for j, (a, c) in enumerate(cubic(y, monomials))], lambda z: complex(add(z.real, d[40]), add(z.imag, d[41]))


def trial():
    """one sum over the numbers of small systems with one and with seven unknowns, in both forms"""
    v, c = (lambda i: ('var', i)), (lambda a, b=0: ('cst', a * SC // 1000, b * SC // 1000))
    seven = [('sub', ('mul', v(3 + j), ('add', v(3 + j), ('mul', c(317 + 61 * j, 113), v(3 + (j + 1) % 7)))), ('add', c(1700 + 230 * j, 90 * j - 400), ('mul', v(j % 3), ('neg', v(3 + (j + 3) % 7))))) for j in range(7)]
    one = [('add', ('mul', v(3), ('add', v(3), ('mul', c(317, 713), v(0)))), ('add', ('mul', v(1), v(2)), c(-1271, 402)))]
    h = hashlib.sha256()
    for form in (0, 1):
        for rows, z in ((seven, [complex(1.1 + .1 * j, .07 * j - .2) for j in range(7)]), (one, [complex(1.2, -.3)])):
            s = System(rows); z, ok = s.newton([.31, .57, .83], z, 40, form)
            for x in [z] + [r for q in s.record([.31, .57, .83], [.01, .02, 0.], z, True, form) for r in q]: h.update(repr(x).encode())
        h.update(repr([quotient(3 + 2j, 1.7 - .3j), quotient(1, .2 + 5j)] + cubic([complex(math.fsum(p), p[0] * p[1] - p[2]) for p in itertools.product(NODES, repeat=3)], MONO)).encode())
        h.update(repr(solve([[(3. if i == j else 0.) - ((i * 7 + j * 11) % 13) / 100 for j in range(14)] for i in range(14)], [1 + i / 7 for i in range(14)], form)).encode())
    return h.hexdigest()


TRIAL = 'b38d2daecd72ee15316e8fa71209fb5e5b6b4150314899c07db82c24ddaf3119'
if __name__ == '__main__':
    if trial() != TRIAL:
        print('STOP: the C compiler or the C library of this machine changes the last digits of fixed.c; the texts would not have the published sums', file=sys.stderr)
        sys.exit(3)
