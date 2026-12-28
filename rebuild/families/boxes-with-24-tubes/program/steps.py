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
"""steps.py: the double-precision steps of the search without a numerical package: tubes.c, called with python's own numbers, and a few functions that are rounded once.

The records were first searched with numpy, whose library for matrices adds up in one order on processors with AVX-512 (FORM 0) and in another one on processors with AVX2 (FORM 1).
tubes.c holds both; data/forms.tsv names the one of every box, and make_text.py passes it on in the variable ORDER_OF_SUMS."""
import ctypes
import hashlib
import math
import os
import subprocess
import sys
import tempfile
from fractions import Fraction
HERE = os.path.dirname(os.path.abspath(__file__))
FORM = int(os.environ.get('ORDER_OF_SUMS', '0'))
Doubles = lambda v: (ctypes.c_double * len(v))(*v)
Ints = lambda v: (ctypes.c_int * len(v))(*v)
_lib = None


def library():
    """tubes.c and products.c, compiled at the first call into a folder of its own among the temporary files; TUBES_LIB = a folder that holds tubes_c.so already"""
    global _lib
    if _lib is None:
        d = os.environ.get('TUBES_LIB') or os.path.join(tempfile.gettempdir(), 'tubes_%s' % getattr(os, 'getuid', lambda: 0)())
        so = os.path.join(d, 'tubes_c.so')
        if not os.path.exists(so):
            os.makedirs(d, exist_ok=True)
            t = '%s.%d' % (so, os.getpid())
            for own in (['-march=native'], []):                            # the processor's own instructions: speed, not digits
                r = subprocess.run([os.environ.get('CC', 'cc'), '-O3', '-ffp-contract=off'] + own + ['-shared', '-fPIC', '-o', t, os.path.join(HERE, 'tubes.c'), os.path.join(HERE, 'products.c'), '-lm'], stderr=subprocess.PIPE)
                if r.returncode == 0:
                    break
            else:
                sys.exit(r.stderr.decode())
            os.replace(t, so)
        _lib = ctypes.CDLL(so)
        _lib.largest.restype = ctypes.c_double
    return _lib


def flat(z): return [x for v in z for x in (v.real, v.imag)]
def pairs(a): return [complex(a[k], a[k + 1]) for k in range(0, len(a), 2)]


def largest(z):
    """the largest absolute value"""
    return library().largest(len(z), Doubles(flat(z)))


def solve(A, b):
    """x with A x = b, A a list of rows"""
    x = Doubles(flat(b))
    if library().solution(len(b), Doubles([x for r in A for x in flat(r)]), x, FORM):
        raise ValueError('size')
    return pairs(x)


def times(A, x):
    """A x for rows of three"""
    y = (ctypes.c_double * (2 * len(A)))()
    library().three(len(A), Doubles([v for r in A for v in flat(r)]), Doubles(flat(x)), y, FORM)
    return pairs(y)


def quotient(a, b):
    """a / b by way of the reciprocal of the denominator (python's own division divides twice, with other last digits)"""
    a, b = complex(a), complex(b)
    if abs(b.real) >= abs(b.imag):
        r = b.imag / b.real
        s = 1. / (b.real + b.imag * r)
        return complex((a.real + a.imag * r) * s, (a.imag - a.real * r) * s)
    r = b.real / b.imag
    s = 1. / (b.imag + b.real * r)
    return complex((a.real * r + a.imag) * s, (a.imag * r - a.real) * s)


def power(x, n):
    """x ** n, the exact power rounded once (the power function of a C library misses that now and then)"""
    return float(Fraction(x) ** n)


def wave(x):
    """cosine and sine of the double x, rounded once"""
    x, t, k, s = Fraction(x), Fraction(1), 0, [Fraction(0), Fraction(0)]
    while abs(t) > Fraction(1, 1 << 140):
        s[k % 2] += t if k % 4 < 2 else -t
        k += 1
        t = t * x / k
        t = Fraction(round(t * (1 << 200)), 1 << 200)
    return float(s[0]), float(s[1])


class Program:
    """equations as a straight list of steps, equal terms once.  trees: {'cst': [re, im]} | {'var': i} | {'add' | 'sub' | 'mul': [a, b]} | {'neg': [a]}, whole numbers in units of 2^-80,
    var 0..2 = parameters, var 3.. = unknowns"""
    def __init__(self, trees):
        seen, q, code = {}, [], {'add': 3, 'sub': 4, 'mul': 6}

        def go(tr):
            k = next(iter(tr))
            a = tr[k]
            if k == 'cst':
                e = (2, int(a[0]), int(a[1]))
            elif k == 'var':
                e = (1, a, 0) if a < 3 else (0, a - 3, 0)
            elif k == 'neg':
                e = (5, go(a[0]), 0)
            else:
                x = go(a[0])
                e = (code[k], x, go(a[1]))
            if e not in seen:
                z = complex(e[1], e[2]) / (1 << 80) if e[0] == 2 else 0j
                seen[e] = len(q)
                q.append((e[0], 0 if e[0] == 2 else e[1], 0 if e[0] == 2 else e[2], z.real, z.imag))
            return seen[e]
        out = [go(t) for t in trees]
        q = list(zip(*q))
        self.args = len(q[0]), Ints(q[0]), Ints(q[1]), Ints(q[2]), Doubles(q[3]), Doubles(q[4]), Ints(out)

    def newton(self, z, c, its):
        """a solution near z at the parameters c, or nothing"""
        x = Doubles(flat([complex(v) for v in z]))
        r = library().start(*self.args, x, Doubles(c), its, FORM)
        if r < 0:
            raise MemoryError
        return pairs(x) if r else None

    def error(self, z, c):
        y = (ctypes.c_double * 14)()
        library().residual(*self.args, Doubles(flat(z)), Doubles(c), y)
        return largest(pairs(y))


def trial():
    """one sum over the numbers of small systems in both forms: does tubes.c, as this machine's compiler built it, keep the order of the arithmetic?"""
    h, L = hashlib.sha256(), library()
    P = lambda q, out: (len(q), Ints([x[0] for x in q]), Ints([x[1] for x in q]), Ints([x[2] for x in q]), Doubles([x[3] for x in q]), Doubles([x[4] for x in q]), Ints(out))
    n = lambda op, a=0, b=0, r=0., i=0.: (op, a, b, r, i)
    F = P([n(0, 0), n(0, 1), n(1, 0), n(1, 1), n(1, 2), n(6, 0, 0), n(6, 2, 1), n(3, 5, 6), n(2, 0, 0, 1.3, .1), n(4, 7, 8), n(6, 1, 1), n(6, 10, 0), n(6, 4, 0), n(3, 11, 12), n(2, 0, 0, .7, .2), n(4, 13, 14), n(3, 15, 3)], [9, 16])
    J = P([n(0, 0), n(0, 1), n(1, 0), n(1, 2), n(7, 0, 0, 2.), n(6, 1, 1), n(3, 5, 3), n(6, 1, 0), n(7, 7, 0, 2.)], [4, 2, 6, 8])
    seven = Program([{'sub': [{'mul': [{'var': 3 + j}, {'add': [{'var': 3 + j}, {'mul': [{'cst': [(317 + 61 * j) << 70, 113 << 70]}, {'var': 3 + (j + 1) % 7}]}]}]},
                              {'add': [{'cst': [(1700 + 230 * j) << 70, (90 * j - 400) << 70]}, {'mul': [{'var': j % 3}, {'neg': [{'var': 3 + (j + 3) % 7}]}]}]}]} for j in range(7)])
    c, w = Doubles([.31, .17, .23]), Doubles([.02, .03, .01])
    A = [[complex((3 if i == j else 0) + ((i * 7 + j * 11) % 13) / 100, ((i * 5 + j * 3) % 7) / 50) for j in range(8)] for i in range(8)]
    for form in (0, 1):
        z, Y, T, big = Doubles([1.1, 0., .4, .1]), (ctypes.c_double * (8 * 1728))(), (ctypes.c_double * (4 * 1728))(), (ctypes.c_double * 2)()
        L.centre(*F, *J, 2, z, c, 8, form)
        r = L.follow(*F, *J, 2, z, c, w, T, form)
        C = (ctypes.c_double * (2 * 1728))()
        L.coefficients(T, C)
        L.polynomial(3, Doubles([.3, .1, .2, -.4, .7, .9]), Ints([0, 0, 0, 1, 2, 0, 3, 0, 1]), C)
        L.inverses(*F, *J, 2, T, c, w, 0, Y, big, form)
        q, v, y = Doubles([x for j in range(7) for x in (1.1 + .1 * j, .07 * j - .2)]), Doubles([x / 7 for x in range(16)]), (ctypes.c_double * 14)()
        s = L.start(*seven.args, q, Doubles([.31, .57, .83]), 30, form)
        L.solution(8, Doubles([x for a in A for x in flat(a)]), v, form)
        L.three(7, Doubles([math.sqrt(k + .5) for k in range(42)]), Doubles([.3, .7, 1.1, -.2, .9, .4]), y, form)
        for x in (z, T, C, Y, big, q, v, y): h.update(bytes(x))
        h.update(repr((r, s)).encode())
    h.update(repr([power(.3712, 6), wave(.7), quotient(3 + 2j, 1.7 - .3j)]).encode())
    return h.hexdigest()


TRIAL = 'b8475f9aeb2a0097d43d04c4ccd5f05fb8b3a41e567f74a1c2f202c5a469981c'
