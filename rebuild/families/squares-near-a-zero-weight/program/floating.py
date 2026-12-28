# SPDX-License-Identifier: PSF-2.0
# The steps of sqrt, log and exp of a complex number are those of CPython (Modules/cmathmodule.c), Copyright (c) 2001 Python Software Foundation; All Rights Reserved, under the licence of
# Python (LICENSE.PYTHON beside this file). Changed: written in Python, with the length of a complex number in two ways, for numbers of moderate size.
"""Complex numbers with the same last digits under every version of Python.

The first run was done with two of them. In 3.14 a sum of complex numbers carries a correction, and the length was computed with a fused multiply-add; in 3.13 the numbers
were added one after the other, and the length was computed without it. The last digits follow. Both ways are written out here; `choose` sets one (A: the first, B: the second).

`number` is Python's own complex number where its products and quotients are made of single rounded steps. On some processors (ARM) they are fused; there the class Z takes its place."""
import math, os
import steps
class Z:
    __slots__ = ('real', 'imag')
    def __init__(s, a, b=0.0): s.real = a; s.imag = b
    def __add__(s, o): return Z(s.real + o.real, s.imag + o.imag) if o.__class__ is Z else Z(s.real + o, s.imag)
    __radd__ = __add__
    def __sub__(s, o): return Z(s.real - o.real, s.imag - o.imag) if o.__class__ is Z else Z(s.real - o, s.imag)
    def __rsub__(s, o): return Z(o - s.real, -s.imag)
    def __neg__(s): return Z(-s.real, -s.imag)
    def __mul__(s, o):
        if o.__class__ is not Z: return Z(s.real * o, s.imag * o)
        a, b, c, d = s.real, s.imag, o.real, o.imag; return Z(a * c - b * d, a * d + b * c)
    def __rmul__(s, o): return Z(o * s.real, o * s.imag)
    def __truediv__(s, o):
        if o.__class__ is not Z: return Z(s.real / o, s.imag / o)
        a, b, c, d = s.real, s.imag, o.real, o.imag
        if abs(c) >= abs(d): r = d / c; n = c + d * r; return Z((a + b * r) / n, (b - a * r) / n)
        r = c / d; n = c * r + d; return Z((a * r + b) / n, (b * r - a) / n)
    def __rtruediv__(s, o):
        c, d = s.real, s.imag
        if abs(c) >= abs(d): r = d / c; n = c + d * r; return Z(o / n, (-o * r) / n)
        r = c / d; n = c * r + d; return Z((o * r) / n, -o / n)
    def __pow__(s, n):
        r, p = None, s
        while True:
            if n & 1: r = p if r is None else r * p
            n >>= 1
            if not n: return r
            p = p * p
    def __eq__(s, o): return s.real == o.real and s.imag == o.imag
def _single_steps():
    """whether Python's own complex numbers agree with Z on 200 products, quotients and powers"""
    x = 0.7312; L = []
    for _ in range(400): x = (x * 1103.515245 + 0.12345) % 3.1; L.append(x - 1.55)
    for a, b, c, d in zip(L[0::4], L[1::4], L[2::4], L[3::4]):
        u, v, z, w = complex(a, b), complex(c, d), Z(a, b), Z(c, d)
        if not all(p.real == q.real and p.imag == q.imag for p, q in ((u * v, z * w), (u / v, z / w), (a / v, a / w), (u ** 3, z ** 3), (u ** 5, z ** 5))): return False
    return True
number = complex if _single_steps() and os.environ.get('COMPLEX') != 'Z' else Z
def _step(hi, lo, x):
    t = hi + x; return t, lo + ((hi - t) + x if abs(hi) >= abs(x) else (x - t) + hi)
def _corrected(L):
    hi, lo = L[0], 0.0
    for x in L[1:]: hi, lo = _step(hi, lo, x)
    return hi + lo if lo and math.isfinite(lo) else hi
def sum_corrected(L):
    """the sum with Neumaier's correction, for the real and the imaginary parts"""
    L = list(L); return number(_corrected([z.real for z in L]), _corrected([z.imag for z in L]))
def sum_plain(L):
    s = number(0.0, 0.0)
    for z in L: s = s + z
    return s
def choose(way):
    global sum, length
    sum = sum_corrected if way == 'A' else sum_plain; length = steps.length_fused if way == 'A' else steps.length_plain
choose('A')
def size(z): return length(abs(z.real), abs(z.imag))
def sqrt(z):
    a, b = abs(z.real), abs(z.imag); a /= 8.0; s = 2.0 * math.sqrt(a + length(a, b / 8.0)); d = b / (2.0 * s); return number(s, math.copysign(d, z.imag)) if z.real >= 0 else number(d, math.copysign(s, z.imag))
def cube_root(z):
    """exp(log(z) / 3)"""
    a, b = abs(z.real), abs(z.imag); h = length(a, b)
    if h == 0.0: return number(0.0, 0.0)
    if 0.71 <= h <= 1.73: m, n = (a, b) if a > b else (b, a); r = steps.log1p((m - 1) * (m + 1) + n * n) / 2.0
    else: r = steps.log(h)
    r = steps.exp(r / 3); t = steps.atan2(z.imag, z.real) / 3; return number(r * steps.cos(t), r * steps.sin(t))
