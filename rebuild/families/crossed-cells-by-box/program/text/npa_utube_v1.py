# The sum with a running correction is the method of A. Neumaier (1974) in the order of steps of the function sum() of CPython:
# Copyright (c) 2001-2025 Python Software Foundation, PSF-2.0; the licence text stands in THIRD_PARTY of this release.
import os, sys, json
from fractions import Fraction as F
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'ext'))
import gk_aa_v1 as GA
SC = GA.SC
K1 = ('cst', SC, 0)
K2 = ('add', K1, K1)
KI = ('cst', 0, SC)

def var(i):
    return ('var', i)

def mul(a, b):
    return ('mul', a, b)

def add(a, b):
    return ('add', a, b)

def sub(a, b):
    return ('sub', a, b)

def cpw(e, n):
    r = K1
    for _ in range(n):
        r = mul(r, e)
    return r
EA = add(var(2), KI)

def eB(p):
    return add(var(2), KI) if p else sub(var(2), KI)
EM3 = sub(K1, add(mul(var(0), var(0)), mul(mul(var(1), var(1)), mul(var(0), var(0)))))

def rowN2(d2, d3):
    return add(add(add(cpw(eB(d2), 2), mul(mul(cpw(EM3, 3), cpw(eB(d3), 2)), cpw(var(3), 2))), mul(mul(mul(cpw(var(1), 3), cpw(var(0), 3)), var(3)), mul(add(K2, mul(mul(cpw(var(1), 3), cpw(var(0), 3)), var(3))), add(cpw(eB(d2), 2), mul(cpw(var(0), 6), mul(cpw(EA, 2), cpw(var(3), 2))))))), mul(cpw(var(0), 6), mul(cpw(EA, 2), cpw(var(3), 2))))

def csum(v):
    """the sum of complex numbers as sum() makes it since Python 3.14: for Python's own complex numbers real and imaginary part each with a running correction, for other kinds (numpy's) one plain addition after the other"""
    it = iter(v)
    z = 0 + next(it)
    if type(z) is not complex:
        for x in it:
            z = z + x
        return z
    s = [z.real, z.imag]
    e = [0.0, 0.0]
    for z in it:
        if type(z) not in (complex, float, int):
            z = complex(s[0] + e[0] if e[0] else s[0], s[1] + e[1] if e[1] else s[1]) + z
            for x in it:
                z = z + x
            return z
        z = complex(z)
        for i, x in enumerate((z.real, z.imag)):
            t = s[i] + x
            e[i] += s[i] - t + x if abs(s[i]) >= abs(x) else x - t + s[i]
            s[i] = t
    return complex(s[0] + e[0] if e[0] else s[0], s[1] + e[1] if e[1] else s[1])


def poly_val(near, s, r, T, w, b2, b3):
    A = T + 1j
    B2 = T + b2 * 1j
    B3 = T + b3 * 1j
    m3 = 1 - s ** 2 - r ** 2 * s ** 2
    mid = s ** 6 * A ** 2 + r ** 6 * s ** 6 * B2 ** 2 + m3 ** 3 * B3 ** 2
    if near:
        c = [B2 ** 2, 2 * r ** 3 * s ** 3 * B2 ** 2, mid, 2 * r ** 3 * s ** 9 * A ** 2, r ** 6 * s ** 12 * A ** 2]
    else:
        c = [r ** 6 * s ** 12 * A ** 2, 2 * r ** 6 * s ** 9 * A * B2, mid, 2 * s ** 3 * A * B2, B2 ** 2]
    f = csum((c[k] * w ** k for k in range(5)))
    df = csum((k * c[k] * w ** (k - 1) for k in range(1, 5)))
    return (f, df)

def arad(k, h, l, e):
    return GA.arad((0, list(l[:k]), e), h)
