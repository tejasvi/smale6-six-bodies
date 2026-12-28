# The sum with a running correction is the method of A. Neumaier (1974) in the order of steps of the function sum() of CPython:
# Copyright (c) 2001-2025 Python Software Foundation, PSF-2.0; the licence text stands in THIRD_PARTY of this release.
"""The equation of the common tube U of a piece: as a term (rowN2) and in double precision with its derivative (poly_val)."""
from fractions import Fraction as F
import affine as GA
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

def total(z):
    """the sum of complex numbers with a correction for lost digits, as the function sum of Python 3.14 forms it"""
    out = []
    for part in ([x.real for x in z], [x.imag for x in z]):
        hi, lo = (part[0], 0.0)
        for x in part[1:]:
            t = hi + x
            lo += hi - t + x if abs(hi) >= abs(x) else x - t + hi
            hi = t
        out.append(hi + lo if lo and abs(lo) < float('inf') else hi)
    return complex(out[0], out[1])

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
    f = total([c[k] * w ** k for k in range(5)])
    df = total([k * c[k] * w ** (k - 1) for k in range(1, 5)])
    return (f, df)
