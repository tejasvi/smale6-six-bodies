"""cnum.py: complex numbers as pairs of floats, every operation one by one (the only fused operation stands in hypot.py): the same bits on every machine

The functions div and root follow step by step the division and the square root of Python's own complex numbers: CPython 3.14, Objects/complexobject.c (_Py_c_quot) and Modules/cmathmodule.c (cmath_sqrt_impl).
Changed: written in Python for pairs of floats; the branches for infinite, undefined and subnormal numbers are left out, such numbers do not occur here.
Copyright (c) 2001 Python Software Foundation; All Rights Reserved.  SPDX-License-Identifier: PSF-2.0   (its text: LICENSE_PSF-2.0.txt beside this file)"""
from math import copysign, sqrt
from hypot import hyp
def mul(a, b): return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]
def add(a, b): return a[0] + b[0], a[1] + b[1]
def sub(a, b): return a[0] - b[0], a[1] - b[1]
def neg(a): return -a[0], -a[1]
def scale(s, a): return s * a[0], s * a[1]
def div(a, b):
    if abs(b[0]) >= abs(b[1]):
        if b[0] == 0.: raise ZeroDivisionError
        r = b[1] / b[0]; d = b[0] + b[1] * r; return (a[0] + a[1] * r) / d, (a[1] - a[0] * r) / d
    r = b[0] / b[1]; d = b[0] * r + b[1]; return (a[0] * r + a[1]) / d, (a[1] * r - a[0]) / d
def root(z):
    if z[0] == 0. and z[1] == 0.: return 0., z[1]
    ax = abs(z[0]) / 8.; ay = abs(z[1]); s = 2. * sqrt(ax + hyp(ax, ay / 8.)); d = ay / (2. * s); return (s, copysign(d, z[1])) if z[0] >= 0. else (d, copysign(s, z[1]))
