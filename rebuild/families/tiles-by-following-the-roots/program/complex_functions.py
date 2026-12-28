# SPDX-License-Identifier: PSF-2.0
#
# Copyright (c) 2001 Python Software Foundation; All Rights Reserved
#
# The steps of cmath.sqrt and cmath.log (Modules/cmathmodule.c) and of a power of a complex number (Objects/complexobject.c) of CPython, under the licence of Python
# (LICENSE.PYTHON beside this file). Changed: written out in Python, with the length of a complex number as an argument, for numbers of moderate size only; everything else goes to the
# functions of the interpreter.
import cmath, math

ok = lambda a, b: 1e-150 < a + b < 1e150

def functions(length):
    """abs, sqrt, log and broken powers of complex numbers, with the function length(a, b) for the length"""
    _abs, _sqrt, _log = abs, cmath.sqrt, cmath.log
    def absolute(z):
        if type(z) is complex:
            a, b = _abs(z.real), _abs(z.imag)
            if ok(a, b): return length(a, b)
        return _abs(z)
    def sqrt(z):
        z = complex(z); a, b = _abs(z.real), _abs(z.imag)
        if not ok(a, b): return _sqrt(z)
        a /= 8.0; s = 2.0 * math.sqrt(a + length(a, b / 8.0)); d = b / (2.0 * s)
        return complex(s, math.copysign(d, z.imag)) if z.real >= 0 else complex(d, math.copysign(s, z.imag))
    def log(z, *base):
        if base: return _log(z, *base)
        z = complex(z); a, b = _abs(z.real), _abs(z.imag)
        if not ok(a, b): return _log(z)
        h = length(a, b)
        if 0.71 <= h <= 1.73: m, n = (a, b) if a > b else (b, a); r = math.log1p((m - 1) * (m + 1) + n * n) / 2.0
        else: r = math.log(h)
        return complex(r, math.atan2(z.imag, z.real))
    def power(z, x):
        """z ** x for a real x that is no whole number"""
        z = complex(z); a, b = _abs(z.real), _abs(z.imag)
        if not ok(a, b): return z ** x
        l = length(a, b) ** x; t = math.atan2(z.imag, z.real) * x; return complex(l * math.cos(t), l * math.sin(t))
    return absolute, sqrt, log, power
