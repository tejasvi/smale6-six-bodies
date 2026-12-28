# SPDX-License-Identifier: PSF-2.0
# The steps of the square root and of a power of a complex number are those of CPython (Modules/cmathmodule.c, Objects/complexobject.c), Copyright (c) 2001 Python Software Foundation; All
# Rights Reserved, under the licence of Python (LICENSE.PYTHON beside this file). Changed: written in Python, for numbers of moderate size.
"""Sum, length, square root, power and exponential of complex numbers in double precision with the same last digits under every version of Python and every C library.

The squares were first computed with Python 3.14. There a sum of complex numbers carries a correction, and the length was taken with a fused multiply-add. The programs use
the plain names sum, abs, cmath.sqrt, cmath.exp, math.cos, math.sin; `install` puts these functions in their place. Everything that is no double precision number goes to Python's own functions."""
import builtins, cmath, math
import steps
_sum, _abs, _sqrt, _exp, _cos, _sin = builtins.sum, builtins.abs, cmath.sqrt, cmath.exp, math.cos, math.sin
usual = lambda a, b: 1e-150 < a + b < 1e150
def _step(hi, lo, x):
    t = hi + x; return t, lo + ((hi - t) + x if _abs(hi) >= _abs(x) else (x - t) + hi)
def _corrected(L, start):
    hi, lo = float(start), 0.0
    for x in L: hi, lo = _step(hi, lo, x)
    return hi + lo if lo and math.isfinite(lo) else hi
def total(L, start=0):
    """the sum with Neumaier's correction, for the real and the imaginary parts each by itself"""
    L = list(L); K = {type(x) for x in L} | {type(start)}
    if not K <= {int, bool, float, complex} or not K & {float, complex}: return _sum(L, start)
    if complex not in K:
        s = start; i = 0
        while i < len(L) and type(s) is not float: s = s + L[i]; i += 1
        return _corrected(L[i:], s)
    s = start; i = 0
    if type(s) is not complex: i = next(k for k, x in enumerate(L) if type(x) is complex); s = total(L[:i], s) + L[i]; i += 1
    return complex(_corrected([x.real for x in L[i:]], s.real), _corrected([x.imag for x in L[i:] if type(x) is complex], s.imag))
def length(z):
    if type(z) is complex:
        a, b = _abs(z.real), _abs(z.imag)
        if usual(a, b): return steps.length_fused(a, b)
    return _abs(z)
def sqrt(z):
    z = complex(z); a, b = _abs(z.real), _abs(z.imag)
    if not usual(a, b): return _sqrt(z)
    a /= 8.0; s = 2.0 * math.sqrt(a + steps.length_fused(a, b / 8.0)); d = b / (2.0 * s)
    return complex(s, math.copysign(d, z.imag)) if z.real >= 0 else complex(d, math.copysign(s, z.imag))
def power(z, x):
    """z ** x for a real x; when z is not real and positive, only for an x that is no whole number"""
    if type(z) is float and z > 0: return steps.power(z, x)
    if type(z) is not complex or not usual(_abs(z.real), _abs(z.imag)): return z ** x
    r = steps.power(steps.length_fused(_abs(z.real), _abs(z.imag)), x); t = steps.atan2(z.imag, z.real) * x; return complex(r * steps.cos(t), r * steps.sin(t))
def exponential(z):
    """e^z, for an exponent of moderate size"""
    z = complex(z); l = steps.exp(z.real) if z.real else 1.0; return complex(l * steps.cos(z.imag), l * steps.sin(z.imag))
def install(): builtins.sum, builtins.abs, cmath.sqrt, cmath.exp, math.cos, math.sin, builtins.cpow = total, length, sqrt, exponential, steps.cos, steps.sin, power
if __name__ == '__main__':
    import random, sys
    r = random.Random(1); n = [0] * 5; g = lambda: r.gauss(0, 1) * 2.0 ** r.randrange(-30, 30)
    for k in range(100000):
        L = [complex(g(), g()) for _ in range(r.randrange(1, 9))]; R = [z.real for z in L]; M = L + R; r.shuffle(M); z = L[0]
        for j, (a, b) in enumerate(((total(L), _sum(L)), (total(R), _sum(R)), (total([3] + M + [2]), _sum([3] + M + [2])), (sqrt(z), _sqrt(z)), (power(z, 1.0 / 3.0), z ** (1.0 / 3.0)))): n[j] += a != b
    Y = [r.uniform(-7, 7) for _ in range(100000)]; e = _sum(exponential(complex(0, y)) != _exp(complex(0, y)) for y in Y), 0, _sum(steps.cos(y) != _cos(y) for y in Y), _sum(steps.sin(y) != _sin(y) for y in Y), _sum(steps.power(10.0, y) != 10 ** y for y in Y)
    print(sys.version.split()[0], 'different from the built-in: sums', n[:3], 'square roots', n[3], 'cube roots', n[4], 'lengths', _sum(length(z) != _abs(z) for z in (complex(g(), g()) for _ in range(100000))), 'of 100000; exponential', e[0], 'cosine', e[2], 'sine', e[3], 'powers of ten', e[4], 'cubes', _sum(power(a, 3.0) != a ** 3 for a in (r.uniform(.2, 3) for _ in range(100000))))
