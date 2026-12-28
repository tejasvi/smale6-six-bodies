# The square root of a complex number is formed in the order of steps of the function cmath.sqrt of CPython (Modules/cmathmodule.c), written again here for single numbers:
# Copyright (c) 2001-2025 Python Software Foundation, PSF-2.0; the licence text stands in THIRD_PARTY of this release.
# The sum with a running correction is the method of A. Neumaier (1974) in the order of steps of the function sum() of CPython:
# Copyright (c) 2001-2025 Python Software Foundation, PSF-2.0; the licence text stands in THIRD_PARTY of this release.
"""same_digits.py: the functions whose last digit is not the same on every system.

The search programs of this folder choose their numbers by floating-point trials, so a file comes out again only if every rounding is the same. The length and the
square root of a complex number come from the C library; where it is built for processors with a fused multiply-add (Ubuntu 26.04 in its x86-64-v3 form) they end in
another digit now and then than on ordinary systems, whatever its version. sum() adds python's own complex numbers with a running correction since python 3.14 only.
The files of the proof were made with python 3.14 and with such a library. Importing this module puts the same calculations, written out from published formulas, in the place of abs, sum, numpy.sqrt and
cmath.sqrt wherever this system would answer otherwise. Where nothing differs nothing is replaced.

The cube root of numpy comes from the C library only where the AVX-512 functions of numpy are switched off; for these runs cube_root_glibc.py has its steps.

python3 same_digits.py prints what is replaced here and a check sum over 405,000 answers; it is the same on every system."""
import builtins
import cmath
import math
import os
import sys

import numpy as np

_abs, _sum, _sqrt, _csqrt = builtins.abs, builtins.sum, np.sqrt, cmath.sqrt


def _two(a, b):
    """a + b, rounded, and the exact error of it"""
    s = a + b
    t = s - a
    return s, (a - (s - t)) + (b - t)


def fma(a, b, c):
    """a b + c with a single rounding, for arrays (S. Boldo, G. Melquiond, Emulation of a FMA and correctly rounded sums: proved algorithms using rounding to odd, 2008)"""
    a, b, c = np.broadcast_arrays(np.asarray(a, float), np.asarray(b, float), np.asarray(c, float))
    p = a * b
    x, y = 134217729.0 * a, 134217729.0 * b
    ah, bh = x - (x - a), y - (y - b)
    al, bl = a - ah, b - bh
    e = al * bl - (((p - ah * bh) - al * bh) - ah * bl)
    t, f = _two(c, e)
    u, g = _two(p, t)
    z, r = _two(f, g)
    n = np.atleast_1d(z).copy().view(np.int64)
    r, w = np.atleast_1d(r), np.atleast_1d(z)
    n = n + np.where((r != 0) & (n & 1 == 0), np.where((r > 0) == (w > 0), 1, -1), 0)
    return u + n.view(np.float64).reshape(np.shape(z))


def length(x, y):
    """the square root of x^2 + y^2 for arrays, by the fused form of C. F. Borges, An improved algorithm for hypot(a, b), arXiv 1904.09481:
    the root of 2 b a + (a - b)^2 or of a a + b^2 for a >= b >= 0, the first product with full length. Before it a is brought to [1/2, 1) by a power of two."""
    x, y = np.abs(np.asarray(x, float)), np.abs(np.asarray(y, float))
    a, b = np.maximum(x, y), np.minimum(x, y)
    with np.errstate(all='ignore'):
        e = np.frexp(a)[1]
        p, q = np.ldexp(a, -e), np.ldexp(b, -e)
        s, d = q + q, p - q
        r = _sqrt(np.where(s >= p, fma(s, p, d * d), fma(p, p, q * q)))
        return np.where(q <= p * 2.0 ** -54, a + b, np.ldexp(r, e))


def root(z):
    """the square root of complex numbers for arrays: with d = |z| the larger part is the root of (d + |x|) / 2, the other one half of |y| divided by it"""
    z = np.asarray(z, complex)
    x, y = z.real, z.imag
    with np.errstate(all='ignore'):
        d = length(x, y)
        r = _sqrt(0.5 * (d + np.abs(x)))
        s = 0.5 * (np.abs(y) / r)
        re, im = np.where(x > 0, r, s), np.where(x > 0, s, r)
        h = _sqrt(0.5 * np.abs(y))
        re, im = np.where(x == 0, h, re), np.where(x == 0, h, im)
        g = _sqrt(np.abs(x))
        re, im = np.where(y == 0, np.where(x < 0, 0.0, g), re), np.where(y == 0, np.where(x < 0, g, 0.0), im)
    w = np.empty(z.shape, complex)
    w.real, w.imag = re, np.copysign(im, y)
    m = np.maximum(np.abs(x), np.abs(y))
    odd = ~(m < 2.0 ** 1000) | ((m < 2.0 ** -1000) & (m > 0))
    return np.where(odd, _sqrt(z), w) if odd.any() else w


def added(v, r=0):
    """what sum(v, r) gives in python 3.14: python's own real and complex numbers with the running correction of A. Neumaier (1974), all others one by one"""
    it = iter(v)
    if type(r) is int:
        for z in it:
            r = r + z
            if type(r) is not int:
                break
        else:
            return r
    if type(r) is float:
        s, e = r, 0.0
        for z in it:
            if type(z) is float or isinstance(z, int):
                x = float(z)
                t = s + x
                e += (s - t) + x if _abs(s) >= _abs(x) else (x - t) + s
                s = t
            else:
                r = (s + e if e and e - e == 0 else s) + z
                break
        else:
            return s + e if e and e - e == 0 else s
    if type(r) is complex:
        s, e = [r.real, r.imag], [0.0, 0.0]

        def end():
            return complex(*(p + q if q and q - q == 0 else p for p, q in zip(s, e)))
        for z in it:
            if type(z) is complex:
                w = (z.real, z.imag)
            elif isinstance(z, (int, float)):
                w = (float(z),)
            else:
                r = end() + z
                break
            for i, x in enumerate(w):
                t = s[i] + x
                e[i] += (s[i] - t) + x if _abs(s[i]) >= _abs(x) else (x - t) + s[i]
                s[i] = t
        else:
            return end()
    for z in it:
        r = r + z
    return r


try:
    from math import fma as _fma1, sqrt as _sqrt1

    def _length1(a, b):
        if a < b:
            a, b = b, a
        if b <= a * 2.0 ** -54:
            return a + b
        s, d = b + b, a - b
        return _sqrt1(_fma1(s, a, d * d)) if s >= a else _sqrt1(_fma1(a, a, b * b))
except ImportError:                                 # before python 3.13
    def _length1(a, b):
        return float(length(a, b))


def _length(z):
    """the length of one complex number; numbers without an end or near the ends of the range as the C library has them"""
    a, b = _abs(float(z.real)), _abs(float(z.imag))
    if 1e-130 < a < 1e130 and 1e-130 < b < 1e130:
        return _length1(a, b)
    return float(length(a, b)) if max(a, b) < 1e300 and (max(a, b) > 1e-290 or a == b == 0) else float(_abs(z))


def _root1(z):
    """the square root of one complex number"""
    x, y = z.real, z.imag
    if not 1e-130 < _abs(x) < 1e130 or not 1e-130 < _abs(y) < 1e130:
        return complex(root(z))
    d = _length1(_abs(x), _abs(y))
    if x > 0:
        r = math.sqrt(0.5 * (d + x))
        return complex(r, 0.5 * (y / r))
    s = math.sqrt(0.5 * (d - x))
    return complex(_abs(0.5 * (y / s)), math.copysign(s, y))


def _new_csqrt(z):
    """cmath.sqrt: the root of x / 8 + |z / 8| (so python's own steps), with the length from above"""
    z = complex(z)
    x, y = _abs(z.real), _abs(z.imag)
    if not 1e-130 < x < 1e130 or not 1e-130 < y < 1e130:
        return _csqrt(z)
    x /= 8.0
    s = 2.0 * math.sqrt(x + _length1(x, y / 8.0))
    d = y / (2.0 * s)
    return complex(s, math.copysign(d, z.imag)) if z.real >= 0 else complex(d, math.copysign(s, z.imag))


def _new_abs(z):
    return type(z.real)(_length(z)) if isinstance(z, complex) else _abs(z)


def _new_sqrt(x, *a, **k):
    return root(x)[()] if not a and not k and np.iscomplexobj(x) else _sqrt(x, *a, **k)


_KINDS = {complex} if sys.version_info >= (3, 12) else {complex, float}


def _new_sum(v, start=0):
    v = v if isinstance(v, (list, tuple)) else list(v)
    return added(v, start) if not isinstance(start, (int, np.generic, np.ndarray)) or not _KINDS.isdisjoint(map(type, v)) else _sum(v, start)


def _numbers(n):
    """n complex numbers of all sizes, the same on every system (the steps of the generator SplitMix64)"""
    k = np.arange(1, 4 * n + 1, dtype=np.uint64) * np.uint64(0x9E3779B97F4A7C15)
    k = (k ^ (k >> np.uint64(30))) * np.uint64(0xBF58476D1CE4E5B9)
    k = ((k ^ (k >> np.uint64(27))) * np.uint64(0x94D049BB133111EB)).reshape(4, n)
    f = (k[:2] >> np.uint64(11)).astype(float) / 2.0 ** 53 * 2 - 1
    f = np.ldexp(f, ((k[2:] >> np.uint64(58)).astype(int) % 25) - 12)
    return f[0] + 1j * f[1]


def differs():
    """the names of the functions that answer otherwise here"""
    z, o = _numbers(4000), []
    if any(_abs(complex(v)) != w for v, w in zip(z, length(z.real, z.imag))):
        o.append('abs')
    if (_sqrt(z) != root(z)).any():
        o.append('numpy.sqrt')
    if any(_csqrt(complex(v)) != _new_csqrt(v) for v in z):
        o.append('cmath.sqrt')
    if sys.version_info < (3, 14):
        o.append('sum')
    return o


REPLACED = differs()
if 'abs' in REPLACED:
    builtins.abs = _new_abs
if 'sum' in REPLACED:
    builtins.sum = _new_sum
if 'numpy.sqrt' in REPLACED:
    np.sqrt = _new_sqrt
if 'cmath.sqrt' in REPLACED:
    cmath.sqrt = _new_csqrt
if os.environ.get('NPY_DISABLE_CPU_FEATURES'):      # numpy asks the C library for the cube root
    from cube_root_glibc import cube_root
    np.cbrt = cube_root

if __name__ == '__main__':
    import hashlib
    h, z = hashlib.sha256(), _numbers(100000)
    h.update(np.array([abs(complex(v)) for v in z]).tobytes())
    h.update(np.sqrt(z).tobytes())
    h.update(np.array([sum([complex(v) for v in z[i:i + 9]]) for i in range(100000)]).tobytes())
    h.update(np.array([cmath.sqrt(complex(v)) for v in z]).tobytes())
    from cube_root_glibc import cube_root
    h.update(cube_root(z.real[:5000]).tobytes())
    print('python', sys.version.split()[0], '| replaced here:', ', '.join(REPLACED) or 'nothing', '| check sum', h.hexdigest())
