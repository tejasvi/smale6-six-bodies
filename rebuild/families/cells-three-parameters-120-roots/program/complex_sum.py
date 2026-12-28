# The sum with a running correction is the method of A. Neumaier (1974) in the order of steps of the function sum() of CPython:
# Copyright (c) 2001-2025 Python Software Foundation, PSF-2.0; the licence text stands in THIRD_PARTY of this release.
"""complex_sum.py: csum(v) = what sum(v) gives since Python 3.14, under every version of Python.

Since 3.14 sum() adds Python's own complex numbers with a running correction (one for the real, one for the imaginary part); before, it added
them one by one, and the last digits are others.  Numbers of another type, such as numpy's complex128, are added one by one in every version,
and so they are here: which of the two happens is decided by the type of the running sum, as in sum() itself.  For lists that begin with a
complex number, as in the programs of this folder (a real number at the beginning would be another case)."""


def csum(v):
    it, r = iter(v), 0
    for z in it:
        r = r + z
        if type(r) is complex:
            break
    else:
        return r
    s, e = [r.real, r.imag], [0.0, 0.0]
    for z in it:
        if type(z) is complex:
            w = (z.real, z.imag)
        elif isinstance(z, (int, float)):
            w = (float(z),)
        else:
            r = complex(s[0] + e[0] if e[0] else s[0], s[1] + e[1] if e[1] else s[1]) + z
            for z in it:
                r = r + z
            return r
        for i, x in enumerate(w):
            t = s[i] + x
            e[i] += (s[i] - t) + x if abs(s[i]) >= abs(x) else (x - t) + s[i]
            s[i] = t
    return complex(s[0] + e[0] if e[0] else s[0], s[1] + e[1] if e[1] else s[1])
