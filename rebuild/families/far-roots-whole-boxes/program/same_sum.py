# The sum with a running correction is the method of A. Neumaier (1974) in the order of steps of the function sum() of CPython:
# Copyright (c) 2001-2025 Python Software Foundation, PSF-2.0; the licence text stands in THIRD_PARTY of this release.
"""csum(v) gives what sum(v) gives in Python 3.14, under every version of Python 3.

Since 3.12 sum() adds Python's own real numbers with a running correction, since 3.14 its own complex numbers too, one
correction for the real and one for the imaginary part. Older versions add one by one, and the last digits are others.
Numbers of another type (numpy) are added one by one in every version, and so they are here."""


def csum(v):
    it, r = iter(v), 0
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
                e += (s - t) + x if abs(s) >= abs(x) else (x - t) + s
                s = t
            else:
                r = (s + e if e and e - e == 0 else s) + z
                break
        else:
            return s + e if e and e - e == 0 else s
    if type(r) is complex:
        s, e = [r.real, r.imag], [0.0, 0.0]
        end = lambda: complex(*(p + q if q and q - q == 0 else p for p, q in zip(s, e)))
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
                e[i] += (s[i] - t) + x if abs(s[i]) >= abs(x) else (x - t) + s[i]
                s[i] = t
        else:
            return end()
    for z in it:
        r = r + z
    return r
