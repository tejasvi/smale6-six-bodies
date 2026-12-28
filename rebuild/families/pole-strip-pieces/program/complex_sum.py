"""csum(v) = what sum(v) gives since Python 3.14, under every version of Python 3: numbers of Python's own complex type are added with one running correction for the real and one for the imaginary part (Neumaier's method, 1974). The steps are those of sum() of CPython 3.14 (Python/bltinmodule.c, Copyright (c) 2001 Python Software Foundation; All Rights Reserved; SPDX-License-Identifier: PSF-2.0, its text: LICENSE_PSF-2.0.txt beside this file), written anew in Python."""
def csum(v):
    it, r = (iter(v), 0)
    for z in it:
        r = r + z
        if type(r) is not int:
            break
    else:
        return r
    if type(r) is float:
        s, e = (r, 0.0)
        for z in it:
            if type(z) is float or isinstance(z, int):
                x = float(z)
                t = s + x
                e += s - t + x if abs(s) >= abs(x) else x - t + s
                s = t
            else:
                r = (s + e if e and e - e == 0 else s) + z
                break
        else:
            return s + e if e and e - e == 0 else s
    if type(r) is complex:
        s, e = ([r.real, r.imag], [0.0, 0.0])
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
                e[i] += s[i] - t + x if abs(s[i]) >= abs(x) else x - t + s[i]
                s[i] = t
        else:
            return end()
    for z in it:
        r = r + z
    return r
