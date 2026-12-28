"""length.py: the length of a complex number, with the same last digits on every system.

Python takes it from the C library, and the builds of that library round it differently: glibc built for processors with a fused multiply-add
(x86-64-v3, with which the texts were made) and glibc built for all x86-64 processors disagree in the last digit of one number in ten. The form is
that of C. F. Borges, An Improved Algorithm for hypot(a,b), arXiv:1904.09481 (2019): under the root stands one product and one sum that are rounded
together."""
from math import sqrt
from small_steps import fma


def size(z):
    x, y = float(z.real), float(z.imag)
    x, y = (-x if x < 0 else x), (-y if y < 0 else y)
    if x < y:
        x, y = y, x
    if y <= x * 2. ** -54:                                       # also y = 0
        r = x + y
    elif y + y >= x:
        d = x - y
        r = sqrt(fma(y + y, x, d * d))
    else:
        r = sqrt(fma(x, x, y * y))
    return type(z.real)(r)
