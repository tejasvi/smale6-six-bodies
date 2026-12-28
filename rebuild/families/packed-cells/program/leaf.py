"""All numbers of one small box of a packed cell, out of the box, one zero, two radii and seven scales.

Over a cell of parameters (x2, x3) every zero of the equations of a central configuration of four bodies is followed by itself.
A small box holds 455 whole numbers, all but the last scaled by 2^80: the box, a polynomial of order 3 for the zero, an approximate
inverse of the derivative that is linear in the box, two radii with seven scales, and the number of the test that Lean uses to
exclude the zero. Lean tests these numbers exactly; how they were found is of no account for the proof. The table keeps of a small
box only the box, the zero at its centre, the radii, the scales and the number of the test. The rest is made here.

The polynomial and the inverse were found in double precision with a library whose last digits depend on the processor. series.py and
small_inverse.py write every step of it out, so the same digits come on every machine: sky = True as on a processor with AVX-512."""
import math
from series import series

SC = 1 << 80


def scaled(x):
    """the double x as a whole number of steps 2^-80, rounded"""
    if x == 0.0:
        return 0
    m, e = math.frexp(x)
    k, sh = int(m * 9007199254740992.0), e + 27
    return k << sh if sh >= 0 else (k + (1 << (-sh - 1))) >> (-sh)


def leaf(zm, box, rcert, rtube, sc, test, sky):
    """The 455 whole numbers. zm: the seven complex numbers of the zero at the centre, as pairs; box = (centre and half width in x2, in x3), times 2^80."""
    z, Y0, Y1, Y2 = series(zm, *(v / SC for v in box), sky)
    f = list(box)
    for row in z:
        for c in row:
            f += (scaled(c[0]), scaled(c[1]))
        f.append(0)
    for i in range(7):
        for j in range(7):
            for M in (Y0, Y1, Y2):
                c = M[i][j]
                f += (scaled(c[0]), scaled(c[1]))
    return f + [rcert, rtube] + list(sc) + [test]
