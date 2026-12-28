"""All numbers of one small box of a packed cell, out of the box, one zero, two radii and seven scales. Plain Python, no other library: the same digits on every machine.

Over a cell of parameters (x2, x3) every zero of the equations of a central configuration of four bodies is followed by itself.
A small box holds 455 whole numbers, all but the last scaled by 2^80: the box, a polynomial of order 3 for the zero, an approximate
inverse of the derivative that is linear in the box, two radii with seven scales, and the number of the test that Lean uses to
exclude the zero. Lean tests these numbers exactly; how they were found is of no account for the proof. The table keeps of a small
box only the box, the zero at its centre, the radii, the scales and the number of the test. The rest is made here.

The polynomial and the inverse were found in floating point with a numerical library, whose last digits depend on the processor.
series.py writes every step of that library out, in the form for processors with AVX2, which is the one of all boxes of this folder."""
import math
import series

SC = 1 << 80


def f64_to_i80(x):
    if x == 0.0:
        return 0
    m, e = math.frexp(x)
    mi = int(round(m * (1 << 53)))
    sh = e + 27
    if sh >= 0:
        return mi << sh
    return (mi + (1 << (-sh - 1))) >> (-sh)


def leaf(zm, box, rcert, rtube, sc, test):
    """The 455 whole numbers. zm: seven pairs, the zero at the centre; box = (centre and half width in x2, in x3), times 2^80."""
    x2c, hw2, x3c, hw3 = (v / SC for v in box)
    z, Y0, Y1, Y2 = series.series(zm, x2c, hw2, x3c, hw3, False)
    f = list(box)
    for i in range(7):
        for m in range(10):
            f += f64_to_i80(z[i][m][0]), f64_to_i80(z[i][m][1])
        f.append(0)
    for i in range(7):
        for j in range(7):
            for M in (Y0, Y1, Y2):
                f += f64_to_i80(M[i][j][0]), f64_to_i80(M[i][j][1])
    return f + [rcert, rtube] + list(sc) + [test]
