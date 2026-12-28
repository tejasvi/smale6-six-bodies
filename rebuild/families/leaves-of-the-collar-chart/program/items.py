"""items.py: the two long items of a leaf in the Lean text, the integer P<i> and the list QL<i>, out of the numbers of the table.

The numbers of a leaf in the table are whole numbers:
    0 to 5     the box: centre and half widths of the three parameters, times 2^80
    6 to 23    the solution at the centre of the box, 9 real and 9 imaginary parts, times 2^200 (numbers of double precision: nothing is lost)
    24 to 41   the 18 radii, times 2^80
    42 to 59   the 18 numbers ell<i>, times 2^80
    60         1: the digits are those of a processor with AVX-512, 0: with AVX2 alone (leaf.c gives both on every processor)
    61 ..      corrections, two numbers each: the place of a computed number and what has to be added to it
P<i> holds 762 numbers, each times 2^80, plus 2^127, in 128 binary digits: box, centre, radii, first change of the solution over the
box, inverse of the derivative, its change, ell<i>. The changes and the inverse are computed by leaf.c, all other numbers are taken
from the table. QL<i> holds the second change as nine polynomials, computed by leaf.c too."""
import ctypes
import math
import sys

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

HALF = 1 << 127
UNIT = 2.0 ** 80
PAIRS = ((0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2))
SHORT, LONG = 61, 762


class Engine:
    def __init__(self, library):
        self.call = ctypes.CDLL(library).leaf
        self.out = (ctypes.c_double * 810)()

    def computed(self, given):
        """-> the 810 computed numbers (first change 54, inverse 162, its change 486, second change 108), or None when Newton's method runs away"""
        box, centre = given[:6], [math.ldexp(x, -200) for x in given[6:24]]
        if self.call(given[60], (ctypes.c_double * 6)(*[x / UNIT for x in box]), (ctypes.c_double * 18)(*centre), self.out):
            return None
        return [round(x * UNIT) for x in self.out]

    def numbers(self, given):
        """-> the 762 numbers of P and the text of the list"""
        w = self.computed(given)
        for k in range(SHORT, len(given), 2):
            w[given[k]] += given[k + 1]
        return given[:6] + [round(math.ldexp(x, -200) * UNIT) for x in given[6:24]] + given[24:42] + w[:702] + given[42:60], polynomials(given[:6], w[702:])


def integer_of(numbers):
    """762 numbers -> P"""
    return int.from_bytes(b"".join([(x + HALF).to_bytes(16, "little") for x in numbers]), "little")


def numbers_of(integer):
    """P -> 762 numbers"""
    b = integer.to_bytes(16 * LONG, "little")
    return [int.from_bytes(b[i:i + 16], "little") - HALF for i in range(0, 16 * LONG, 16)]


def polynomials(box, w):
    """the nine polynomials, the sums of w_ab (p_a - centre_a) (p_b - centre_b), as Lean terms; a pair with w_ab = 0 is left out"""
    out = []
    for j in range(9):
        r = None
        for m, (a, b) in enumerate(PAIRS):
            x, y = w[12 * j + 2 * m], w[12 * j + 2 * m + 1]
            if x or y:
                t = "(.mul (.cst (%d) (%d)) (.mul (.sub (.var %d) (.cst (%d) (0))) (.sub (.var %d) (.cst (%d) (0)))))" % (x, y, a, box[a], b, box[b])
                r = "(.add %s %s)" % (r, t) if r else t
        out.append(r or "(.cst (0) (0))")
    return ", ".join(out)
