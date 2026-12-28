"""fused.py: fma(a, b, c) = a b + c with one rounding."""
try:
    from math import fma
except ImportError:                     # Python before 3.13
    fma = None
# Python asks the C library for this step, and on processors without the instruction (before 2013) some versions of it round a few sums
# to the wrong side. So it is tried once with four known sums a, b, c, a b + c; if one comes out wrong, exact fractions take its place.
KNOWN = [[float.fromhex(x) for x in line.split()] for line in (
    "-1.be6c378p+16 -1.1d278p-33 1.3fb35679e624ap-6 1.3ff17ee555a6ap-6", "-1.0cc93dd8p+17 -1.cba8p-22 1.f599a33bcb293p+6 1.f5d5f6e28984ep+6",
    "1.b82d878p-32 -1.af478p-12 1.8321102ad6f3p-33 1.82c45e37dbf8p-33", "1.999999999999ap-4 1.4p+3 -1p+0 1p-54")]
if fma is None or any(fma(a, b, c) != r for a, b, c, r in KNOWN):
    from fractions import Fraction

    def fma(a, b, c):
        if a == 0 or b == 0:
            return a * b + c
        r = Fraction(a) * Fraction(b) + Fraction(c)
        return r.numerator / r.denominator if r else a * b + c
