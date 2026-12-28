"""fma_looked_at.py: a b + c with one rounding in plain Python, right on every processor and with every C library.

Python's math.fma (since 3.13) asks the C library.  On a processor without the instruction (before 2013) glibc 2.43 rounds some ties to
the wrong side; glibc 2.41 does not.  So the operation is tried once with four known sums; if one is wrong, or if there is no math.fma,
it is done exactly with fractions: the same digits, five to ten times slower.   use:  from fma_looked_at import fma
"""
try:
    from math import fma
except ImportError:                     # Python before 3.13
    fma = None
# three sums whose exact value lies half way between two doubles, which some C libraries round wrongly on processors without the
# instruction, and one that comes out as 0 when the product is rounded first
CASES = (("-0x1.be6c378p+16", "-0x1.1d278p-33", "0x1.3fb35679e624ap-6", "0x1.3ff17ee555a6ap-6"),
         ("-0x1.0cc93dd8p+17", "-0x1.cba8p-22", "0x1.f599a33bcb293p+6", "0x1.f5d5f6e28984ep+6"),
         ("0x1.b82d878p-32", "-0x1.af478p-12", "0x1.8321102ad6f3p-33", "0x1.82c45e37dbf8p-33"),
         ("0x1.999999999999ap-4", "0x1.4p+3", "-0x1p+0", "0x1p-54"))
CASES = [[float.fromhex(z) for z in t] for t in CASES]
if fma is None or any(fma(a, b, c) != r for a, b, c, r in CASES):        # then exact with fractions, slower
    from fractions import Fraction

    def fma(a, b, c):
        if a == 0 or b == 0:
            return a * b + c
        r = Fraction(a) * Fraction(b) + Fraction(c)
        return r.numerator / r.denominator if r else a * b + c
