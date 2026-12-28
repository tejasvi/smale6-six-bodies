"""doubles.py: complex numbers as pairs of doubles, every operation written out. A compiler that joins a product and a sum into one step
would change last digits; here nothing is joined, so the digits are the same on every machine."""
from math import copysign, sqrt
try:
    from math import fma                # a b + c with one rounding
except ImportError:                     # Python before 3.13
    fma = None
# some C libraries round a few ties wrongly on processors without the instruction (before 2013), so four known sums are tried first
CASES = (('-0x1.be6c378p+16', '-0x1.1d278p-33', '0x1.3fb35679e624ap-6', '0x1.3ff17ee555a6ap-6'),
         ('-0x1.0cc93dd8p+17', '-0x1.cba8p-22', '0x1.f599a33bcb293p+6', '0x1.f5d5f6e28984ep+6'),
         ('0x1.b82d878p-32', '-0x1.af478p-12', '0x1.8321102ad6f3p-33', '0x1.82c45e37dbf8p-33'),
         ('0x1.999999999999ap-4', '0x1.4p+3', '-0x1p+0', '0x1p-54'))
if fma is None or any(fma(*(float.fromhex(z) for z in t[:3])) != float.fromhex(t[3]) for t in CASES):
    from fractions import Fraction

    def fma(a, b, c):
        """the same digits by exact fractions, slower"""
        if a == 0 or b == 0:
            return a * b + c
        r = Fraction(a) * Fraction(b) + Fraction(c)
        return r.numerator / r.denominator if r else a * b + c


def mul(a, b):
    return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def sub(a, b):
    return a[0] - b[0], a[1] - b[1]


def quot(a, b):
    if abs(b[0]) >= abs(b[1]):
        q = b[1] / b[0]
        d = b[0] + b[1] * q
        return (a[0] + a[1] * q) / d, (a[1] - a[0] * q) / d
    q = b[0] / b[1]
    d = b[0] * q + b[1]
    return (a[0] * q + a[1]) / d, (a[1] * q - a[0]) / d


def cube(a):
    return mul(a, mul(a, a))


def length(x, y):
    """the root of x x + y y for x, y >= 0, after C. F. Borges, An Improved Algorithm for hypot(a,b), arXiv:1904.09481 (2019), with fused steps:
    where the shorter side is more than half of the longer one, a a + b b = 2 a b + (a - b)^2. Python's abs of a complex number took the same
    steps when the files were made"""
    a, b = (x, y) if x >= y else (y, x)
    if b * 2.0 ** 54 <= a:
        return a + b
    t = a - b
    return sqrt(fma(2.0 * b, a, t * t)) if 2.0 * b >= a else sqrt(fma(a, a, b * b))


def root(z):
    """the square root with real part >= 0: t = sqrt((|z| + |x|) / 2) and |y| / (2 t), the larger one on the side of the sign of x"""
    x, y = abs(z[0]), abs(z[1])
    t = sqrt((length(x, y) + x) / 2.0)
    d = y / (2.0 * t)
    return (t, copysign(d, z[1])) if z[0] >= 0.0 else (d, copysign(t, z[1]))


def neg(a):
    return -a[0], -a[1]


def scale(a, s):
    return s * a[0], s * a[1]


def whole(z, unit):
    """the nearest whole numbers of units (unit = a power of two)"""
    return round(z[0] * unit), round(z[1] * unit)
