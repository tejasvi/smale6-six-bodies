"""Fr: the rational numbers of the standard library (fractions.Fraction) with shorter ways for the operations that are used millions of times.
Same numbers, always in lowest terms; for every other kind of operand the functions of Fraction are used."""
from fractions import Fraction
from math import gcd


class Fr(Fraction):
    __slots__ = ()

    def __new__(cls, a=0, b=None):
        if b is None and type(a) is Fr: return a
        if b is None and type(a) is int: return made(a, 1)
        r = Fraction(a, b); return made(r._numerator, r._denominator)

    def __add__(a, b):
        if type(b) is Fr: return plus(a._numerator, a._denominator, b._numerator, b._denominator)
        if type(b) is int: return made(a._numerator + b * a._denominator, a._denominator)
        return Fraction.__add__(a, b)

    def __radd__(a, b): return made(a._numerator + b * a._denominator, a._denominator) if type(b) is int else Fraction.__radd__(a, b)

    def __sub__(a, b):
        if type(b) is Fr: return plus(a._numerator, a._denominator, -b._numerator, b._denominator)
        if type(b) is int: return made(a._numerator - b * a._denominator, a._denominator)
        return Fraction.__sub__(a, b)

    def __rsub__(a, b): return made(b * a._denominator - a._numerator, a._denominator) if type(b) is int else Fraction.__rsub__(a, b)

    def __mul__(a, b):
        if type(b) is Fr: return times(a._numerator, a._denominator, b._numerator, b._denominator)
        if type(b) is int: return times(a._numerator, a._denominator, b, 1)
        return Fraction.__mul__(a, b)

    def __rmul__(a, b): return times(a._numerator, a._denominator, b, 1) if type(b) is int else Fraction.__rmul__(a, b)

    def __truediv__(a, b):
        t = type(b); n, d = (b._numerator, b._denominator) if t is Fr else (b, 1) if t is int else (0, 1)
        if n > 0: return times(a._numerator, a._denominator, d, n)
        if n < 0: return times(a._numerator, a._denominator, -d, -n)
        return Fraction.__truediv__(a, b)

    def __rtruediv__(a, b):
        n = a._numerator
        if type(b) is not int or n == 0: return Fraction.__rtruediv__(a, b)
        return times(b, 1, a._denominator, n) if n > 0 else times(b, 1, -a._denominator, -n)

    def __pow__(a, b, m=None):
        if type(b) is int and m is None and b >= 0: return made(a._numerator ** b, a._denominator ** b)
        if type(b) is int and m is None and a._numerator > 0: return made(a._denominator ** -b, a._numerator ** -b)
        return Fraction.__pow__(a, b)

    def __neg__(a): return made(-a._numerator, a._denominator)
    def __abs__(a): return made(abs(a._numerator), a._denominator)
    def __float__(a): return a._numerator / a._denominator

    def __lt__(a, b): return a._numerator * b._denominator < a._denominator * b._numerator if type(b) is Fr else a._numerator < a._denominator * b if type(b) is int else Fraction.__lt__(a, b)
    def __gt__(a, b): return a._numerator * b._denominator > a._denominator * b._numerator if type(b) is Fr else a._numerator > a._denominator * b if type(b) is int else Fraction.__gt__(a, b)
    def __le__(a, b): return a._numerator * b._denominator <= a._denominator * b._numerator if type(b) is Fr else a._numerator <= a._denominator * b if type(b) is int else Fraction.__le__(a, b)
    def __ge__(a, b): return a._numerator * b._denominator >= a._denominator * b._numerator if type(b) is Fr else a._numerator >= a._denominator * b if type(b) is int else Fraction.__ge__(a, b)
    def __eq__(a, b): return a._numerator == b._numerator and a._denominator == b._denominator if type(b) is Fr else Fraction.__eq__(a, b)
    __hash__ = Fraction.__hash__


def made(n, d):
    r = object.__new__(Fr); r._numerator = n; r._denominator = d; return r


def times(a, b, c, d):
    """a/b * c/d"""
    g = gcd(a, d)
    if g > 1: a //= g; d //= g
    g = gcd(c, b)
    if g > 1: c //= g; b //= g
    return made(a * c, b * d)


def plus(a, b, c, d):
    """a/b + c/d"""
    if b == d: n = a + c; g = gcd(n, b); return made(n, b) if g == 1 else made(n // g, b // g)
    g = gcd(b, d)
    if g == 1: return made(a * d + b * c, b * d)
    s = b // g; n = a * (d // g) + c * s; h = gcd(n, g); return made(n, s * d) if h == 1 else made(n // h, s * (d // h))
