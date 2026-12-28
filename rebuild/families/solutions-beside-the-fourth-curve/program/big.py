"""big.py: real and complex numbers with 60 digits out of Python's own module decimal"""
from decimal import Decimal as D, getcontext, ROUND_HALF_EVEN, ROUND_CEILING, ROUND_FLOOR
getcontext().prec = 64; getcontext().Emax = 10 ** 6; getcontext().Emin = -10 ** 6


class Z:
    """a complex number; the other operand of + - * / may be a whole number or a D"""
    __slots__ = ('re', 'im'); exact = True
    def __init__(s, re, im=0): s.re = re if isinstance(re, D) else D(re); s.im = im if isinstance(im, D) else D(im)
    def __add__(a, b): return Z(a.re + b.re, a.im + b.im) if isinstance(b, Z) else Z(a.re + b, a.im)
    __radd__ = __add__
    def __neg__(a): return Z(-a.re, -a.im)
    def __sub__(a, b): return Z(a.re - b.re, a.im - b.im) if isinstance(b, Z) else Z(a.re - b, a.im)
    def __rsub__(a, b): return Z(b - a.re, -a.im)
    def __mul__(a, b): return Z(a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re) if isinstance(b, Z) else Z(a.re * b, a.im * b)
    __rmul__ = __mul__
    def __truediv__(a, b):
        if not isinstance(b, Z): return Z(a.re / b, a.im / b)
        n = b.re * b.re + b.im * b.im; return Z((a.re * b.re + a.im * b.im) / n, (a.im * b.re - a.re * b.im) / n)
    def __rtruediv__(a, b): return Z(b) / a
    def __pow__(a, n):
        r = a
        for _ in range(n - 1): r = r * a
        return r
    def __abs__(a): return (a.re * a.re + a.im * a.im).sqrt()
    def __bool__(a): return bool(a.re or a.im)
    def __complex__(a): return complex(float(a.re), float(a.im))
def big(x): return x if isinstance(x, Z) else Z(D(x.real), D(x.imag)) if isinstance(x, complex) else Z(x)
def nearest(x): return int(x.to_integral_value(ROUND_HALF_EVEN))
def ceiling(x): return int(x.to_integral_value(ROUND_CEILING))
def floor(x): return int(x.to_integral_value(ROUND_FLOOR))
