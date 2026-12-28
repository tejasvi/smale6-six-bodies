"""exact.py: complex numbers held as whole numbers with SH binary places, for the exact solution of the equations and for the constants a / b in them"""
SH = 260; ONE = 1 << SH


def whole(x):
    n, d = float(x).as_integer_ratio(); return (n << SH) // d


class Q:
    """r + i j, r and i whole numbers at 2^-SH"""
    __slots__ = ('r', 'i')
    def __init__(s, r, i): s.r = r; s.i = i
    def __add__(s, o):
        if type(o) is Q: return Q(s.r + o.r, s.i + o.i)
        if type(o) is int: return Q(s.r + (o << SH), s.i)
        return Q(s.r + whole(o.real), s.i + whole(o.imag))
    __radd__ = __add__
    def __neg__(s): return Q(-s.r, -s.i)
    def __sub__(s, o): return s + (-o)
    def __rsub__(s, o): return (-s) + o
    def __mul__(s, o):
        if type(o) is Q: return Q((s.r * o.r - s.i * o.i) >> SH, (s.r * o.i + s.i * o.r) >> SH)
        if type(o) is int: return Q(s.r * o, s.i * o)
        a, b = whole(o.real), whole(o.imag); return Q((s.r * a - s.i * b) >> SH, (s.r * b + s.i * a) >> SH)
    __rmul__ = __mul__
    def __pow__(s, n):
        r = None
        while n:
            if n & 1: r = s if r is None else r * s
            n >>= 1
            if n: s = s * s
        return r


def R(a, b): return Q((a << SH) // b, 0)
def double(z): return complex(z.r / ONE, z.i / ONE) if type(z) is Q else complex(z)          # whole numbers divided: the nearest double
