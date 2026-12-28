"""fastfrac.py: a rational number with the behaviour of fractions.Fraction (reduced, exact, same results), written for speed; install() puts it in the place of fractions.Fraction before the other programs are loaded"""
import fractions, importlib.util, math, numbers, sys

_q = importlib.util.find_spec('fractions'); _m = importlib.util.module_from_spec(_q); _q.loader.exec_module(_m)          # a copy of the standard module for the rare operations
_O = _m.Fraction; _gcd = math.gcd; _M = sys.hash_info.modulus; _I = sys.hash_info.inf


def _mk(n, d, _n=object.__new__):
    r = _n(Fraction); r._numerator = n; r._denominator = d; return r


def _back(x): return _mk(x._numerator, x._denominator) if type(x) is _O else tuple(_back(y) for y in x) if type(x) is tuple else x


class Fraction:
    __slots__ = ('_numerator', '_denominator')

    def __new__(cls, n=0, d=None):
        if d is None:
            if type(n) is int: return _mk(n, 1)
            if type(n) is Fraction: return n
            if isinstance(n, float): a, b = n.as_integer_ratio(); return _mk(a, b)
            x = _O(n); return _mk(x._numerator, x._denominator)
        if type(n) is int and type(d) is int:
            if d == 0: raise ZeroDivisionError('Fraction(%s, 0)' % n)
            g = _gcd(n, d)
            if d < 0: g = -g
            return _mk(n // g, d // g)
        x = _O(n if type(n) is not Fraction else _O(n._numerator, n._denominator), d if type(d) is not Fraction else _O(d._numerator, d._denominator)); return _mk(x._numerator, x._denominator)

    @property
    def numerator(a): return a._numerator

    @property
    def denominator(a): return a._denominator

    @classmethod
    def from_float(cls, f): return _mk(f, 1) if isinstance(f, int) else _mk(*f.as_integer_ratio())

    def as_integer_ratio(a): return a._numerator, a._denominator
    def is_integer(a): return a._denominator == 1
    def limit_denominator(a, m=1000000): return _back(_O(a._numerator, a._denominator).limit_denominator(m))
    def __reduce__(a): return Fraction, (a._numerator, a._denominator)
    def __copy__(a): return a
    def __deepcopy__(a, memo): return a
    def __repr__(a): return 'Fraction(%s, %s)' % (a._numerator, a._denominator)
    def __str__(a): return str(a._numerator) if a._denominator == 1 else '%s/%s' % (a._numerator, a._denominator)
    def __format__(a, s): return format(_O(a._numerator, a._denominator), s)

    def __add__(a, b):
        t = type(b); na, da = a._numerator, a._denominator
        if t is Fraction: nb, db = b._numerator, b._denominator
        elif t is int: return _mk(na + b * da, da)
        elif isinstance(b, (float, complex)): return (na / da) + b
        else: return NotImplemented
        if da == db:
            n = na + nb; g = _gcd(n, da); return _mk(n, da) if g == 1 else _mk(n // g, da // g)
        g = _gcd(da, db)
        if g == 1: return _mk(na * db + da * nb, da * db)
        s = da // g; n = na * (db // g) + nb * s; h = _gcd(n, g); return _mk(n, s * db) if h == 1 else _mk(n // h, s * (db // h))

    def __radd__(a, b):
        if type(b) is int: return _mk(a._numerator + b * a._denominator, a._denominator)
        return b + (a._numerator / a._denominator) if isinstance(b, (float, complex)) else NotImplemented

    def __sub__(a, b):
        t = type(b); na, da = a._numerator, a._denominator
        if t is Fraction: nb, db = b._numerator, b._denominator
        elif t is int: return _mk(na - b * da, da)
        elif isinstance(b, (float, complex)): return (na / da) - b
        else: return NotImplemented
        if da == db:
            n = na - nb; g = _gcd(n, da); return _mk(n, da) if g == 1 else _mk(n // g, da // g)
        g = _gcd(da, db)
        if g == 1: return _mk(na * db - da * nb, da * db)
        s = da // g; n = na * (db // g) - nb * s; h = _gcd(n, g); return _mk(n, s * db) if h == 1 else _mk(n // h, s * (db // h))

    def __rsub__(a, b):
        if type(b) is int: return _mk(b * a._denominator - a._numerator, a._denominator)
        return b - (a._numerator / a._denominator) if isinstance(b, (float, complex)) else NotImplemented

    def __mul__(a, b):
        t = type(b); na, da = a._numerator, a._denominator
        if t is Fraction: nb, db = b._numerator, b._denominator
        elif t is int: nb, db = b, 1
        elif isinstance(b, (float, complex)): return (na / da) * b
        else: return NotImplemented
        if db != 1:
            g = _gcd(na, db)
            if g > 1: na //= g; db //= g
        if da != 1:
            g = _gcd(nb, da)
            if g > 1: nb //= g; da //= g
        return _mk(na * nb, da * db)

    def __rmul__(a, b):
        if type(b) is int: return a * b
        return b * (a._numerator / a._denominator) if isinstance(b, (float, complex)) else NotImplemented

    def __truediv__(a, b):
        t = type(b); na, da = a._numerator, a._denominator
        if t is Fraction: nb, db = b._numerator, b._denominator
        elif t is int: nb, db = b, 1
        elif isinstance(b, (float, complex)): return (na / da) / b
        else: return NotImplemented
        if nb == 0: raise ZeroDivisionError('Fraction(%s, 0)' % (na * db))
        g = _gcd(na, nb)
        if g > 1: na //= g; nb //= g
        g = _gcd(db, da)
        if g > 1: da //= g; db //= g
        n, d = na * db, nb * da; return _mk(n, d) if d > 0 else _mk(-n, -d)

    def __rtruediv__(a, b):
        if type(b) is int: return _mk(b, 1) / a
        return b / (a._numerator / a._denominator) if isinstance(b, (float, complex)) else NotImplemented

    def __pow__(a, b):
        if type(b) is int:
            if b >= 0: return _mk(a._numerator ** b, a._denominator ** b)
            if a._numerator > 0: return _mk(a._denominator ** -b, a._numerator ** -b)
            if a._numerator == 0: raise ZeroDivisionError('Fraction(%s, 0)' % a._denominator ** -b)
            return _mk((-a._denominator) ** -b, (-a._numerator) ** -b)
        return _back(_O(a._numerator, a._denominator) ** (_O(b._numerator, b._denominator) if type(b) is Fraction else b))

    def __rpow__(a, b): return _back(b ** _O(a._numerator, a._denominator))
    def __neg__(a): return _mk(-a._numerator, a._denominator)
    def __pos__(a): return a
    def __abs__(a): return a if a._numerator >= 0 else _mk(-a._numerator, a._denominator)
    def __float__(a): return a._numerator / a._denominator
    def __complex__(a): return complex(a._numerator / a._denominator)
    def __int__(a): return a._numerator // a._denominator if a._numerator >= 0 else -(-a._numerator // a._denominator)
    __trunc__ = __int__
    def __floor__(a): return a._numerator // a._denominator
    def __ceil__(a): return -(-a._numerator // a._denominator)
    def __round__(a, k=None): return _back(round(_O(a._numerator, a._denominator), k))
    def __bool__(a): return a._numerator != 0

    def __floordiv__(a, b):
        t = type(b)
        if t is Fraction: return (a._numerator * b._denominator) // (a._denominator * b._numerator)
        if t is int: return a._numerator // (a._denominator * b)
        return _back(_O(a._numerator, a._denominator) // b)

    def __rfloordiv__(a, b): return _back(b // _O(a._numerator, a._denominator))
    def __mod__(a, b): return _back(_O(a._numerator, a._denominator) % (_O(b._numerator, b._denominator) if type(b) is Fraction else b))
    def __rmod__(a, b): return _back(b % _O(a._numerator, a._denominator))
    def __divmod__(a, b): return _back(divmod(_O(a._numerator, a._denominator), _O(b._numerator, b._denominator) if type(b) is Fraction else b))
    def __rdivmod__(a, b): return _back(divmod(b, _O(a._numerator, a._denominator)))
    def __hash__(a): return hash(_O(a._numerator, a._denominator))

    def __eq__(a, b):
        t = type(b)
        if t is Fraction: return a._numerator == b._numerator and a._denominator == b._denominator
        if t is int: return a._numerator == b and a._denominator == 1
        return _O(a._numerator, a._denominator) == b

    def __lt__(a, b):
        t = type(b)
        if t is Fraction: return a._numerator * b._denominator < a._denominator * b._numerator
        if t is int: return a._numerator < a._denominator * b
        return _O(a._numerator, a._denominator) < b

    def __gt__(a, b):
        t = type(b)
        if t is Fraction: return a._numerator * b._denominator > a._denominator * b._numerator
        if t is int: return a._numerator > a._denominator * b
        return _O(a._numerator, a._denominator) > b

    def __le__(a, b):
        t = type(b)
        if t is Fraction: return a._numerator * b._denominator <= a._denominator * b._numerator
        if t is int: return a._numerator <= a._denominator * b
        return _O(a._numerator, a._denominator) <= b

    def __ge__(a, b):
        t = type(b)
        if t is Fraction: return a._numerator * b._denominator >= a._denominator * b._numerator
        if t is int: return a._numerator >= a._denominator * b
        return _O(a._numerator, a._denominator) >= b

    real = property(lambda a: a)
    imag = property(lambda a: 0)
    def conjugate(a): return a


numbers.Rational.register(Fraction)


def install(): fractions.Fraction = Fraction


# ---- rectangles (four fractions: real part from, to, imaginary part from, to)
_lcm = math.lcm


def _red(n, d): g = _gcd(n, d); return _mk(n, d) if g == 1 else _mk(n // g, d // g)


def rectangle_product(old):
    """the product of two rectangles, same four reduced fractions as old(a, b), over one common denominator"""
    def mulB(a, b):
        a0, a1, a2, a3 = a; b0, b1, b2, b3 = b
        try: d0, d1, d2, d3, e0, e1, e2, e3 = a0._denominator, a1._denominator, a2._denominator, a3._denominator, b0._denominator, b1._denominator, b2._denominator, b3._denominator
        except AttributeError: return old(a, b)
        d = _lcm(d0, d1, d2, d3); e = _lcm(e0, e1, e2, e3); a0 = a0._numerator * (d // d0); a1 = a1._numerator * (d // d1); a2 = a2._numerator * (d // d2); a3 = a3._numerator * (d // d3); b0 = b0._numerator * (e // e0); b1 = b1._numerator * (e // e1); b2 = b2._numerator * (e // e2); b3 = b3._numerator * (e // e3); d *= e
        p = (a0 * b0, a0 * b1, a1 * b0, a1 * b1); q = (a2 * b2, a2 * b3, a3 * b2, a3 * b3); s = (a0 * b2, a0 * b3, a1 * b2, a1 * b3); t = (a2 * b0, a2 * b1, a3 * b0, a3 * b1); return _red(min(p) - max(q), d), _red(max(p) - min(q), d), _red(min(s) + min(t), d), _red(max(s) + max(t), d)
    return mulB
