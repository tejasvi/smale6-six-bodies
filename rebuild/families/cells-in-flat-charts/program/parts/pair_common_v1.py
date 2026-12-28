# two-part numbers e + h o with h^2 = D, by overloading; only used at import / trace time
class P2:
    __slots__ = ('e', 'o', 'D')

    def __init__(s, e, o, D):
        s.e, s.o, s.D = e, o, D

    def __add__(s, t):
        if not isinstance(t, P2):
            return P2(s.e + t, s.o, s.D)
        return P2(s.e + t.e, t.o if s.o is None else s.o if t.o is None else s.o + t.o, s.D)
    __radd__ = __add__

    def __mul__(s, t):
        if not isinstance(t, P2):
            return P2(s.e * t, None if s.o is None else s.o * t, s.D)
        e = s.e * t.e
        if s.o is not None and t.o is not None:
            e = e + s.D * (s.o * t.o)
        o = None
        if t.o is not None:
            o = s.e * t.o
        if s.o is not None:
            o = s.o * t.e if o is None else o + s.o * t.e
        return P2(e, o, s.D)
    __rmul__ = __mul__

    def __neg__(s):
        return P2(-1.0 * s.e, None if s.o is None else -1.0 * s.o, s.D)

    def __sub__(s, t):
        return s + (-1.0 * t)

    def __rsub__(s, t):
        return (-1.0 * s) + t
