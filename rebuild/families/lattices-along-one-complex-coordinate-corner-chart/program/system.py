"""system.py: the six equations in chart 39, as polynomials with whole coefficients in eight variables x[0] .. x[7].

The chart has two parameters s and t, m2 = s^8 t^18 and m3 = s^12 t^33, and six coordinates y0 .. y5.  Here y5 = x[7] is the parameter e of the lattice, x[0] .. x[4] are
y0 .. y4, and one of s and t is an unknown:

    39    x[5] = t,  x[6] = s, the range of s in place of that of m2
    40    x[5] = s,  x[6] = t, the range of t in place of that of m2"""


class Poly(dict):
    """exponents (eight numbers) -> coefficient"""
    def __add__(a, b):
        c = Poly(a)
        for k, v in poly(b).items():
            c[k] = c.get(k, 0) + v
        return Poly({k: v for k, v in c.items() if v})

    def __neg__(a):
        return Poly({k: -v for k, v in a.items()})

    def __sub__(a, b):
        return a + -poly(b)

    def __rsub__(a, b):
        return poly(b) - a

    def __mul__(a, b):
        c = {}
        for k, v in a.items():
            for m, w in poly(b).items():
                e = tuple(x + y for x, y in zip(k, m))
                c[e] = c.get(e, 0) + v * w
        return Poly({k: v for k, v in c.items() if v})

    def __pow__(a, n):
        return a if n == 1 else a * a ** (n - 1)

    __radd__, __rmul__ = __add__, __mul__


def poly(x):
    return x if isinstance(x, Poly) else Poly({(0,) * 8: x} if x else {})


def variable(i):
    return Poly({tuple(int(i == j) for j in range(8)): 1})


def equations(chart):
    """the six equations, each a sorted list of (exponents, coefficient)"""
    x = [variable(i) for i in range(8)]
    y0, y1, y2, y3, y4 = x[:5]
    y5 = x[7]
    t, s = x[5:7] if chart == 39 else x[6:4:-1]
    F = [-s ** 36 * t ** 90 * y0 ** 2 * y2 ** 2 * y5 ** 2 - s ** 32 * t ** 75 * y0 ** 2 * y2 ** 2 * y5 ** 2
         + s ** 20 * t ** 49 * y0 ** 2 * y1 ** 2 * y2 ** 2 - 2 * s ** 18 * t ** 45 * y0 ** 2 * y2 * y5 ** 2
         - s ** 18 * t ** 45 * y1 ** 2 * y2 ** 2 * y5 ** 2 - s ** 14 * t ** 30 * y0 ** 2 * y2 * y5 ** 2
         - s ** 14 * t ** 30 * y1 ** 2 * y2 ** 2 * y5 ** 2 + s ** 2 * t ** 4 * y0 ** 2 * y1 ** 2 * y2 - y0 ** 2 * y5 ** 2
         - y1 ** 2 * y2 * y5 ** 2,
         -s ** 36 * t ** 90 * y0 ** 2 * y2 ** 2 * y3 ** 2 - s ** 26 * t ** 63 * y0 ** 2 * y2 * y3 ** 2 - s ** 24 * t ** 63 * y2 * y3 ** 2
         - 2 * s ** 18 * t ** 45 * y0 ** 2 * y2 * y3 ** 2 + s ** 18 * t ** 45 * y0 ** 2 * y2 - s ** 14 * t ** 36 * y3 ** 2
         - s ** 8 * t ** 18 * y0 ** 2 * y3 ** 2 - s ** 6 * t ** 18 * y3 ** 2 - y0 ** 2 * y3 ** 2 + y0 ** 2,
         s ** 12 * t ** 30 * y2 * y4 ** 2 - s ** 6 * t ** 18 * y4 ** 2 - s ** 6 * t ** 12 * y1 ** 2 * y2 ** 2 * y4 ** 2
         + y1 ** 2 * y2 * y4 ** 2 - y1 ** 2 * y2,
         -s ** 21 * t ** 45 * y0 ** 3 * y2 - s ** 3 * y0 ** 3 + y1 ** 3 * y2 + 1,
         -s ** 27 * t ** 63 * y0 ** 3 * y2 ** 2 * y4 ** 3 + s ** 21 * t ** 51 * y0 ** 3 * y2 * y4 ** 3
         + s ** 18 * t ** 45 * y1 ** 3 * y2 ** 2 * y3 ** 3 - s ** 18 * t ** 45 * y2 * y5 ** 3 - s ** 14 * t ** 30 * y2 * y5 ** 3
         - s ** 9 * t ** 18 * y0 ** 3 * y2 * y4 ** 3 + s ** 8 * t ** 18 * y1 ** 3 * y2 * y3 ** 3 + s ** 3 * t ** 6 * y0 ** 3 * y4 ** 3
         + y1 ** 3 * y2 * y3 ** 3 - y5 ** 3,
         -s ** 48 * t ** 117 * y0 ** 2 * y1 ** 2 * y2 ** 4 * y3 ** 3 - s ** 36 * t ** 96 * y0 ** 2 * y2 ** 2 * y4 ** 3
         + s ** 36 * t ** 90 * y0 ** 2 * y1 ** 2 * y2 ** 4 * y4 ** 3 + s ** 36 * t ** 90 * y0 ** 2 * y2 ** 2 * y5 ** 3
         - 2 * s ** 30 * t ** 72 * y0 ** 2 * y1 ** 2 * y2 ** 3 * y3 ** 3 + s ** 26 * t ** 63 * y1 ** 2 * y2 ** 2 * y3 ** 3
         - 2 * s ** 18 * t ** 51 * y0 ** 2 * y2 * y4 ** 3 + 2 * s ** 18 * t ** 45 * y0 ** 2 * y1 ** 2 * y2 ** 3 * y4 ** 3
         + 2 * s ** 18 * t ** 45 * y0 ** 2 * y2 * y5 ** 3 - s ** 14 * t ** 30 * y1 ** 2 * y2 ** 2 * y5 ** 3
         - s ** 12 * t ** 27 * y0 ** 2 * y1 ** 2 * y2 ** 2 * y3 ** 3 - t ** 6 * y0 ** 2 * y4 ** 3 + y0 ** 2 * y1 ** 2 * y2 ** 2 * y4 ** 3
         + y0 ** 2 * y5 ** 3]
    return [sorted(f.items()) for f in F]


def derivative(j, P):
    """the derivative of a list of (exponents, coefficient) by x[j], in the same order"""
    return [(k[:j] + (k[j] - 1,) + k[j + 1:], c * k[j]) for k, c in P if k[j]]
