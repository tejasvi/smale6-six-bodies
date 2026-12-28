"""system.py: the six equations in the three charts, as polynomials with whole coefficients in eight variables x[0] .. x[7]:
x[0] .. x[4] the five coordinates that are not the parameter, x[5] = m3, x[6] = m2, x[7] = e, the parameter.

    chart 3    e = P2,   x = (rho, w2, q12, q13, Q23)
    chart 31   e = rho,  x = (P2, w2, q12, q13, Q23)      the same equations with another parameter
    chart 2    e = p2,   x = (p3, w2, Q12, q13, Q23)

With the unknowns p2, p3, w2, q12, q13, q23 of the system in its first form: P2 = 1 / p2, rho = p2 / p3, Q23 = q23 / p2 in charts 3 and 31, Q12 = q12 / p2 in chart 2.
Where P2, rho or p2 is zero the first form has a solution at infinity or at zero; in the chart nothing happens there."""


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
    m3, m2, e = x[5], x[6], x[7]
    if chart in (3, 31):
        (P2, rho), (w2, q12, q13, Q23) = (e, x[0]) if chart == 3 else (x[0], e), x[1:5]
        W3 = -(1 + m2 * w2)
        F = [Q23 ** 2 * (W3 - m3 * rho ** 2 * w2) * (m3 * w2 - W3) - m3 * w2 * W3,
             q12 ** 2 * (w2 - P2 ** 2) * (1 - w2) - w2,
             q13 ** 2 * (W3 - m3 * P2 ** 2 * rho ** 2) * (m3 - W3) - m3 * W3,
             P2 ** 3 * rho ** 3 + m2 * rho ** 3 * w2 + W3,
             (m3 * w2 - W3) * rho ** 3 * Q23 ** 3 + W3 * (1 - w2) * q12 ** 3 - w2 * (m3 - W3) * rho ** 3 * q13 ** 3,
             (m3 ** 2 * w2 ** 2 * rho ** 2 - W3 ** 2) * Q23 ** 3 + P2 * W3 ** 2 * (P2 ** 2 - w2 ** 2) * q12 ** 3
             - P2 * w2 ** 2 * (m3 ** 2 * P2 ** 2 * rho ** 2 - W3 ** 2) * q13 ** 3]
    else:
        p2, (p3, w2, Q12, q13, Q23) = e, x[:5]
        W3 = -(1 + m2 * w2)
        U2, U3 = p2 ** 2 * w2, p3 ** 2 * W3
        F = [Q23 ** 2 * (U3 - m3 * U2) * (m3 * w2 - W3) - m3 * w2 * U3,
             Q12 ** 2 * (U2 - 1) * (1 - w2) - w2,
             q13 ** 2 * (U3 - m3) * (m3 - W3) - m3 * U3,
             1 + m2 * p2 ** 3 * w2 + p3 ** 3 * W3,
             (m3 * w2 - W3) * Q23 ** 3 + W3 * (1 - w2) * p3 ** 3 * Q12 ** 3 - w2 * (m3 - W3) * q13 ** 3,
             (m3 ** 2 * U2 * w2 - U3 * W3) * p2 * Q23 ** 3 + U3 * W3 * (1 - U2 * w2) * p2 * Q12 ** 3 - w2 ** 2 * (m3 ** 2 - U3 * W3) * q13 ** 3]
    return [sorted(f.items()) for f in F]


def derivative(j, P):
    """the derivative of a list of (exponents, coefficient) by x[j], in the same order"""
    return [(k[:j] + (k[j] - 1,) + k[j + 1:], c * k[j]) for k, c in P if k[j]]
