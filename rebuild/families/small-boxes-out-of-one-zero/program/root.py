"""root.py: the zero at the centre of a box, found again from a zero of a neighbouring box.

First Newton steps in floating point, then a few with the values of the equations computed in whole numbers (scaled by 2^192); the zero is
then right far beyond the last place of a double, to which its fourteen real parts are rounded. The table keeps the difference to the zero
of the text, which is a few units of the last place."""
import leaf_cell
import leaf_chart
import leaf_kite
import leaf_pair

S = 192
ONE = 1 << S


class Q:
    """a complex number with fixed point: (r + i sqrt(-1)) / 2^192"""
    __slots__ = ("r", "i")

    def __init__(self, r, i=0):
        self.r, self.i = r, i

    def __add__(self, o):
        if o.__class__ is not Q: o = exact(o)
        return Q(self.r + o.r, self.i + o.i)
    __radd__ = __add__

    def __sub__(self, o):
        if o.__class__ is not Q: o = exact(o)
        return Q(self.r - o.r, self.i - o.i)

    def __rsub__(self, o):
        o = exact(o)
        return Q(o.r - self.r, o.i - self.i)

    def __mul__(self, o):
        if o.__class__ is int: return Q(self.r * o, self.i * o)
        if o.__class__ is not Q: o = exact(o)
        return Q((self.r * o.r - self.i * o.i) >> S, (self.r * o.i + self.i * o.r) >> S)

    __rmul__ = __mul__

    def __neg__(self):
        return Q(-self.r, -self.i)

    def times_i(self):
        return Q(-self.i, self.r)

    def half(self):
        return Q(self.r >> 1, self.i >> 1)


def exact(v):
    """a double (real or complex) without rounding, as far as 2^-192 reaches"""
    if isinstance(v, int): return Q(v << S)
    if isinstance(v, complex): return Q(exact(v.real).r, exact(v.imag).r)
    n, d = float(v).as_integer_ratio()
    return Q((n << S) // d)


I = Q(0, ONE)


def common(z, x2, x3):
    """the first six equations and what the last one needs"""
    W2, W3, v02, v12, v03, v13, v23 = z
    q02, q12, q03, q13, q23 = v02 * v02, v12 * v12, v03 * v03, v13 * v13, v23 * v23
    a, b, c, d, e = q02 * v02, q12 * v12, q03 * v03, q13 * v13, q23 * v23
    A, iB = W2 - W3 - x2 + x3, (x3 * W2 - x2 * W3).times_i()
    d0, d1 = (A - iB).half(), (A + iB).half()
    F = [q02 * ((I - x2) * (I - W2)) + 4, q12 * ((-I - x2) * (-I - W2)) + 4, q03 * ((I - x3) * (I - W3)) + 4, q13 * ((-I - x3) * (-I - W3)) + 4,
         q23 * ((x2 - x3) * (W2 - W3)) + 4, d1 * (a - c) - d0 * (b - d)]
    return F, (q02, q12, q03, q13), (a, b, c, d, e), A, iB, d0, d1


def plain(z, x2, x3):
    """the seven equations"""
    F, _, (a, b, c, d, e), A, iB, d0, d1 = common(z, x2, x3)
    return F + [iB * (a * d - e) - (d1 * a - d0 * b) * (a + d - e - 1)]


def beside_line(z, x2, x3):
    """the last equation divided by the explicit collinear zero"""
    F, _, (a, b, c, d, e), A, iB, d0, d1 = common(z, x2, x3)
    s1, s2 = (a - c) - (b - d), (a - c) + (b - d)
    P, R = s1 + (x3 * s2).times_i(), s1 + (x2 * s2).times_i()
    s, t = a + d - e - 1, a * d - e
    G3, G2 = (a - b) + (x3 * (a + b)).times_i(), (a - b) + (x2 * (a + b)).times_i()
    return F + [R * ((2 * (x3 * t)).times_i() - s * G3) - P * ((2 * (x2 * t)).times_i() - s * G2)]


def beside_kite(z, x2, x3):
    """the last equation divided by the explicit kite zero"""
    F, (q02, q12, q03, q13), (a, b, c, d, e), A, iB, d0, d1 = common(z, x2, x3)
    W2, W3, v02, v12, v03, v13, v23 = z
    s2, s3 = q02 + v02 * v12 + q12, q03 + v03 * v13 + q13
    s, g = a + d - e - 1, A + iB
    A1, A2, A3 = g * s2, g * s3, (b - d).times_i()
    A4, A5 = A1 * s, (a * d - e - b * s).times_i()
    n2, n3 = (v02 + v12) * (x2 * x2 + 1), (v03 + v13) * (x3 * x3 + 1)
    D2, D3 = (q02 + q12).times_i() - x2 * (q02 - q12), (q03 + q13).times_i() - x3 * (q03 - q13)
    K2, K3 = x2 * n3 * D2, x3 * n2 * D3
    return F + [2 * (K2 * (A3 * A4 + A1 * A5)) - A2 * A4 * (D2 * D3) - 2 * (K3 * (A2 * A5))]


def tree(e, w, x, y, memo):
    """an equation of a chart (leaf_chart.py) in whole numbers"""
    k = id(e)
    if k in memo: return memo[k]
    op = e[0]
    if op == "var": r = w[e[1]]
    elif op == "px": r = x
    elif op == "pt": r = y
    elif op == "cst": r = exact(e[1])
    elif op == "sci": r = e[1] * tree(e[2], w, x, y, memo)
    else:
        a = tree(e[1], w, x, y, memo)
        if op == "add": r = a + tree(e[2], w, x, y, memo)
        elif op == "sub": r = a - tree(e[2], w, x, y, memo)
        elif op == "mul": r = a * tree(e[2], w, x, y, memo)
        elif op == "sq": r = a * a
        elif op == "cb": r = a * a * a
        elif op == "neg": r = -a
        elif op == "half": r = a.half()
        else: r = a.times_i()
    memo[k] = r
    return r


def system(count, signs, chart):
    """(values and derivative in floating point, values in whole numbers) of the equations that a zero of a box solves"""
    if count == 455 and chart:
        rows, jac = leaf_chart.chart(chart)

        def both(w, x, y):
            m = {}
            return [leaf_chart.at_point(r, w, x, y, m) for r in rows], [[leaf_chart.at_point(e, w, x, y, m) for e in r] for r in jac]

        def values(w, x, y):
            m = {}
            return [tree(r, w, x, y, m) for r in rows]
        return both, values
    if count == 455:
        return leaf_cell.at_point, plain
    if count == 612:                    # no zero of such a box is found again
        return None
    if len(signs) == 3:
        return leaf_kite.deflated_at, beside_kite
    return leaf_pair.deflated_at, beside_line


def factors(J):
    """LU factors of a matrix with row exchanges"""
    A, n, order = [list(r) for r in J], len(J), list(range(len(J)))
    for j in range(n):
        p = max(range(j, n), key=lambda t: abs(A[t][j].real) + abs(A[t][j].imag))
        A[j], A[p], order[j], order[p] = A[p], A[j], order[p], order[j]
        top, d = A[j], 1 / A[j][j]
        for r in A[j + 1:]:
            q = r[j] = r[j] * d
            if q:
                for t in range(j + 1, n):
                    r[t] -= q * top[t]
    return A, order


def solution(LU, F):
    A, order = LU
    n, x = len(A), [F[i] for i in order]
    for i in range(1, n):
        r = A[i]
        for j in range(i):
            x[i] -= r[j] * x[j]
    for i in range(n - 1, -1, -1):
        r = A[i]
        for j in range(i + 1, n):
            x[i] -= r[j] * x[j]
        x[i] /= r[i]
    return x


def again(sys, start, x2, x3):
    """fourteen doubles: the zero near `start` (seven complex numbers) for the parameters x2, x3"""
    both, values = sys
    z = list(start)
    for _ in range(12):
        F, J = both(z, x2, x3)
        d = solution(factors(J), F)
        z = [a - b for a, b in zip(z, d)]
        if max(map(abs, d)) < 1e-9:
            break
    LU, w, X2, X3 = factors(both(z, x2, x3)[1]), [exact(v) for v in z], exact(x2), exact(x3)
    for _ in range(12):
        d = solution(LU, [complex(f.r / ONE, f.i / ONE) for f in values(w, X2, X3)])
        w = [a - exact(b) for a, b in zip(w, d)]
        if max(abs(v.real) + abs(v.imag) for v in d) < 1e-27:
            break
    return [v for a in w for v in (a.r / ONE, a.i / ONE)]
