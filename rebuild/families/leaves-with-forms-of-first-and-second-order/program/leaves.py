"""leaves.py: the numbers in the file of a leaf, computed again out of its box and its certificate.

A leaf is a small box |q0| <= H0, |q1| <= H1 of the two mass ratios r2 = m2 + q0, r3 = m3 + q1, with an enclosure of the six unknowns a2, e, f, p, q, t over
it (centre, two slopes, radius).  The files hold enclosures of everything that follows from them: the sixteen numbers `stL`, a 5 x 5 system `NL` with right
sides `bL`, weights `pw`, a near inverse `Y`, solutions `s1` .. `s5`, and twelve numbers `atL` that decide.  They were computed with an arithmetic of
enclosures: a form is centre + slopes + (in the second order) products and noise, and a radius; every step enlarges the radius by what was left out.  Lean
computes with its own exact forms and checks that they lie in the written ones.

The digits depend on the order of the steps and on the precision (DIGITS decimal places, 40 or 90), so both are kept as they were.  Needs mpmath."""
from fractions import Fraction

import mpmath as mp

UNIT, GRID, SLACK = 2 ** 80, 2 ** 100, 192          # certificates in units of 2^-80; centres and slopes on the grid 2^-100


# ---------- moduli ----------

def above(z):
    """a little above |z|: one step of Newton's method"""
    a, b = abs(mp.re(z)), abs(mp.im(z))
    x, y = max(a, b), min(a, b)
    if x == 0:
        return mp.mpf(0)
    u = x + y * y / (2 * x)
    if u == 0:
        return mp.mpf(0)
    return (u + (a * a + b * b) / u) / 2


def below(z):
    s = above(z)
    return (mp.re(z) ** 2 + mp.im(z) ** 2) / s if s != 0 else mp.mpf(0)


# ---------- forms of the first order ----------

class First:
    """centre c, slopes l0, l1, radius r over |q0| <= H0, |q1| <= H1"""
    H0 = H1 = mp.mpf(0)
    __slots__ = ("c", "l0", "l1", "r")

    def __init__(self, c, l0=0, l1=0, r=0):
        self.c, self.l0, self.l1, self.r = mp.mpc(c), mp.mpc(l0), mp.mpc(l1), mp.mpf(r)

    def span(self):
        return above(self.l0) * First.H0 + above(self.l1) * First.H1

    def hi(self):
        return above(self.c) + self.span() + self.r

    def add(self, o):
        return First(self.c + o.c, self.l0 + o.l0, self.l1 + o.l1, self.r + o.r)

    def sub(self, o):
        return First(self.c - o.c, self.l0 - o.l0, self.l1 - o.l1, self.r + o.r)

    def neg(self):
        return First(-self.c, -self.l0, -self.l1, self.r)

    @staticmethod
    def slack():
        return mp.mpf(2) / mp.mpf(2) ** SLACK * (1 + First.H0 + First.H1) + mp.mpf(2) ** (-SLACK)

    def mul(self, o):
        sa, sb = self.span(), o.span()
        r = sa * sb + self.r * (above(o.c) + sb) + o.r * (above(self.c) + sa) + self.r * o.r
        return First(self.c * o.c, self.c * o.l0 + o.c * self.l0, self.c * o.l1 + o.c * self.l1, r + First.slack())

    def inv(self):
        L, s = below(self.c), self.span() + self.r
        if not s < L:
            raise ValueError("an enclosure that holds 0 has no inverse")
        ic = 1 / self.c
        return First(ic, -(self.l0 * ic * ic), -(self.l1 * ic * ic), self.r / (L * L) + s * s / (L * L * (L - s)) + First.slack())


# ---------- forms of the second order, with noise ----------

def joined(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]


class Second:
    """centre, slopes, second-order part q00, q01, q11, noise slopes ns (each with a factor in [-1, 1]), radius"""
    H0 = H1 = mp.mpf(0)
    __slots__ = ("c", "l0", "l1", "q00", "q01", "q11", "ns", "r")

    def __init__(self, c, l0=0, l1=0, q00=0, q01=0, q11=0, ns=(), r=0):
        self.c, self.l0, self.l1 = mp.mpc(c), mp.mpc(l0), mp.mpc(l1)
        self.q00, self.q01, self.q11 = mp.mpc(q00), mp.mpc(q01), mp.mpc(q11)
        self.ns = [mp.mpc(z) for z in ns]
        self.r = mp.mpf(r)

    def lin(self):
        return above(self.l0) * Second.H0 + above(self.l1) * Second.H1

    def quad(self):
        return above(self.q00) * Second.H0 * Second.H0 + above(self.q01) * Second.H0 * Second.H1 + above(self.q11) * Second.H1 * Second.H1

    def noise(self):
        return sum((above(z) for z in self.ns), mp.mpf(0))

    def hi(self):
        return above(self.c) + self.lin() + self.noise() + self.quad() + self.r

    def add(self, o):
        return Second(self.c + o.c, self.l0 + o.l0, self.l1 + o.l1, self.q00 + o.q00, self.q01 + o.q01, self.q11 + o.q11, joined(self.ns, o.ns), self.r + o.r)

    def sub(self, o):
        return Second(self.c - o.c, self.l0 - o.l0, self.l1 - o.l1, self.q00 - o.q00, self.q01 - o.q01, self.q11 - o.q11, joined(self.ns, [-z for z in o.ns]), self.r + o.r)

    def neg(self):
        return Second(-self.c, -self.l0, -self.l1, -self.q00, -self.q01, -self.q11, [-z for z in self.ns], self.r)

    @staticmethod
    def slack(n):
        H0, H1 = Second.H0, Second.H1
        return mp.mpf(2) / mp.mpf(2) ** SLACK * (1 + H0 + H1 + H0 * H0 + H0 * H1 + H1 * H1 + n) + mp.mpf(2) ** (-SLACK)

    def mul(self, o):
        a, b = self, o
        la, lb, na, nb, qa, qb = a.lin(), b.lin(), a.noise(), b.noise(), a.quad(), b.quad()
        r = (la * nb + na * lb + na * nb + (la + na) * qb + qa * (lb + nb) + qa * qb + a.r * (above(b.c) + lb + nb + qb)
             + b.r * (above(a.c) + la + na + qa) + a.r * b.r)
        out = Second(a.c * b.c, a.c * b.l0 + b.c * a.l0, a.c * b.l1 + b.c * a.l1, a.c * b.q00 + b.c * a.q00 + a.l0 * b.l0,
                     a.c * b.q01 + b.c * a.q01 + (a.l0 * b.l1 + a.l1 * b.l0), a.c * b.q11 + b.c * a.q11 + a.l1 * b.l1,
                     joined([a.c * z for z in b.ns], [b.c * z for z in a.ns]), r)
        out.r += Second.slack(len(out.ns))
        return out

    def inv(self):
        L, S = below(self.c), self.lin() + self.noise() + self.quad() + self.r
        if not S < L:
            raise ValueError("an enclosure that holds 0 has no inverse")
        la, na, qa = self.lin(), self.noise(), self.quad()
        r = self.r / (L * L) + (na + qa + self.r) * (2 * la + na + qa + self.r) / (L * L * L) + S ** 3 / (L * L * L * (L - S))
        ic = 1 / self.c
        ic2 = ic * ic
        ic3 = ic2 * ic
        out = Second(ic, -(self.l0 * ic2), -(self.l1 * ic2), -(self.q00 * ic2) + self.l0 * self.l0 * ic3,
                     -(self.q01 * ic2) + (self.l0 * self.l1 + self.l1 * self.l0) * ic3, -(self.q11 * ic2) + self.l1 * self.l1 * ic3,
                     [-(z * ic2) for z in self.ns], r)
        out.r += Second.slack(len(out.ns))
        return out

    def bare(self):
        return Second(self.c, self.l0, self.l1, self.q00, self.q01, self.q11, self.ns, 0)

    def first(self):
        """the form of the first order that holds this one"""
        H0, H1 = Second.H0, Second.H1
        c = self.c + self.q00 * (H0 * H0 / 2) + self.q11 * (H1 * H1 / 2)
        r = self.r + self.noise() + above(self.q00) * (H0 * H0 / 2) + above(self.q01) * (H0 * H1) + above(self.q11) * (H1 * H1 / 2)
        return First(c, self.l0, self.l1, r)


# ---------- written numbers ----------

def on_grid(z):
    return (Fraction(int(mp.nint(mp.re(z) * GRID)), GRID), Fraction(int(mp.nint(mp.im(z) * GRID)), GRID))


def number(x):
    return mp.mpf(x.numerator) / x.denominator


def pair(z):
    return mp.mpc(mp.mpf(z[0].numerator) / z[0].denominator, mp.mpf(z[1].numerator) / z[1].denominator)


def radius(r):
    return Fraction(int(mp.ceil(r * mp.mpf(2) ** 200)), 2 ** 200)


def written1(a):
    """a form of the first order as it is written: centre and slopes on the grid, the radius enlarged"""
    c, l0, l1 = on_grid(a.c), on_grid(a.l0), on_grid(a.l1)
    return (c, l0, l1, radius(a.r * (1 + mp.mpf(2) ** -20) + 4 * (1 + First.H0 + First.H1) / mp.mpf(GRID) + mp.mpf(2) ** -180))


def read1(L):
    return First(pair(L[0]), pair(L[1]), pair(L[2]), number(L[3]))


def written2(a):
    H0, H1 = Second.H0, Second.H1
    w = 1 + H0 + H1 + H0 * H0 + H0 * H1 + H1 * H1 + len(a.ns)
    r = radius(a.r * (1 + mp.mpf(2) ** -20) + 4 * w / mp.mpf(GRID) + mp.mpf(2) ** -180)
    return (on_grid(a.c), on_grid(a.l0), on_grid(a.l1), on_grid(a.q00), on_grid(a.q01), on_grid(a.q11), [on_grid(z) for z in a.ns], r)


def read2(L):
    return Second(pair(L[0]), pair(L[1]), pair(L[2]), pair(L[3]), pair(L[4]), pair(L[5]), [pair(z) for z in L[6]], number(L[7]))


def q_text(x):
    x = Fraction(x)
    return "(%d : ℚ)" % x.numerator if x.denominator == 1 else "(%d / %d : ℚ)" % (x.numerator, x.denominator)


def c_text(z):
    return "⟨%s, %s⟩" % (q_text(z[0]), q_text(z[1]))


def text1(L):
    return "⟨%s, %s, %s, %s⟩" % (c_text(L[0]), c_text(L[1]), c_text(L[2]), q_text(L[3]))


def text2(L):
    return "⟨%s, %s, %s, %s, %s, %s, [%s], %s⟩" % (c_text(L[0]), c_text(L[1]), c_text(L[2]), c_text(L[3]), c_text(L[4]), c_text(L[5]), ", ".join([c_text(z) for z in L[6]]), q_text(L[7]))


# ---------- the formulas, as trees ----------

class E:
    """an expression: 'inp' (an input), 'cst' (a whole number), add, sub, mul, neg, inv"""

    def __init__(self, op, *a):
        self.op, self.a = op, a

    def __add__(self, o):
        return E("add", self, expr(o))

    def __radd__(self, o):
        return E("add", expr(o), self)

    def __sub__(self, o):
        return E("sub", self, expr(o))

    def __rsub__(self, o):
        return E("sub", expr(o), self)

    def __mul__(self, o):
        return E("mul", self, expr(o))

    def __rmul__(self, o):
        return E("mul", expr(o), self)

    def __neg__(self):
        return E("neg", self)


def expr(o):
    return o if isinstance(o, E) else E("cst", int(o))


def inp(i):
    return E("inp", i)


ONE = E("cst", 1)


def cube(t):
    return t * t * t


def is_number(x, *values):
    return isinstance(x, int) and x in values


def term_x(rd, ma, mb, dab, dxa, dya, ddx, ddy):
    pre = rd * (ma * mb * cube(dab))
    if is_number(ddx, 0):
        if is_number(ddy, 1):
            return pre * (3 * dxa) * expr(ddy)
        if is_number(ddy, -1):
            return -(pre * (3 * dxa))
        return pre * (3 * dxa * expr(ddy))
    if is_number(ddy, 0):
        return pre * (dya * expr(ddx))
    return pre * (dya * expr(ddx) + 3 * dxa * expr(ddy))


def term_y(rd, ma, mb, dab, dxa, dya, ddx, ddy):
    pre = rd * (ma * mb * cube(dab))
    if is_number(ddx, 0):
        if is_number(ddy, 1):
            return pre * dxa
        if is_number(ddy, -1):
            return -(pre * dxa)
        return pre * (dxa * expr(ddy))
    if is_number(ddy, 0):
        return pre * (3 * dya * expr(ddx))
    return pre * (3 * dya * expr(ddx) + dxa * expr(ddy))


def names():
    """the inputs of all formulas: four masses, two squares, four heights, five distances"""
    return [inp(i) for i in range(4)] + [ONE, inp(4), inp(5)] + [inp(i) for i in range(6, 10)] + [inp(10), inp(11), inp(12), ONE, inp(13), inp(14)]


def matrix():
    m1, m2, m3, m5, X1, X2, X3, Y1, Y2, Y3, Y4, D12, D13, D23, D15, D25, D35 = names()
    x, y = term_x, term_y
    d2 = (Y3 - Y2) * (Y3 - Y4) * (Y3 - Y1)
    d3 = (X1 - X2) * (X1 - X3) * X1
    d4 = (X2 - X1) * (X2 - X3) * X2
    M = [[None] * 5 for _ in range(5)]
    M[0][0] = x((Y1-Y4)*(Y1-Y2), m5, m2, D25, -X2, Y1-Y3, -m3, 0) + x((Y1-Y2)*(Y1-Y3), m5, m3, D35, -X3, Y1-Y4, m2, 0)
    M[0][1] = x((Y1-Y3)*(Y1-Y4), m5, m1, D15, -X1, Y1-Y2, 0, 1) + x((Y1-Y4)*(Y1-Y2), m5, m2, D25, -X2, Y1-Y3, 0, 1) + x((Y1-Y2)*(Y1-Y3), m5, m3, D35, -X3, Y1-Y4, 0, 1)
    M[0][2] = x((Y1-Y3)*(Y1-Y4), m5, m1, D15, -X1, Y1-Y2, 0, -1)
    M[0][3] = x((Y1-Y4)*(Y1-Y2), m5, m2, D25, -X2, Y1-Y3, 0, -1)
    M[0][4] = x((Y1-Y2)*(Y1-Y3), m5, m3, D35, -X3, Y1-Y4, 0, -1)
    M[1][0] = x((Y2-Y4)*(Y2-Y1), m1, m2, D12, X1-X2, Y2-Y3, -m3, 0) + x((Y2-Y1)*(Y2-Y3), m1, m3, D13, X1-X3, Y2-Y4, m2, 0)
    M[1][1] = x((Y2-Y3)*(Y2-Y4), m1, m5, D15, X1, Y2-Y1, 0, -1)
    M[1][2] = x((Y2-Y4)*(Y2-Y1), m1, m2, D12, X1-X2, Y2-Y3, 0, 1) + x((Y2-Y1)*(Y2-Y3), m1, m3, D13, X1-X3, Y2-Y4, 0, 1) + x((Y2-Y3)*(Y2-Y4), m1, m5, D15, X1, Y2-Y1, 0, 1)
    M[1][3] = x((Y2-Y4)*(Y2-Y1), m1, m2, D12, X1-X2, Y2-Y3, 0, -1)
    M[1][4] = x((Y2-Y1)*(Y2-Y3), m1, m3, D13, X1-X3, Y2-Y4, 0, -1)
    M[2][0] = 2 * d2 * m2 * m3 + x((Y3-Y4)*(Y3-Y1), m2, m1, D12, X2-X1, Y3-Y2, m3, 0) + x((Y3-Y1)*(Y3-Y2), m2, m3, D23, X2-X3, Y3-Y4, m3+m2, 0) + x((Y3-Y2)*(Y3-Y4), m2, m5, D25, X2, Y3-Y1, m3, 0)
    M[2][1] = x((Y3-Y2)*(Y3-Y4), m2, m5, D25, X2, Y3-Y1, 0, -1)
    M[2][2] = x((Y3-Y4)*(Y3-Y1), m2, m1, D12, X2-X1, Y3-Y2, 0, -1)
    M[2][3] = x((Y3-Y4)*(Y3-Y1), m2, m1, D12, X2-X1, Y3-Y2, 0, 1) + x((Y3-Y1)*(Y3-Y2), m2, m3, D23, X2-X3, Y3-Y4, 0, 1) + x((Y3-Y2)*(Y3-Y4), m2, m5, D25, X2, Y3-Y1, 0, 1)
    M[2][4] = x((Y3-Y1)*(Y3-Y2), m2, m3, D23, X2-X3, Y3-Y4, 0, -1)
    M[3][0] = y((X1-X3)*X1, m1, m2, D12, X1-X2, Y2-Y3, -m3, 0) + y(X1*(X1-X2), m1, m3, D13, X1-X3, Y2-Y4, m2, 0)
    M[3][1] = y((X1-X2)*(X1-X3), m1, m5, D15, X1, Y2-Y1, 0, -1)
    M[3][2] = 2 * d3 * m1 + y((X1-X3)*X1, m1, m2, D12, X1-X2, Y2-Y3, 0, 1) + y(X1*(X1-X2), m1, m3, D13, X1-X3, Y2-Y4, 0, 1) + y((X1-X2)*(X1-X3), m1, m5, D15, X1, Y2-Y1, 0, 1)
    M[3][3] = y((X1-X3)*X1, m1, m2, D12, X1-X2, Y2-Y3, 0, -1)
    M[3][4] = y(X1*(X1-X2), m1, m3, D13, X1-X3, Y2-Y4, 0, -1)
    M[4][0] = y((X2-X3)*X2, m2, m1, D12, X2-X1, Y3-Y2, m3, 0) + y(X2*(X2-X1), m2, m3, D23, X2-X3, Y3-Y4, m3+m2, 0) + y((X2-X1)*(X2-X3), m2, m5, D25, X2, Y3-Y1, m3, 0)
    M[4][1] = y((X2-X1)*(X2-X3), m2, m5, D25, X2, Y3-Y1, 0, -1)
    M[4][2] = y((X2-X3)*X2, m2, m1, D12, X2-X1, Y3-Y2, 0, -1)
    M[4][3] = 2 * d4 * m2 + y((X2-X3)*X2, m2, m1, D12, X2-X1, Y3-Y2, 0, 1) + y(X2*(X2-X1), m2, m3, D23, X2-X3, Y3-Y4, 0, 1) + y((X2-X1)*(X2-X3), m2, m5, D25, X2, Y3-Y1, 0, 1)
    M[4][4] = y(X2*(X2-X1), m2, m3, D23, X2-X3, Y3-Y4, 0, -1)
    return M


def sides_and_atoms():
    """the right sides 3, 4 and 5, and the twelve numbers `atL`"""
    m1, m2, m3, m5, X1, X2, X3, Y1, Y2, Y3, Y4, D12, D13, D23, D15, D25, D35 = names()
    a2, a3 = inp(15), inp(16)
    x = [inp(17 + k) for k in range(5)]
    x12, x34 = inp(22), inp(23)
    g04, yLs, yLx, yQ = inp(24), inp(25), inp(26), inp(27)
    d = [(Y1-Y2)*(Y1-Y3)*(Y1-Y4), (Y2-Y3)*(Y2-Y4)*(Y2-Y1), (Y3-Y2)*(Y3-Y4)*(Y3-Y1), (X1-X2)*(X1-X3)*X1, (X2-X1)*(X2-X3)*X2]
    cof = [((Y1-Y2)*(Y1-Y3)) * m5 * m3 * cube(D35) * (Y1-Y4), ((Y2-Y1)*(Y2-Y3)) * m1 * m3 * cube(D13) * (Y2-Y4),
           ((Y3-Y1)*(Y3-Y2)) * m2 * m3 * cube(D23) * (Y3-Y4), 3 * (X1*(X1-X2)) * m1 * m3 * cube(D13) * (Y2-Y4),
           3 * (X2*(X2-X1)) * m2 * m3 * cube(D23) * (Y3-Y4)]
    rd3 = (X1-X2)*(X1-X3)
    rd4 = (X2-X1)*(X2-X3)
    S5 = m1*cube(D15) + m2*cube(D25) + m3*cube(D35)
    third = [8 * d[0] * m3 * m3 + 4 * m3 * cof[0]] + [4 * m3 * cof[k] for k in range(1, 5)]
    fourth = [4 * d[0] * m3 * m3 * m5 * S5, (-4) * d[1] * m3 * m3 * m1 * m5 * cube(D15), (-4) * d[2] * m3 * m3 * m2 * m5 * cube(D25),
              (-12) * m3 * m3 * rd3 * m1 * m5 * cube(D15) * (Y2-Y1), (-12) * m3 * m3 * rd4 * m2 * m5 * cube(D25) * (Y3-Y1)]
    x0 = x[0]

    def gap(i, j):
        return {(1, 2): lambda: x12, (2, 1): lambda: -x12, (3, 4): lambda: x34, (4, 3): lambda: -x34}.get((i, j), lambda: x[i] - x[j])()

    def quad_x(rd, ma, mb, d0, dx0, dy0, ddx, ddy):
        return rd * rd * ma * mb * ((-3) * dy0 * d0 * d0 * d0 * d0 * d0 * (ddx * dy0 + dx0 * ddy) * (ddx * dy0 + dx0 * ddy) - 12 * cube(d0) * dx0 * ddy * ddy)

    def quad_y(rd, ma, mb, d0, dx0, dy0, ddx, ddy):
        return rd * rd * ma * mb * ((-3) * dx0 * d0 * d0 * d0 * d0 * d0 * (ddx * dy0 + dx0 * ddy) * (ddx * dy0 + dx0 * ddy) - 12 * cube(d0) * dy0 * ddx * ddx)
    Z = expr(0)
    b = [quad_x((Y1-Y3)*(Y1-Y4), m5, m1, D15, -X1, Y1-Y2, Z, gap(1, 2)) + quad_x((Y1-Y4)*(Y1-Y2), m5, m2, D25, -X2, Y1-Y3, -(m3*x0), gap(1, 3))
         + quad_x((Y1-Y2)*(Y1-Y3), m5, m3, D35, -X3, Y1-Y4, m2*x0, gap(1, 4)),
         quad_x((Y2-Y4)*(Y2-Y1), m1, m2, D12, X1-X2, Y2-Y3, -(m3*x0), gap(2, 3)) + quad_x((Y2-Y1)*(Y2-Y3), m1, m3, D13, X1-X3, Y2-Y4, m2*x0, gap(2, 4))
         + quad_x((Y2-Y3)*(Y2-Y4), m1, m5, D15, X1, Y2-Y1, Z, gap(2, 1)),
         quad_x((Y3-Y4)*(Y3-Y1), m2, m1, D12, X2-X1, Y3-Y2, m3*x0, gap(3, 2)) + quad_x((Y3-Y1)*(Y3-Y2), m2, m3, D23, X2-X3, Y3-Y4, (m3+m2)*x0, gap(3, 4))
         + quad_x((Y3-Y2)*(Y3-Y4), m2, m5, D25, X2, Y3-Y1, m3*x0, gap(3, 1)),
         quad_y((X1-X3)*X1, m1, m2, D12, X1-X2, Y2-Y3, -(m3*x0), gap(2, 3)) + quad_y(X1*(X1-X2), m1, m3, D13, X1-X3, Y2-Y4, m2*x0, gap(2, 4))
         + quad_y((X1-X2)*(X1-X3), m1, m5, D15, X1, Y2-Y1, Z, gap(2, 1)),
         quad_y((X2-X3)*X2, m2, m1, D12, X2-X1, Y3-Y2, m3*x0, gap(3, 2)) + quad_y(X2*(X2-X1), m2, m3, D23, X2-X3, Y3-Y4, (m3+m2)*x0, gap(3, 4))
         + quad_y(rd4, m2, m5, D25, X2, Y3-Y1, m3*x0, gap(3, 1)) + ((-12) * d[4] * rd4 * m3 * X1 * m2 * (expr(-1) * cube(a2)) * (m3 * x0))]
    fifth = [b[k] * E("inv", d[k]) for k in range(5)]
    a2c, a3c = cube(a2), cube(a3)
    S3 = m1 + m2 * a2c + m3 * a3c
    SY = m1 * (3 * Y2 - 2 * Y1) + m2 * a2c * X2 * (3 * Y3 - 2 * Y1) + m3 * a3c * X3 * (3 * Y4 - 2 * Y1)
    d23c = a2c - a3c
    Ycom = m1 * Y2 + m2 * Y3 + m3 * Y4 + m5 * Y1
    iDn = E("inv", m1 * m2 * m2 * d[4] * g04 * (1 - a2c) * (1 - a2c))
    a2f = a2c * a2 * a2
    a3f = a3c * a3 * a3
    atoms = [m3 * m3 * m5 * S3, m3 * m3 * SY, m3 * m3 * S3, m5 * (m3 * m2 * d23c * yLs + 4 * m3 * m3 * a3c), m3 * m2 * d23c * yLx,
             m5 * m3 * x[1], m3 * (m1 * x[2] + m2 * x[3] + m3 * x[4]), x0 * x0 * m2 * m3 * (m3 * a2f + m2 * a3f), m3 * m2 * d23c * yQ,
             X3 * m5 * Y1 * iDn, X3 * Ycom * iDn, m5]
    return third, fourth, fifth, atoms


def exact_heights(t):
    """differences of the heights (inputs 6 .. 9) taken from the inputs 28, 29, 30, which hold them without loss"""
    def off(a):
        return E("cst", 0) if a == 6 else E("cst", 1) if a == 7 else inp(28) if a == 8 else inp(29)

    if t.op in ("cst", "inp"):
        return t
    if t.op == "sub" and t.a[0].op == "inp" and t.a[1].op == "inp":
        a, b = t.a[0].a[0], t.a[1].a[0]
        if 6 <= a <= 9 and 6 <= b <= 9:
            if (a, b) == (8, 9):
                return inp(30)
            if (a, b) == (9, 8):
                return E("neg", inp(30))
            return E("sub", off(a), off(b))
        return E("sub", inp(a), inp(b))
    return E(t.op, *[exact_heights(u) for u in t.a])


def formulas(x):
    """x: what is done to every tree"""
    m = matrix()
    system = [[m[j][0], m[j][1], E("add", m[j][1], m[j][2]), m[j][3], E("add", m[j][3], m[j][4])] for j in range(5)]
    two, one = E("cst", 2), E("cst", 1)
    d3 = E("mul", E("sub", one, inp(4)), E("sub", one, inp(5)))
    d4 = E("mul", E("mul", E("sub", inp(4), one), E("sub", inp(4), inp(5))), inp(4))
    a2c = E("mul", E("mul", inp(15), inp(15)), inp(15))
    side = [E("cst", 0)] * 3 + [E("neg", E("mul", E("mul", E("mul", two, inp(2)), d3), inp(0))), E("neg", E("mul", E("mul", E("mul", E("mul", two, inp(2)), d4), inp(1)), a2c))]
    third, fourth, fifth, atoms = sides_and_atoms()
    return [[x(t) for t in r] for r in system], [x(t) for t in side], [x(t) for t in third], [x(t) for t in fourth], [x(t) for t in fifth], [x(t) for t in atoms]


EXACT, PLAIN = formulas(exact_heights), formulas(lambda t: t)


def value(t, X, Form):
    if t.op == "cst":
        return Form(t.a[0])
    if t.op == "inp":
        return X[t.a[0]] if t.a[0] < len(X) else Form(0)
    if t.op == "neg":
        return value(t.a[0], X, Form).neg()
    if t.op == "inv":
        return value(t.a[0], X, Form).inv()
    a, b = value(t.a[0], X, Form), value(t.a[1], X, Form)
    return a.add(b) if t.op == "add" else a.sub(b) if t.op == "sub" else a.mul(b)


def total(xs):
    s = xs[0]
    for t in xs[1:]:
        s = s.add(t)
    return s


def state0(r2, r3, a2, e, f, p, q, t):
    """the sixteen numbers in the way of the first files: heights as they are"""
    one = First(1)
    cb = lambda a: a.mul(a).mul(a)  # noqa: E731
    ia2 = a2.inv()
    x2 = ia2.mul(ia2)
    a2sq = a2.mul(a2)
    a3 = one.add(r2.mul(a2)).mul(r3.inv()).neg()
    ia3 = a3.inv()
    x3 = ia3.mul(ia3)
    a3sq = a3.mul(a3)
    e3, f3, p3, q3, t3 = cb(e), cb(f), cb(p), cb(q), cb(t)
    k1 = e3.sub(f3)
    k2 = f3.sub(one).mul(a2sq)
    k3 = one.sub(e3).mul(a3sq)
    A1 = k2.mul(p3).mul(one.sub(x2)).add(k3.mul(q3).mul(one.sub(x3)))
    A2 = k1.mul(p3).mul(x2.sub(one)).add(k3.mul(t3).mul(x2.sub(x3)))
    B2 = e3.mul(x2)
    idet = A1.mul(B2).sub(A2).inv()
    tt = B2.sub(x2).mul(idet)
    m5 = A1.mul(x2).sub(A2).mul(idet)
    m1, m2, m3 = tt.mul(k1), tt.mul(k2), tt.mul(k3)
    y2 = x2.mul(e.mul(e)).inv()
    y3 = x3.mul(f.mul(f)).inv()
    Y1 = m2.mul(p3).mul(one.sub(y2)).add(m3.mul(q3).mul(one.sub(y3))).add(m5).sub(one)
    return [m1, m2, m3, m5, x2, x3, Y1, Y1.add(one), Y1.add(y2), Y1.add(y3), p, q, t, e, f, a2], [], a3


def state(Form, kind, r2, r3, a2, e, f, p, q, t):
    """the sixteen numbers of a point, the three exact heights, and a3"""
    M = lambda u, v: u.mul(v)  # noqa: E731
    cb = lambda u: M(M(u, u), u)  # noqa: E731
    one = Form(1)
    ia2 = a2.inv()
    x2 = M(ia2, ia2)
    a2sq = M(a2, a2)
    ir3 = r3.inv()
    a3 = M(one.add(M(r2, a2)), ir3).neg()
    ia3 = a3.inv()
    x3 = M(ia3, ia3)
    a3sq = M(a3, a3)
    e3, f3, p3, q3, t3 = cb(e), cb(f), cb(p), cb(q), cb(t)
    k1 = e3.sub(f3)
    k2 = M(f3.sub(one), a2sq)
    k3 = M(one.sub(e3), a3sq)
    A1 = M(M(k2, p3), one.sub(x2)).add(M(M(k3, q3), one.sub(x3)))
    A2 = M(M(k1, p3), x2.sub(one)).add(M(M(k3, t3), x2.sub(x3)))
    B2 = M(e3, x2)
    det = M(A1, B2).sub(A2)
    idet = det.inv()
    tt = M(B2.sub(x2), idet)
    m5 = M(M(A1, x2).sub(A2), idet) if kind == 1 else one.sub(M(A1, tt))
    m1, m2, m3 = M(tt, k1), M(tt, k2), M(tt, k3)
    y2 = M(x2, M(e, e)).inv()
    y3 = M(x3, M(f, f)).inv()
    y23 = M(M(M(a2, e.add(f)).sub(M(a2.add(a3), e)), M(a2, f).add(M(a3, e))), M(M(e, f), M(e, f)).inv())
    Y1 = (M(M(M(tt, k2.sub(k3)), p3), one.sub(y2)).add(M(M(M(m3, p.add(q)), M(p, p).sub(M(p, q)).add(M(q, q))), one.sub(y2)))
          .add(M(M(m3, q3), y23)).sub(M(A1, tt)))
    return [m1, m2, m3, m5, x2, x3, Y1, Y1.add(one), Y1.add(y2), Y1.add(y3), p, q, t, e, f, a2], [y2, y3, y23], a3


# ---------- the 5 x 5 systems ----------

def weights(G):
    """the largest eigenvector of a matrix of positive numbers, by iteration"""
    n = len(G)
    eps = max(max(r) for r in G) * mp.mpf("1e-12") + mp.mpf("1e-40")
    H = [[G[i][k] + eps for k in range(n)] for i in range(n)]
    p = [mp.mpf(1)] * n
    for _ in range(300):
        q = [sum(H[i][k] * p[k] for k in range(n)) for i in range(n)]
        s = max(q)
        p = [t / s for t in q]
    return [Fraction(int(mp.nint(p[k] / max(p) * 2 ** 40)), 2 ** 40) for k in range(n)]


def norm_of_rest(Y, M, Form):
    """the rows of 1 - Y M, as sums of moduli"""
    return [[Form(1 if i == k else 0).sub(total([Y[i][j].mul(M[j][k]) for j in range(5)])).hi() for k in range(5)] for i in range(5)]


class Solver1:
    """solutions of the first order: an approximate one, and the radius by a contraction"""

    def __init__(self, M, Y):
        self.M, self.Yq = M, Y
        self.Y = [[First(pair(Y[i][j])) for j in range(5)] for i in range(5)]
        self.g = max(sum(r) for r in norm_of_rest(self.Y, M, First))

    def solve(self, b):
        Y, M = mp.matrix([[pair(self.Yq[i][j]) for j in range(5)] for i in range(5)]), self.M
        vc = Y * mp.matrix([t.c for t in b])
        vs = []
        for part in ("l0", "l1"):
            vs.append(Y * mp.matrix([getattr(b[i], part) - sum(getattr(M[i][k], part) * vc[k] for k in range(5)) for i in range(5)]))
        v = [[on_grid(w[i]) for i in range(5)] for w in (vc, vs[0], vs[1])]
        x = [First(pair(v[0][k]), pair(v[1][k]), pair(v[2][k]), 0) for k in range(5)]
        rest = [total([self.Y[i][j].mul(b[j].sub(total([M[j][k].mul(x[k]) for k in range(5)]))) for j in range(5)]) for i in range(5)]
        m = max(t.hi() for t in rest)
        return v, [First(x[i].c + rest[i].c, x[i].l0 + rest[i].l0, x[i].l1 + rest[i].l1, rest[i].r + self.g * m / (1 - self.g)) for i in range(5)]


def up60(x):
    return Fraction(int(mp.ceil(x * (1 + mp.mpf(2) ** -20) * mp.mpf(2) ** 60)) + 1, 2 ** 60)


class Solver2:
    """the same in the second order; if `rounded`, the norm gK and the rests mK are rounded up and written too"""

    def __init__(self, M, Y, rounded):
        self.M, self.rounded = M, rounded
        self.Y = [[read2(Y[i][j]).bare() for j in range(5)] for i in range(5)]
        self.g = max(sum(r) for r in norm_of_rest(self.Y, M, Second))
        self.gK, self.mK = up60(self.g), []

    def expansion(self, b):
        """the solution up to the second order in q0, q1, on the grid"""
        M = self.M
        mat = lambda f: mp.matrix([[f(M[i][k]) for k in range(5)] for i in range(5)])  # noqa: E731
        vec = lambda f: mp.matrix([f(b[i]) for i in range(5)])  # noqa: E731
        A0, A1, A2 = mat(lambda a: a.c), mat(lambda a: a.l0), mat(lambda a: a.l1)
        A00, A01, A11 = mat(lambda a: a.q00), mat(lambda a: a.q01), mat(lambda a: a.q11)
        b0, b1, b2 = vec(lambda a: a.c), vec(lambda a: a.l0), vec(lambda a: a.l1)
        b00, b01, b11 = vec(lambda a: a.q00), vec(lambda a: a.q01), vec(lambda a: a.q11)
        I = mp.inverse(A0)
        x0 = I * b0
        x1 = I * (b1 - A1 * x0)
        x2 = I * (b2 - A2 * x0)
        x00 = I * (b00 - A1 * x1 - A00 * x0)
        x01 = I * (b01 - A1 * x2 - A2 * x1 - A01 * x0)
        x11 = I * (b11 - A2 * x2 - A11 * x0)
        return [[on_grid(v[k]) for v in (x0, x1, x2, x00, x01, x11)] for k in range(5)]

    def solve(self, b):
        gK = number(self.gK) if self.rounded else self.g
        if not gK < 1:
            raise ValueError("no contraction")
        v = self.expansion(b)
        x = [Second(pair(t[0]), pair(t[1]), pair(t[2]), pair(t[3]), pair(t[4]), pair(t[5]), (), 0) for t in v]
        xb = [t.bare() for t in x]
        rest = [total([self.Y[i][j].mul(b[j].sub(total([self.M[j][k].mul(xb[k]) for k in range(5)]))) for j in range(5)]) for i in range(5)]
        m = max(t.hi() for t in rest)
        if self.rounded:
            self.mK.append(up60(m))
            m = number(self.mK[-1])
        return v, [Second(x[i].c + rest[i].c, x[i].l0 + rest[i].l0, x[i].l1 + rest[i].l1, x[i].q00 + rest[i].q00, x[i].q01 + rest[i].q01,
                          x[i].q11 + rest[i].q11, joined(x[i].ns, rest[i].ns), rest[i].r + gK * m / (1 - gK)) for i in range(5)]


def near_inverse(M):
    """the inverse of the matrix of forms with its two slopes, as forms of the second order, on the grid"""
    mat = lambda f: mp.matrix([[f(M[i][k]) for k in range(5)] for i in range(5)])  # noqa: E731
    I = mp.inverse(mat(lambda a: a.c))
    I0, I1 = I * mat(lambda a: a.l0) * I, I * mat(lambda a: a.l1) * I
    zero = (Fraction(0), Fraction(0))
    return [[(on_grid(I[i, k]), on_grid(-I0[i, k]), on_grid(-I1[i, k]), zero, zero, zero, [], Fraction(0)) for k in range(5)] for i in range(5)]


# ---------- a leaf ----------

NAMES = ("a2", "e", "f", "p", "q", "t")


def leaf(kind, noise, huge, digits, n):
    """kind 0, 1, 2: first order, the masses and heights taken in three ways; kind 3, 4: second order (4: the matrix of the system not rounded).  n = 54 whole numbers in units of 2^-80: H0, H1, m2, m3, then for each unknown centre (2), slopes (4), radius of the real and of the imaginary part.
    Returned: the bodies of the definitions of the file, by name"""
    mp.mp.dps = digits
    order = 2 if kind >= 3 else 1
    Form, write, read, text = (First, written1, read1, text1) if order == 1 else (Second, written2, read2, text2)
    n = [Fraction(x, UNIT) for x in n]
    First.H0 = Second.H0 = number(n[0])
    First.H1 = Second.H1 = number(n[1])
    zero, one = (Fraction(0), Fraction(0)), (Fraction(1), Fraction(0))
    box = [((n[2], Fraction(0)), one, zero, Fraction(0)), ((n[3], Fraction(0)), zero, one, Fraction(0))]
    for k in range(6):
        c = n[4 + 8 * k:12 + 8 * k]
        box.append(((c[0], c[1]), (c[2], c[3]), (c[4], c[5]), abs(c[6]) + abs(c[7])))
    if order == 1:
        X = [read1(b) for b in box]
        body = {"X": [text1(b) for b in box]}
    else:
        X = [Second(pair(b[0]), pair(b[1]), pair(b[2]), 0, 0, 0, (), number(b[3])) for b in box]
        body = {"X": [text1(b) for b in box]}
        if noise:
            L = [(b[0], b[1], b[2], zero, zero, zero, [], Fraction(0)) for b in box[:2]]
            for k in range(6):
                rr, ri = n[10 + 8 * k], n[11 + 8 * k]
                X[2 + k] = Second(pair(box[2 + k][0]), pair(box[2 + k][1]), pair(box[2 + k][2]), 0, 0, 0,
                                  [mp.mpc(0)] * (2 * k) + [mp.mpc(number(rr), 0), mp.mpc(0, number(ri))], 0)
                L.append(box[2 + k][:3] + (zero, zero, zero, [zero] * (2 * k) + [(rr, Fraction(0)), (Fraction(0), ri)], Fraction(0)))
            body = {"R": [text2(b) for b in L]}
    for name in body:
        L = body[name]
        body[name] = "\n  { H0 := %s, H1 := %s,\n    r2 := %s,\n    r3 := %s,\n%s }" % (q_text(n[0]), q_text(n[1]), L[0], L[1], ",\n".join(["    %s := %s" % x for x in zip(NAMES, L[2:])]))
    if huge:
        ie = X[3].inv()
        X = X[:3] + [ie, X[4].mul(ie)] + X[5:7] + [X[7].mul(ie)]
    st, heights, a3 = state(Form, kind, *X) if kind else state0(*X)
    SYSTEM, SIDE, THIRD, FOURTH, FIFTH, ATOMS = EXACT if kind else PLAIN
    stL, yL = [write(a) for a in st], [write(a) for a in heights]
    S, H, a3L = [read(a) for a in stL], [read(a) for a in yL], write(a3)
    A3, none = read(a3L), Form(0)
    X1 = S + [none] * 12 + H
    NL = [[write(value(SYSTEM[j][k], X1, Form)) for k in range(5)] for j in range(5)]
    N = [[read(t) for t in r] for r in NL]
    bL = [write(value(t, X1, Form)) for t in SIDE]
    Y0 = mp.inverse(mp.matrix([[t.c for t in r] for r in N]))
    pw = weights(norm_of_rest([[Form(Y0[i, j]) for j in range(5)] for i in range(5)], N, Form))
    P = [Form(number(x)) for x in pw]
    M = [[N[j][k].mul(P[k]) for k in range(5)] for j in range(5)]
    row = lambda L: "![%s]" % ", ".join(L)  # noqa: E731
    table = lambda L, t: "\n  ![%s]" % ",\n    ".join([row([t(x) for x in r]) for r in L])  # noqa: E731
    column = lambda L: "\n  [%s]" % ",\n   ".join([text(x) for x in L])  # noqa: E731
    if order == 1:
        five = lambda L: " " + row([text1(x) for x in L])  # noqa: E731
        I = mp.inverse(mp.matrix([[t.c for t in r] for r in M]))
        Y = [[on_grid(I[i, k]) for k in range(5)] for i in range(5)]
        body["Y"] = table(Y, c_text)
        K = Solver1(M, Y)
    else:
        five = lambda L: " ![%s]" % ",\n    ".join([text2(x) for x in L])  # noqa: E731
        if kind == 3:
            ML = [[written2(t) for t in r] for r in M]
            M = [[read2(t) for t in r] for r in ML]
            body["MAL"] = table(ML, text2)
        Y = near_inverse(M)
        body["Y"] = table(Y, text2)
        K = Solver2(M, Y, kind == 3)
    body.update(stL=column(stL), yL=column(yL), NL=table(NL, text), bL=five(bL), pw=" " + row([q_text(x) for x in pw]), a3L=" " + text(a3L))
    v1, x1 = K.solve([read(t) for t in bL])
    s1 = [write(t) for t in x1]
    v2, x2 = K.solve([Form(1 if j == 4 else 0) for j in range(5)])
    s2 = [write(t) for t in x2]
    bL3 = [write(value(t, X1, Form)) for t in THIRD]
    bL4 = [write(value(t, X1, Form)) for t in FOURTH]
    v3, x3 = K.solve([read(t) for t in bL3])
    v4, x4 = K.solve([read(t) for t in bL4])
    s3, s4 = [write(t) for t in x3], [write(t) for t in x4]
    v = [P[k].mul(read(s1[k])) for k in range(5)]
    xL = [write(t) for t in (v[0].neg(), v[1].add(v[2]).neg(), v[2].neg(), v[3].add(v[4]).neg(), v[4].neg(), v[1].neg(), v[3].neg())]
    x = [read(t) for t in xL]
    bL5 = [write(value(t, S + [A3] + x + [none] * 4 + H, Form)) for t in FIFTH]
    v5, x5 = K.solve([read(t) for t in bL5])
    s5 = [write(t) for t in x5]
    gL = [write(P[0].mul(read(s[0]))) for s in (s2, s3, s4, s5)]
    X2 = S + [A3] + x + [read(t) for t in gL] + H
    at = [value(t, X2, Form) for t in ATOMS]
    atL = [written1(a if order == 1 else a.first()) for a in at]
    for i, (vt, s) in enumerate(((v1, s1), (v2, s2), (v3, s3), (v4, s4), (v5, s5)), 1):
        body["s%d" % i] = five(s)
        if order == 1:
            for part, w in zip(("vc", "v0", "v1"), vt):
                body["%s%d" % (part, i)] = " " + row([c_text(z) for z in w])
        else:
            body["vt%d" % i] = five([tuple(t) + ([], Fraction(0)) for t in vt])
    body.update(bL3=five(bL3), bL4=five(bL4), bL5=five(bL5), xL=column(xL), gL=column(gL), atL="\n  ![%s]" % ",\n    ".join([text1(t) for t in atL]))
    if kind == 3:
        body["gK"] = " " + q_text(K.gK)
        body["mK"] = " " + row([q_text(x) for x in K.mK])
    body["norm"] = "%.4f" % float(K.g)
    return body, atL, (n[0], n[1])


# ---------- products of the numbers `atL` ----------

def up40(x):
    return Fraction(int(mp.ceil(x * 2 ** 40)), 2 ** 40)


def products(atL, h, digits):
    """four products of the last numbers and the fourth power of an inverse"""
    mp.mp.dps = digits
    First.H0, First.H1 = number(h[0]), number(h[1])
    a, b, c = read1(atL[9]), read1(atL[10]), read1(atL[11])
    i = c.inv()
    i4 = i.mul(i).mul(i.mul(i))
    pL = [written1(t) for t in (b.mul(b).mul(b).mul(i4), a.mul(b).mul(b).mul(i4), a.mul(a).mul(b).mul(i4), a.mul(a).mul(a).mul(i4))]
    hp = []
    for L in pL:
        t = read1(L)
        hp.append(up40((t.span() + t.r + above(t.c)) * (1 + mp.mpf("1e-6")) + mp.mpf(10) ** -40))
    return {"pL": " ![%s]" % ", ".join([text1(t) for t in pL]), "hpL": " ![%s]" % ", ".join([q_text(x) for x in hp]), "i4L": " " + text1(written1(i4))}


# ---------- the same products without floating point numbers ----------

def exact_above(a):
    x, y = max(abs(a[0]), abs(a[1])), min(abs(a[0]), abs(a[1]))
    if x == 0:
        return Fraction(0)
    u = x + y * y / (2 * x)
    return (u + (a[0] * a[0] + a[1] * a[1]) / u) / 2


def times(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def plus(a, b):
    return (a[0] + b[0], a[1] + b[1])


def minus(a, b):
    return (a[0] - b[0], a[1] - b[1])


def down(x, g):
    return Fraction((x.numerator * 2 ** g) // x.denominator, 2 ** g)


def up(x, g):
    return Fraction(-((-x.numerator * 2 ** g) // x.denominator), 2 ** g)


def up_bits(x, bits=64):
    """rounded up to some 64 binary digits"""
    if x <= 0:
        return Fraction(0)
    g = bits - (x.numerator.bit_length() - x.denominator.bit_length())
    if g >= 0:
        return up(x, g)
    s = 2 ** (-g)
    return Fraction(-((-x.numerator) // (x.denominator * s)) * s)


def exact_products(atL, h):
    """four products of the numbers `atL`, and bounds for the moduli of all sixteen"""
    H0, H1 = h
    spread = lambda a: exact_above(a[1]) * H0 + exact_above(a[2]) * H1  # noqa: E731
    size = lambda a: exact_above(a[0]) + spread(a) + a[3]  # noqa: E731
    pL = []
    for i, j in ((9, 7), (9, 8), (10, 7), (10, 8)):
        a, b = atL[i], atL[j]
        c, l0, l1 = times(a[0], b[0]), plus(times(a[0], b[1]), times(b[0], a[1])), plus(times(a[0], b[2]), times(b[0], a[2]))
        sa, sb = spread(a), spread(b)
        r = sa * sb + a[3] * (exact_above(b[0]) + sb) + b[3] * (exact_above(a[0]) + sa) + a[3] * b[3]
        p = [(down(z[0], SLACK), down(z[1], SLACK)) for z in (c, l0, l1)]
        r = up(r, SLACK) + Fraction(2, 2 ** SLACK) * (1 + H0 + H1)
        w = [(Fraction(round(z[0] * GRID), GRID), Fraction(round(z[1] * GRID), GRID)) for z in p]
        pL.append((w[0], w[1], w[2], up_bits(exact_above(minus(p[0], w[0])) + exact_above(minus(p[1], w[1])) * H0 + exact_above(minus(p[2], w[2])) * H1 + r)))
    row = lambda L: " ![%s]" % ", ".join(L)  # noqa: E731
    return {"pL": row([text1(p) for p in pL]), "haL": row([q_text(up_bits(size(a))) for a in atL]), "hpL": row([q_text(up_bits(size(p))) for p in pL])}
