"""The first singular curve (u2 = -1, Tau = 0, A = As(s) with (m2 - m1)^2 (m1 + m2) = m3^3): the types of solutions of the equations near
it and the programs that belong to them.

Charts, at a point (s, sigma, gamma):   Tp: Tau = sigma^2, A = As + sigma^2 gamma;   Tm: Tau = -sigma^2, A = As + sigma^2 gamma;
Ap: A = As + sigma^2, Tau = sigma^2 gamma;   Am: A = As - sigma^2, Tau = sigma^2 gamma.
Parameters: 0 s, 1 sigma, 2 gamma, 3 As (a polynomial in s with a radius), 4 w with u2 = -1 + sigma^2 w, 5 u3 (types v0 .. v5) or V with
u3 = -i u2 + s^2 V (types v4cp, v4cm); for the equations also 6 .. 10 the scales of the rows and 11 .. 15 those of the unknowns.
Unknowns: x, y, c12, c13, c23, each divided by the power of sigma in EXPONENTS; for v2 and v3 x = +-1 + sigma^2 X."""
from fractions import Fraction

import numpy as np

import engine as E
from engine import ONE
from nodes import Builder

NAME = 'first'
CHARTS = ('Tp', 'Tm', 'Ap', 'Am')
KINDS = ('v0', 'v1', 'v2', 'v3', 'v4', 'v5', 'v4cp', 'v4cm')
EXPONENTS = {'v0': (0, 0, -1, 0, -1), 'v1': (0, 0, -1, -1, 0), 'v2': (0, 0, -2, 0, 0), 'v3': (0, 0, -2, 0, 0), 'v4': (-3, -3, -1, 0, -3), 'v5': (3, 0, 2, 0, 3)}
SHIFT, SHIFTED = {'v2': 1, 'v3': -1}, 0
ESCAPE = {'v4cp': 1, 'v4cm': -1}
MAIN_ESCAPE = 'v4'
FIRST_QUOTIENT = ('v5',)          # types that try the tests with N first
WEIGHTED = {'v0': 3, 'v1': 3}     # types with a weighted test, and its weight


def allowed(vn, test):
    return vn not in SHIFT or not test.startswith('Khigh')


# ---- the curve: As(s) as a polynomial of degree 4 in z_1 (s = c + r z_1) with whole coefficients in units of 2^-60, and a radius
PLACES = [Fraction(k, 4096) for k in (3896, 2408, 0, -2408, -3896)]


def _g(s, a):
    m1, m2, m3 = s * s, (1 - s * s) * (1 + s * s * a) / 2, (1 - s * s) * (1 - s * s * a) / 2
    return (m2 - m1) ** 2 * (m1 + m2) - m3 ** 3


def _point(s):
    a, h = Fraction(1, 3), Fraction(1, 1 << 60)
    for _ in range(9):
        a = Fraction(round((a - _g(s, a) / ((_g(s, a + h) - _g(s, a - h)) / (2 * h))) * (1 << 200)), 1 << 200)
    return a


def _times(a, b):
    r = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r


def _plus(*lists):
    r = [Fraction(0)] * max(map(len, lists))
    for a in lists:
        for i, x in enumerate(a):
            r[i] += x
    return r


def _by(c, a):
    return [Fraction(c) * x for x in a]


def line(c, r):
    """coefficients of p and the least radius 2^k with G(s, p - radius) < 0 < G(s, p + radius) for |z_1| <= 1, decided exactly: the constant
    term against the sum of the others"""
    rows = [[x ** j for j in range(5)] + [_point(c + r * x)] for x in PLACES]
    for i in range(5):
        p = next(k for k in range(i, 5) if rows[k][i] != 0)
        rows[i], rows[p] = rows[p], rows[i]
        rows[i] = [v / rows[i][i] for v in rows[i]]
        for k in range(5):
            if k != i:
                f = rows[k][i]
                rows[k] = [a - f * b for a, b in zip(rows[k], rows[i])]
    whole = [round(row[5] * ONE) for row in rows]

    def g(p):
        m1 = _times([c, r], [c, r])
        o, e = _plus([Fraction(1)], _by(-1, m1)), _times(m1, p)
        m2, m3 = (_by(Fraction(1, 2), _times(o, _plus([Fraction(1)], _by(sign, e)))) for sign in (1, -1))
        d = _plus(m2, _by(-1, m1))
        return _plus(_times(_times(d, d), _plus(m1, m2)), _by(-1, _times(m3, _times(m3, m3))))

    p = [Fraction(v, ONE) for v in whole]
    for k in range(8, 44):
        radius = 1 << k
        low, high = (g(_plus(p, [Fraction(sign * radius, ONE)])) for sign in (-1, 1))
        if low[0] + sum(abs(v) for v in low[1:]) < 0 < high[0] - sum(abs(v) for v in high[1:]):
            return whole, radius
    raise ArithmeticError('no enclosure of the curve')


def base(c, box, pins, moving, at, root):
    """the parameters that all types share: here As, as a polynomial with its radius"""
    whole, radius = box.line = line(box.numbers[0], box.numbers[1])
    first = [0] * E.NK
    for i, v in enumerate(whole):
        first[E.MONOMIALS.index((i, 0, 0))] = v
    from tubes import STEPS, T
    p = [v / float(ONE) for v in whole]
    path = np.stack([np.stack([sum(a * (s * T[0]) ** i for i, a in enumerate(p)) + 0j]) for s in STEPS])
    return pins + [E.wider(E.model(first), radius)], np.concatenate([moving, path], 1), at + [np.array([complex(p[0])])]


# ---- the programs
def quotient(chart, vn, cexp, eps, kre, k5=0, k6=0):
    """outputs: 0 N, 1 L (both times 2^kre), 2 N - 8 eps L, 3 and 4 the guards x and y, 5 N5 (times 2^k5), 6 U2 U3 A1 (times 2^k6)"""
    b = Builder(5)
    mul, add, sub = b.mul, b.add, b.sub

    def cst(e):
        return b.cst(1 << (60 + e), 0)

    def cub(c):
        return mul(mul(c, c), c)

    s, g, ga, As, w, u3 = (b.pv(i) for i in range(6))
    if vn in ESCAPE:
        V = u3
        X, Y, C12, C13, C = (mul(cst(cexp[j]), b.fv(j)) for j in range(5))
        one, half = b.one(), b.cst(1 << 59, 0)
        g2 = mul(g, g)
        g3 = mul(g2, g)
        g6 = mul(g3, g3)
        m1 = mul(s, s)
        dA = {'Tp': mul(g2, ga), 'Tm': mul(g2, ga), 'Ap': g2, 'Am': b.neg(g2)}[chart]
        A = add(As, dA)
        o = sub(one, m1)
        e = mul(m1, A)
        m2, m3 = mul(half, mul(o, add(one, e))), mul(half, mul(o, sub(one, e)))
        u2 = sub(mul(g2, w), one)
        W = mul(w, sub(mul(g2, w), b.smul(2, one)))
        U2 = add(one, mul(g2, W))
        iu2 = mul(b.cst(0, ONE), u2)
        u3 = sub(mul(m1, V), iu2)
        U3 = mul(u3, u3)
        q = mul(V, sub(mul(m1, V), b.smul(2, iu2)))      # (U2 + U3) / s^2
        U22, U32 = mul(U2, U2), mul(U3, U3)
        yy = add(X, mul(m1, Y))
        x2, y2 = mul(X, X), mul(yy, yy)
        num = add(add(mul(g3, m1), mul(mul(mul(half, o), add(q, mul(A, sub(U2, U3)))), X)), mul(m3, mul(U3, Y)))
        N = mul(num, mul(mul(U2, U3), mul(x2, y2)))
        s4 = mul(m1, m1)
        t1 = mul(mul(m2, cub(C12)), mul(sub(mul(mul(g6, s4), U22), x2), mul(U3, y2)))
        t2 = mul(mul(m3, cub(C13)), mul(sub(mul(mul(g6, s4), U32), y2), mul(U2, x2)))
        L = add(t1, mul(g3, t2))
        hx = mul(half, X)
        c23 = add(mul(m1, C), hx) if ESCAPE[vn] > 0 else sub(mul(m1, C), hx)
        s6 = mul(s4, m1)
        g8, g9 = mul(g6, g2), mul(g6, g3)
        N5 = b.neg(add(mul(mul(cub(C12), U32), mul(mul(mul(g8, s6), W), add(mul(m1, U2), m2))),
                       mul(mul(m3, mul(U2, U3)), add(mul(mul(g9, s6), mul(cub(C13), sub(U3, one))), mul(cub(c23), sub(U2, U3))))))
        A1 = mul(U3, sub(mul(g9, s6), mul(x2, X)))
        gx, gy = X, yy
    else:
        X, Y, C12, C13, C23 = (mul(cst(cexp[j]), b.fv(j)) for j in range(5))
        one, half = b.one(), b.cst(1 << 59, 0)
        g2 = mul(g, g)
        g3, g4 = mul(g2, g), mul(g2, g2)
        m1 = mul(s, s)
        dA = {'Tp': mul(g2, ga), 'Tm': mul(g2, ga), 'Ap': g2, 'Am': b.neg(g2)}[chart]
        A = add(As, dA)
        o = sub(one, m1)
        e = mul(m1, A)
        m2, m3 = mul(half, mul(o, add(one, e))), mul(half, mul(o, sub(one, e)))
        W = mul(w, sub(mul(g2, w), b.smul(2, one)))
        U2, U3 = add(one, mul(g2, W)), mul(u3, u3)
        U22, U32 = mul(U2, U2), mul(U3, U3)
        if vn in ('v0', 'v1'):
            x, y = X, Y
            num = add(add(m1, mul(m2, mul(U2, x))), mul(m3, mul(U3, y)))
            x2, y2 = mul(x, x), mul(y, y)
            N = mul(mul(g3, num), mul(mul(U2, U3), mul(x2, y2)))
            t1 = mul(mul(m2, cub(C12)), mul(sub(U22, x2), mul(U3, y2)))
            t2 = mul(mul(m3, cub(C13)), mul(sub(U32, y2), mul(U2, x2)))
            L = add(t1, mul(g3, t2))
            if vn == 'v1':      # t1 + t2 is small of order s^2 on the solutions; one of the equations gives (m1 U2 + m2) L without this cancellation
                Dn = add(mul(m1, U2), m2)
                N = mul(Dn, N)
                L = mul(mul(m3, U2), sub(mul(mul(m1, U2), mul(cub(C13), mul(x2, sub(U32, y2)))), mul(g3, mul(m2, mul(cub(C23), sub(mul(U22, y2), mul(U32, x2)))))))
            gx, gy = x, y
            in5 = add(mul(g3, mul(cub(C13), sub(U3, one))), mul(cub(C23), sub(U2, U3))) if vn == 'v0' else add(mul(cub(C13), sub(U3, one)), mul(g3, mul(cub(C23), sub(U2, U3))))
            N5 = b.neg(add(mul(mul(cub(C12), U32), mul(mul(g2, W), add(mul(m1, U2), m2))), mul(mul(m3, mul(U2, U3)), in5)))
            A1 = mul(U3, sub(one, mul(x2, x)))
        elif vn in SHIFT:
            x, y = add(b.cst(SHIFT[vn] * ONE, 0), mul(g2, X)), Y
            num = add(add(m1, mul(m2, mul(U2, x))), mul(m3, mul(U3, y)))
            x2, y2 = mul(x, x), mul(y, y)
            Dn = add(mul(m1, U2), m2)
            N = mul(mul(Dn, num), mul(mul(U2, U3), mul(x2, y2)))
            q1 = mul(mul(m1, U2), mul(cub(C13), mul(x2, sub(U32, y2))))
            q2 = mul(m2, mul(cub(C23), sub(mul(U22, y2), mul(U32, x2))))
            L = mul(mul(m3, U2), sub(q1, q2))
            gx, gy = x, y
            N5 = b.neg(add(mul(mul(cub(C12), U32), mul(W, Dn)), mul(mul(g4, mul(m3, mul(U2, U3))), add(mul(cub(C13), sub(U3, one)), mul(cub(C23), sub(U2, U3))))))
            if vn == 'v2':
                gX = mul(g2, X)
                A1 = b.neg(mul(U3, mul(X, add(b.smul(3, add(one, gX)), mul(gX, gX)))))
            else:
                A1 = mul(U3, sub(one, mul(x2, x)))
        elif vn == 'v4':
            g6 = mul(g3, g3)
            x2, y2 = mul(X, X), mul(Y, Y)
            num = add(add(mul(g3, m1), mul(m2, mul(U2, X))), mul(m3, mul(U3, Y)))
            N = mul(num, mul(mul(U2, U3), mul(x2, y2)))
            t1 = mul(mul(m2, cub(C12)), mul(sub(mul(g6, U22), x2), mul(U3, y2)))
            t2 = mul(mul(m3, cub(C13)), mul(sub(mul(g6, U32), y2), mul(U2, x2)))
            L = add(t1, mul(g3, t2))
            gx, gy = X, Y
            g8, g9 = mul(g6, g2), mul(g6, g3)
            N5 = b.neg(add(mul(mul(cub(C12), U32), mul(mul(g8, W), add(mul(m1, U2), m2))), mul(mul(m3, mul(U2, U3)), add(mul(g9, mul(cub(C13), sub(U3, one))), mul(cub(C23), sub(U2, U3))))))
            A1 = mul(U3, sub(g9, mul(x2, X)))
        else:
            g6 = mul(g3, g3)
            x2, y2 = mul(X, X), mul(Y, Y)
            num = add(add(m1, mul(m2, mul(U2, mul(g3, X)))), mul(m3, mul(U3, Y)))
            N = mul(num, mul(mul(U2, U3), mul(x2, y2)))
            Dn = add(mul(m1, U2), m2)      # as for v1, everything divided by sigma^6
            N = mul(Dn, N)
            L = mul(mul(m3, U2), sub(mul(mul(m1, U2), mul(cub(C13), mul(x2, sub(U32, y2)))), mul(g3, mul(m2, mul(cub(C23), sub(mul(U22, y2), mul(mul(g6, U32), x2)))))))
            gx, gy = X, Y
            g8, g9 = mul(g6, g2), mul(g6, g3)
            N5 = b.neg(add(mul(mul(cub(C12), U32), mul(mul(g8, W), add(mul(m1, U2), m2))), mul(mul(m3, mul(U2, U3)), add(mul(cub(C13), sub(U3, one)), mul(g9, mul(cub(C23), sub(U2, U3)))))))
            A1 = mul(U3, sub(one, mul(g9, mul(x2, X))))
    c = cst(kre)
    N, L = mul(c, N), mul(c, L)
    o = [N, L, sub(N, b.smul(8 * eps, L)), gx, gy, mul(cst(k5), N5), mul(cst(k6), mul(mul(U2, U3), A1))]
    return b.emit(o)


def weighted(chart, vn, cexp, ks):
    """outputs u2, u3, A1, sigma^3 B1, sigma^3 N5, sigma T1, T2, the i-th times 2^ks[i]; T1 = m1 m2 c12 + m1 m3 c13 + m2 m3 c23, T2 = m1 + m2 x + m3 y"""
    b = Builder(5)
    s, g, ga, As, w, u3 = (b.pv(i) for i in range(6))
    mul, add, sub = b.mul, b.add, b.sub
    X, Y, C12, C13, C23 = (mul(b.cst(1 << (60 + cexp[j]), 0), b.fv(j)) for j in range(5))
    one, half = b.one(), b.cst(1 << 59, 0)
    g2 = mul(g, g)
    g3 = mul(g2, g)
    m1 = mul(s, s)
    dA = {'Tp': mul(g2, ga), 'Tm': mul(g2, ga), 'Ap': g2, 'Am': b.neg(g2)}[chart]
    o = sub(one, m1)
    e = mul(m1, add(As, dA))
    m2, m3 = mul(half, mul(o, add(one, e))), mul(half, mul(o, sub(one, e)))
    u2 = sub(mul(g2, w), one)
    W = mul(w, sub(mul(g2, w), b.smul(2, one)))
    U2, U3 = mul(u2, u2), mul(u3, u3)
    U32 = mul(U3, U3)

    def cub(c):
        return mul(mul(c, c), c)

    x3 = cub(X)
    A1 = mul(U3, sub(one, x3))
    k12, k13, k23 = (cub(C12), cub(C13), mul(g3, cub(C23))) if vn == 'v1' else (cub(C12), mul(g3, cub(C13)), cub(C23))
    um1, vm1 = mul(g2, W), sub(U3, one)
    B1 = add(add(mul(mul(k12, mul(U3, um1)), add(mul(m1, U2), mul(m2, x3))), mul(mul(k13, m3), mul(mul(U2, x3), vm1))), mul(mul(k23, m3), mul(U2, sub(U2, U3))))
    N5 = b.neg(add(mul(mul(k12, U32), mul(um1, add(mul(m1, U2), m2))), mul(mul(m3, mul(U2, U3)), add(mul(k13, vm1), mul(k23, sub(U2, U3))))))
    T1 = add(add(mul(mul(m1, m2), C12), mul(mul(m1, m3), C13 if vn == 'v1' else mul(g, C13))), mul(mul(m2, m3), mul(g, C23) if vn == 'v1' else C23))
    T2 = add(add(m1, mul(m2, X)), mul(m3, Y))
    o = [mul(b.cst(1 << (60 + k), 0), v) for k, v in zip(ks, (u2, u3, A1, B1, N5, T1, T2))]
    return b.emit(o)


def coordinate(vn, j, m, cexp, s2f=False):
    """sigma^m times the j-th unknown of the equations (without the blow-up) in terms of the unknowns of the type; s2f: also times s^2"""
    b = Builder(5)
    g = b.pv(1)
    z = b.mul(b.cst(1 << (60 + cexp[j]), 0), b.fv(j))

    def pw(n):
        r = None
        for _ in range(n):
            r = g if r is None else b.mul(r, g)
        return r

    if vn in ESCAPE:
        x = b.mul(b.cst(1 << (60 + cexp[0]), 0), b.fv(0))
        s2 = b.mul(b.pv(0), b.pv(0))
        hx = b.mul(b.cst(1 << 59, 0), x)
        v = {0: x, 1: b.add(x, b.mul(s2, z)), 4: b.add(b.mul(s2, z), hx) if ESCAPE[vn] > 0 else b.sub(b.mul(s2, z), hx)}.get(j)
        if v is None:
            v = b.mul(s2, z)
        e = m + EXPONENTS['v4'][j]
    elif vn in SHIFT and j == SHIFTED:
        v = b.add(b.cst(SHIFT[vn] * ONE, 0), b.mul(pw(2), z))
        e = m
    else:
        v, e = z, m + EXPONENTS[vn][j]
    if s2f and vn not in ESCAPE:
        v = b.mul(b.mul(b.pv(0), b.pv(0)), v)
    p = pw(e)
    o = v if p is None else b.mul(p, v)
    return b.emit([o])
