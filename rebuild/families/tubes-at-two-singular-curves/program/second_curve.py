"""The second singular curve (u3 = 1, u2 near i, (A, Tau) = (As, Ts)(s) near (1/3, 2)): the types of solutions of the equations near it and
the programs that belong to them.

Charts, at a point (s, sigma, gamma):   Tp: Tau = Ts + sigma^2, A = As + sigma^2 gamma;   Tm: Tau = Ts - sigma^2, A = As + sigma^2 gamma;
Ap: A = As + sigma^2, Tau = Ts + sigma^2 gamma;   Am: A = As - sigma^2, Tau = Ts + sigma^2 gamma.
Parameters: 0 s, 1 sigma, 2 gamma, 3 As, 4 Ts, 5 u2 (types w0 .. w5) or V with u2 = i u3 + s^2 V (types w4cp, w4cm), 6 w with
u3 = 1 + sigma^2 w; for the equations also 7 .. 11 the scales of the rows and 12 .. 16 those of the unknowns.
Unknowns: x, y, c12, c13, c23, each divided by the power of sigma in EXPONENTS; for w2 and w3 y = +-1 + sigma^2 Y."""
from engine import ONE
from nodes import Builder

NAME = 'second'
CHARTS = ('Tp', 'Tm', 'Ap', 'Am')
EXPONENTS = {'w0': (0, 0, 0, -1, -1), 'w1': (0, 0, -1, -1, 0), 'w2': (0, 0, 0, -2, 0), 'w3': (0, 0, 0, -2, 0), 'w4': (-3, -3, 0, -1, -3), 'w5': (0, 3, 0, 2, 3)}
SHIFT, SHIFTED = {'w2': 1, 'w3': -1}, 1
ESCAPE = {'w4cp': 1, 'w4cm': -1}
FIRST_QUOTIENT = ('w5',)          # types that try the tests with N first
WEIGHTED = {'w0': 3, 'w1': 3, 'w2': 4, 'w3': 4}      # types with a weighted test, and its weight


def quotient(chart, vn, cexp, eps, kre, k5=0, k6=0):
    """outputs: 0 N, 1 L (both times 2^kre), 2 N - 8 eps L, 3 and 4 the guards x and y, 5 N5 (times 2^k5), 6 U2 U3 A1 (times 2^k6)"""
    b = Builder(5)
    s, g, ga, As, Ts, u2t, w = (b.pv(i) for i in range(7))
    mul, add, sub = b.mul, b.add, b.sub

    def cst(e):
        return b.cst(1 << (60 + e), 0)

    X, Y, C12, C13, C23 = (mul(cst(cexp[j]), b.fv(j)) for j in range(5))
    one, half = b.one(), b.cst(1 << 59, 0)
    g2 = mul(g, g)
    g3, g4 = mul(g2, g), mul(g2, g2)
    g6 = mul(g3, g3)
    m1 = mul(s, s)
    dA = {'Tp': mul(g2, ga), 'Tm': mul(g2, ga), 'Ap': g2, 'Am': b.neg(g2)}[chart]
    A = add(As, dA)
    o = sub(one, m1)
    e = mul(m1, A)
    m2, m3 = mul(half, mul(o, add(one, e))), mul(half, mul(o, sub(one, e)))
    u3 = add(one, mul(g2, w))
    W = mul(w, add(b.smul(2, one), mul(g2, w)))
    U3 = add(one, mul(g2, W))
    esc = vn in ESCAPE
    u2 = add(mul(b.cst(0, ONE), u3), mul(m1, u2t)) if esc else u2t
    U2 = mul(u2, u2)
    U22, U32 = mul(U2, U2), mul(U3, U3)

    def cub(c):
        return mul(mul(c, c), c)

    D2 = mul(sub(U2, one), add(mul(m1, U2), m2))

    def n5(a, b_, c):
        return b.neg(add(mul(mul(cub(C12), U32), mul(a, D2)), mul(mul(m3, mul(U2, U3)), add(mul(cub(C13), b_), c))))

    if vn in ('w0', 'w1'):
        x, y = X, Y
        x2, y2 = mul(x, x), mul(y, y)
        num = add(add(m1, mul(m2, mul(U2, x))), mul(m3, mul(U3, y)))
        N = mul(mul(g3, num), mul(mul(U2, U3), mul(x2, y2)))
        t1 = mul(mul(m2, cub(C12)), mul(sub(U22, x2), mul(U3, y2)))
        t2 = mul(mul(m3, cub(C13)), mul(sub(U32, y2), mul(U2, x2)))
        L = add(mul(g3, t1), t2)
        if vn == 'w1':
            L = b.neg(mul(U2, add(mul(mul(m1, cub(C12)), mul(mul(U3, y2), sub(U22, x2))), mul(g3, mul(mul(m3, cub(C23)), sub(mul(U22, y2), mul(U32, x2)))))))
        gx, gy = x, y
        c = mul(cub(C23), sub(U2, U3))
        N5 = n5(g3, mul(g2, W), c) if vn == 'w0' else n5(one, mul(g2, W), mul(g3, c))
        A1 = mul(U3, sub(one, mul(x2, x)))
    elif vn in ('w2', 'w3'):
        x, y = X, add(b.cst(ONE if vn == 'w2' else -ONE, 0), mul(g2, Y))
        x2, y2 = mul(x, x), mul(y, y)
        num = add(add(m1, mul(m2, mul(U2, x))), mul(m3, mul(U3, y)))
        N = mul(num, mul(mul(U2, U3), mul(x2, y2)))
        q1 = mul(mul(m1, cub(C12)), mul(mul(U3, y2), sub(U22, x2)))
        q2 = mul(mul(m3, cub(C23)), sub(mul(U22, y2), mul(U32, x2)))
        L = b.neg(mul(U2, add(q1, q2)))
        gx, gy = x, y
        N5 = n5(g4, W, mul(g4, mul(cub(C23), sub(U2, U3))))
        A1 = mul(U3, sub(one, mul(x2, x)))
    elif vn == 'w4':
        x2, y2 = mul(X, X), mul(Y, Y)
        num = add(add(mul(g3, m1), mul(m2, mul(U2, X))), mul(m3, mul(U3, Y)))
        N = mul(num, mul(mul(U2, U3), mul(x2, y2)))
        t1 = mul(mul(m2, cub(C12)), mul(sub(mul(g6, U22), x2), mul(U3, y2)))
        t2 = mul(mul(m3, cub(C13)), mul(sub(mul(g6, U32), y2), mul(U2, x2)))
        L = add(mul(g3, t1), t2)
        gx, gy = X, Y
        g9 = mul(g6, g3)
        N5 = n5(g9, mul(mul(g6, g2), W), mul(cub(C23), sub(U2, U3)))
        A1 = mul(U3, sub(g9, mul(x2, X)))
    elif vn == 'w5':
        x2, y2 = mul(X, X), mul(Y, Y)
        num = add(add(m1, mul(m2, mul(U2, X))), mul(m3, mul(U3, mul(g3, Y))))
        N = mul(num, mul(mul(U2, U3), mul(x2, y2)))
        L = b.neg(mul(U2, add(mul(mul(m1, cub(C12)), mul(mul(U3, y2), sub(U22, x2))), mul(g3, mul(mul(m3, cub(C23)), sub(mul(mul(g6, U22), y2), mul(U32, x2)))))))
        gx, gy = X, Y
        N5 = n5(one, mul(mul(g6, g2), W), mul(mul(g6, g3), mul(cub(C23), sub(U2, U3))))
        A1 = mul(U3, sub(one, mul(x2, X)))
    else:
        s4 = mul(m1, m1)
        s6 = mul(s4, m1)
        yy = add(X, mul(m1, Y))
        x2, y2 = mul(X, X), mul(yy, yy)
        q = mul(u2t, add(mul(m1, u2t), mul(b.cst(0, 2 * ONE), u3)))
        num = add(add(mul(g3, m1), mul(mul(mul(half, o), add(q, mul(A, sub(U2, U3)))), X)), mul(m3, mul(U3, Y)))
        N = mul(num, mul(mul(U2, U3), mul(x2, y2)))
        t1 = mul(mul(m2, cub(C12)), mul(sub(mul(mul(g6, s4), U22), x2), mul(U3, y2)))
        t2 = mul(mul(m3, cub(C13)), mul(sub(mul(mul(g6, s4), U32), y2), mul(U2, x2)))
        L = add(mul(g3, t1), t2)
        gx, gy = X, yy
        hx = mul(half, X)
        c23 = add(mul(m1, C23), hx) if ESCAPE[vn] > 0 else sub(mul(m1, C23), hx)
        g9 = mul(g6, g3)
        N5 = n5(mul(g9, s6), mul(mul(mul(g6, g2), s6), W), mul(cub(c23), sub(U2, U3)))
        A1 = mul(U3, sub(mul(g9, s6), mul(x2, X)))
    c = cst(kre)
    N, L = mul(c, N), mul(c, L)
    o = [N, L, sub(N, b.smul(8 * eps, L)), gx, gy, mul(cst(k5), N5), mul(cst(k6), mul(mul(U2, U3), A1))]
    return b.emit(o)


def weighted(chart, vn, cexp, ks):
    """outputs u2, u3, A1, sigma^k B1, sigma^k N5, T1 (times sigma or sigma^2), T2, the i-th times 2^ks[i]; k = 3, for w2 and w3 k = 4;
    T1 = m1 m2 c12 + m1 m3 c13 + m2 m3 c23, T2 = m1 + m2 x + m3 y"""
    b = Builder(5)
    s, g, ga, As, Ts, u2, w = (b.pv(i) for i in range(7))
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
    u3 = add(one, mul(g2, w))
    W = mul(w, add(b.smul(2, one), mul(g2, w)))
    U2, U3 = mul(u2, u2), mul(u3, u3)
    U32 = mul(U3, U3)

    def cub(c):
        return mul(mul(c, c), c)

    x3 = cub(X)
    A1 = mul(U3, sub(one, x3))
    if vn in ('w2', 'w3'):
        g4 = mul(g2, g2)
        y = add(b.cst(ONE if vn == 'w2' else -ONE, 0), mul(g2, Y))
        k12, k13, k23, um1 = mul(g4, cub(C12)), cub(C13), mul(g4, cub(C23)), sub(U2, one)
        B1 = add(add(mul(mul(k12, mul(U3, um1)), add(mul(m1, U2), mul(m2, x3))), mul(mul(k13, m3), mul(mul(U2, x3), W))), mul(mul(k23, m3), mul(U2, sub(U2, U3))))
        N5 = b.neg(add(mul(mul(k12, U32), mul(um1, add(mul(m1, U2), m2))), mul(mul(m3, mul(U2, U3)), add(mul(k13, W), mul(k23, sub(U2, U3))))))
        T1 = add(add(mul(mul(m1, m2), mul(g2, C12)), mul(mul(m1, m3), C13)), mul(mul(m2, m3), mul(g2, C23)))
        T2 = add(add(m1, mul(m2, X)), mul(m3, y))
        o = [mul(b.cst(1 << (60 + k), 0), v) for k, v in zip(ks, (u2, u3, A1, B1, N5, T1, T2))]
        return b.emit(o)
    k12, k13, k23 = (cub(C12), cub(C13), mul(g3, cub(C23))) if vn == 'w1' else (mul(g3, cub(C12)), cub(C13), cub(C23))
    um1, vm1 = sub(U2, one), mul(g2, W)
    B1 = add(add(mul(mul(k12, mul(U3, um1)), add(mul(m1, U2), mul(m2, x3))), mul(mul(k13, m3), mul(mul(U2, x3), vm1))), mul(mul(k23, m3), mul(U2, sub(U2, U3))))
    N5 = b.neg(add(mul(mul(k12, U32), mul(um1, add(mul(m1, U2), m2))), mul(mul(m3, mul(U2, U3)), add(mul(k13, vm1), mul(k23, sub(U2, U3))))))
    T1 = add(add(mul(mul(m1, m2), C12 if vn == 'w1' else mul(g, C12)), mul(mul(m1, m3), C13)), mul(mul(m2, m3), mul(g, C23) if vn == 'w1' else C23))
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
        e = m + EXPONENTS['w4'][j]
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


MAIN_ESCAPE = 'w4'


def allowed(vn, test):
    return True
