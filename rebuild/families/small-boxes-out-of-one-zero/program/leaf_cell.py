"""All numbers of one small box of a packed cell, out of the box, one zero, two radii and seven scales.

Over a cell of parameters (x2, x3) every zero of the equations of a central configuration of four bodies is followed by itself.
A small box holds 455 whole numbers, all but the last scaled by 2^80: the box, a polynomial of order 3 for the zero, an approximate
inverse of the derivative that is linear in the box, two radii with seven scales, and the number of the test that Lean uses to
exclude the zero. Lean tests these numbers exactly; how they were found is of no account for the proof. The table keeps of a small
box only the box, the zero at its centre, the radii, the scales and the number of the test. The rest is made here.

Polynomials of order 3 in the two variables u, v of the box are lists of their coefficients for 1, u, v, u^2, u v, v^2, u^3, u^2 v, u v^2, v^3;
shorter lists stop at order 1 (three coefficients) or 2 (six)."""
import math

import steps

SC = 1 << 80


def scaled(x):
    """a double times 2^80, rounded to a whole number"""
    if x == 0.0:
        return 0
    m, e = math.frexp(x)
    k, s = int(m * 9007199254740992.0), e + 27
    return k << s if s >= 0 else (k + (1 << (-s - 1))) >> -s


def add(a, b): return [x + y for x, y in zip(a, b)]


def sub(a, b): return [x - y for x, y in zip(a, b)]


def neg(a): return [-x for x in a]


def scale(r, a): return [r * x for x in a]


def turn(a): return [complex(-x.imag, x.real) for x in a]          # times the imaginary unit


def mul(a, b):
    if len(a) == 3:
        (a0, a1, a2), (b0, b1, b2) = a, b
        return [a0 * b0, a0 * b1 + a1 * b0, a0 * b2 + a2 * b0]
    if len(a) == 6:
        (a0, a1, a2, a3, a4, a5), (b0, b1, b2, b3, b4, b5) = a, b
        return [a0 * b0, a0 * b1 + a1 * b0, a0 * b2 + a2 * b0, a0 * b3 + a1 * b1 + a3 * b0, a0 * b4 + a1 * b2 + a2 * b1 + a4 * b0, a0 * b5 + a2 * b2 + a5 * b0]
    (a0, a1, a2, a3, a4, a5, a6, a7, a8, a9), (b0, b1, b2, b3, b4, b5, b6, b7, b8, b9) = a, b
    return [a0 * b0,
            a0 * b1 + a1 * b0,
            a0 * b2 + a2 * b0,
            a0 * b3 + a1 * b1 + a3 * b0,
            a0 * b4 + a1 * b2 + a2 * b1 + a4 * b0,
            a0 * b5 + a2 * b2 + a5 * b0,
            a0 * b6 + a1 * b3 + a3 * b1 + a6 * b0,
            a0 * b7 + a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1 + a7 * b0,
            a0 * b8 + a1 * b5 + a2 * b4 + a4 * b2 + a5 * b1 + a8 * b0,
            a0 * b9 + a2 * b5 + a5 * b2 + a9 * b0]


def number(c, n):
    """the constant c as a polynomial with n coefficients"""
    return [c] + [0j] * (n - 1)


def cube(a):
    s = mul(a, a)
    return s, mul(s, a)


def equations(z, x2, x3):
    """the seven equations on polynomials"""
    W2, W3, v02, v12, v03, v13, v23 = z
    n = len(x2)
    I, J, FOUR, ONE = number(1j, n), number(-1j, n), number(4.0, n), number(1.0, n)
    (q02, a), (q12, b), (q03, c), (q13, d), (q23, e) = (cube(v) for v in (v02, v12, v03, v13, v23))
    F0 = add(mul(q02, mul(sub(I, x2), sub(I, W2))), FOUR)
    F1 = add(mul(q12, mul(sub(J, x2), sub(J, W2))), FOUR)
    F2 = add(mul(q03, mul(sub(I, x3), sub(I, W3))), FOUR)
    F3 = add(mul(q13, mul(sub(J, x3), sub(J, W3))), FOUR)
    F4 = add(mul(q23, mul(sub(x2, x3), sub(W2, W3))), FOUR)
    A = add(sub(sub(W2, W3), x2), x3)
    iB = turn(sub(mul(x3, W2), mul(x2, W3)))
    d0, d1 = scale(0.5, sub(A, iB)), scale(0.5, add(A, iB))
    N = sub(mul(d1, a), mul(d0, b))
    F5 = sub(mul(d1, sub(a, c)), mul(d0, sub(b, d)))
    F6 = sub(mul(iB, sub(mul(a, d), e)), mul(N, sub(sub(add(a, d), e), ONE)))
    return [F0, F1, F2, F3, F4, F5, F6]


def at_point(z, x2, x3, m=steps.plain):
    """the seven equations and their derivative at a point; m: the form of the products (steps.fused where numpy worked on arrays)"""
    W2, W3, v02, v12, v03, v13, v23 = z
    Ix2, mIx2 = 1j - x2, -1j - x2
    Ix3, mIx3 = 1j - x3, -1j - x3
    x23 = x2 - x3
    L02, L12 = m(Ix2, 1j - W2), m(mIx2, -1j - W2)
    L03, L13 = m(Ix3, 1j - W3), m(mIx3, -1j - W3)
    L23 = x23 * (W2 - W3)
    q02, q12, q03, q13, q23 = m(v02, v02), m(v12, v12), m(v03, v03), m(v13, v13), m(v23, v23)
    a, b, c, d, e = m(q02, v02), m(q12, v12), m(q03, v03), m(q13, v13), m(q23, v23)
    A = W2 - W3 - x2 + x3
    iB = 1j * (x3 * W2 - x2 * W3)
    d0, d1 = 0.5 * (A - iB), 0.5 * (A + iB)
    N = m(d1, a) - m(d0, b)
    S = a + d - e - 1.0
    adme = m(a, d) - e
    F = [m(q02, L02) + 4.0, m(q12, L12) + 4.0, m(q03, L03) + 4.0, m(q13, L13) + 4.0, m(q23, L23) + 4.0,
         m(d1, a - c) - m(d0, b - d), m(iB, adme) - m(N, S)]
    dd02, dd03 = 0.5 * (1.0 - 1j * x3), 0.5 * (1j * x2 - 1.0)
    dd12, dd13 = 0.5 * (1.0 + 1j * x3), 0.5 * (-1.0 - 1j * x2)
    dN2, dN3 = m(dd12, a) - m(dd02, b), m(dd13, a) - m(dd03, b)
    J = [[0j] * 7 for _ in range(7)]
    J[0][0], J[0][2] = m(-q02, Ix2), m(2.0 * v02, L02)
    J[1][0], J[1][3] = m(-q12, mIx2), m(2.0 * v12, L12)
    J[2][1], J[2][4] = m(-q03, Ix3), m(2.0 * v03, L03)
    J[3][1], J[3][5] = m(-q13, mIx3), m(2.0 * v13, L13)
    j = q23 * x23
    J[4][0], J[4][1], J[4][6] = j, -j, m(2.0 * v23, L23)
    J[5][0] = m(dd12, a - c) - m(dd02, b - d)
    J[5][1] = m(dd13, a - c) - m(dd03, b - d)
    J[5][2], J[5][3] = m(d1 * 3.0, q02), m(-d0 * 3.0, q12)
    J[5][4], J[5][5] = m(-d1 * 3.0, q03), m(d0 * 3.0, q13)
    J[6][0] = m(1j * x3, adme) - m(dN2, S)
    J[6][1] = m(-1j * x2, adme) - m(dN3, S)
    J[6][2] = m((m(iB, d) - m(d1, S) - N) * 3.0, q02)
    J[6][3] = m(m(d0, S) * 3.0, q12)
    J[6][5] = m((m(iB, a) - N) * 3.0, q13)
    J[6][6] = m((N - iB) * 3.0, q23)
    return F, J


def slopes(z, x2, x3):
    """the derivative of the seven equations over the box: the parts linear in u and in v"""
    W2, W3, v02, v12, v03, v13, v23 = (p[:3] for p in z)
    x2, x3 = x2[:3], x3[:3]
    I, J, ONE = number(1j, 3), number(-1j, 3), number(1.0, 3)
    Ix2, mIx2, Ix3, mIx3, x23 = sub(I, x2), sub(J, x2), sub(I, x3), sub(J, x3), sub(x2, x3)
    L02, L12 = mul(Ix2, sub(I, W2)), mul(mIx2, sub(J, W2))
    L03, L13 = mul(Ix3, sub(I, W3)), mul(mIx3, sub(J, W3))
    L23 = mul(x23, sub(W2, W3))
    (q02, a), (q12, b), (q03, c), (q13, d), (q23, e) = (cube(v) for v in (v02, v12, v03, v13, v23))
    A = add(sub(sub(W2, W3), x2), x3)
    iB = turn(sub(mul(x3, W2), mul(x2, W3)))
    d0, d1 = scale(0.5, sub(A, iB)), scale(0.5, add(A, iB))
    N = sub(mul(d1, a), mul(d0, b))
    S = sub(sub(add(a, d), e), ONE)
    adme = sub(mul(a, d), e)
    ix2, ix3 = turn(x2), turn(x3)
    dd12, dd02 = scale(0.5, add(ONE, ix3)), scale(0.5, sub(ONE, ix3))
    dd13, dd03 = scale(0.5, sub(neg(ONE), ix2)), scale(0.5, add(neg(ONE), ix2))
    dN2, dN3 = sub(mul(dd12, a), mul(dd02, b)), sub(mul(dd13, a), mul(dd03, b))
    t02, t12, t03, t13, t23 = (scale(3.0, q) for q in (q02, q12, q03, q13, q23))
    j = mul(q23, x23)
    O = [0j] * 3
    M = [[neg(mul(q02, Ix2)), O, mul(scale(2.0, v02), L02), O, O, O, O],
         [neg(mul(q12, mIx2)), O, O, mul(scale(2.0, v12), L12), O, O, O],
         [O, neg(mul(q03, Ix3)), O, O, mul(scale(2.0, v03), L03), O, O],
         [O, neg(mul(q13, mIx3)), O, O, O, mul(scale(2.0, v13), L13), O],
         [j, neg(j), O, O, O, O, mul(scale(2.0, v23), L23)],
         [sub(mul(dd12, sub(a, c)), mul(dd02, sub(b, d))), sub(mul(dd13, sub(a, c)), mul(dd03, sub(b, d))),
          mul(d1, t02), neg(mul(d0, t12)), neg(mul(d1, t03)), mul(d0, t13), O],
         [sub(mul(ix3, adme), mul(dN2, S)), sub(mul(neg(ix2), adme), mul(dN3, S)),
          mul(sub(sub(mul(iB, d), mul(d1, S)), N), t02), mul(mul(d0, S), t12), O, mul(sub(mul(iB, a), N), t13), mul(sub(N, iB), t23)]]
    return [[p[1] for p in r] for r in M], [[p[2] for p in r] for r in M]


ORDERS = ((3, (1, 2)), (6, (3, 4, 5)), (10, (6, 7, 8, 9)))        # length of the lists, and the coefficients that are new


def over_box(x2c, hw2, x3c, hw3, n=10):
    """the two parameters as polynomials"""
    return [complex(x2c), complex(hw2)] + [0j] * (n - 2), [complex(x3c), 0j, complex(hw3)] + [0j] * (n - 3)


def follow(eqs, zm, Y0, x2, x3, sky):
    """the polynomials of order 3 of the zero over the box, order by order: z := z - Y0 F(z)"""
    z = [[c] for c in zm]
    for n, new in ORDERS:
        z = [p + [0j] * (n - len(p)) for p in z]
        F = eqs(z, x2[:n], x3[:n])
        for m in new:
            for p, c in zip(z, steps.times(Y0, [f[m] for f in F], sky)):
                p[m] = -c
    return z


def linear_inverse(Y0, J1, J2, sky):
    """the parts of the approximate inverse that are linear in u and in v: - Y0 J Y0"""
    return [steps.minus(steps.product(steps.product(Y0, J, sky), Y0, sky)) for J in (J1, J2)]


def written(box, z, Y0, Y1, Y2):
    """box, polynomials (each with an error of 0) and inverse as whole numbers"""
    f = list(box)
    for p in z:
        for c in p:
            f += scaled(c.real), scaled(c.imag)
        f.append(0)
    for r in zip(Y0, Y1, Y2):
        for t in zip(*r):
            for c in t:
                f += scaled(c.real), scaled(c.imag)
    return f


def leaf(zm, box, rcert, rtube, sc, test, sky):
    """The 455 whole numbers. zm: the seven complex numbers of the zero at the centre; box = (centre and half width in x2, in x3), times 2^80."""
    x2c, hw2, x3c, hw3 = (v / SC for v in box)
    Y0 = steps.inverse(at_point(zm, x2c, x3c)[1], sky)
    x2, x3 = over_box(x2c, hw2, x3c, hw3)
    z = follow(equations, zm, Y0, x2, x3, sky)
    return written(box, z, Y0, *linear_inverse(Y0, *slopes(z, x2, x3), sky)) + [rcert, rtube] + list(sc) + [test]
