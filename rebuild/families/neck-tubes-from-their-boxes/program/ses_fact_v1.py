#!/usr/bin/env python3
"""ses_fact_v1.py: FACTORED rows of the lower-neck chart S in the unknowns of the present kind (NTCHART1.KindsSEV1: root U2, V3; fibre X, Y, C12, C13, C23, Wi; pins e, s = q^4, v),
  U3 = i U2 + G V3, k2 = 1 - e^2 U2^2, k3 = 1 - e^2 U3^2, A6 = e^6 s^3, A4 = e^4 s^3:
  r12 = C12^2 (U2^2 - e^2 s^2 X^2) k2 - U2^2 X^2                     r13 = C13^2 (U3^2 - e^2 s^2 Y^2) k3 - U3^2 Y^2
  r23 = C23^2 (U2^2 - U3^2) (X^2 U3^2 - Y^2 U2^2) - U2^2 U3^2 X^2 Y^2       Gc = U2^2 U3^2 + m2 X^3 U3^2 + m3 Y^3 U2^2
  L1  = U2^2 ( U3^2 (1 - A6 X^3) Wi + m3 ( C23^3 (U2^2 - U3^2) - A4 X^3 C13^3 k3 ) ) - A4 U3^2 C12^3 k2 (U2^2 + m2 X^3)
  L2c = - U2^2 Y^2 L1 + U3^2 Y^2 C12^3 (m2 + A6 U2^2) (U2^4 - s^2 X^2) + m3 U2^2 ( X^2 C13^3 (U3^4 - s^2 Y^2) + C23^3 (U2^4 Y^2 - U3^4 X^2) )
Exclusion in the kind's normal form (values of ses_kill_v1.kill_prog_full): see kill_fact() and check_kill().
  prog_rows() -> (FP, FO);  check(n) -> exact comparison with the kind at n random Gaussian-rational points."""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
for _p in (HERE,):
    if _p not in sys.path:
        sys.path.insert(0, _p)
import short_rows_v1 as SR  # noqa: E402
LN = SR.LN


def rows_of(P):
    B = LN.base_trace(P)
    U2, V3, X, Y, C12, C13, C23, Wi = [LN.fv(P, j) for j in range(8)]
    e2, s2, m2, m3, G = B['e2'], B['s2'], B['m2'], B['m3'], B['G']
    Q, w = LN.u_parts(B, U2)
    Br = B['m3'] * B['Tp'] * V3 + B['Tp'] + U2 * w
    U3 = B['iu'] * U2 + G * V3
    u, t, X2, Y2 = U2 * U2, U3 * U3, X * X, Y * Y
    X3, Y3 = X2 * X, Y2 * Y
    k2, k3 = 1 - e2 * u, 1 - e2 * t
    s2e = e2 * s2
    A4 = B['e'] * G                                     # e^4 s^3 = m1
    A6 = (e2 * B['e']) * G                              # e^6 s^3
    c2, c3, c4 = C12 * C12, C13 * C13, C23 * C23
    Kc2, Kc3, Kc4 = c2 * C12, c3 * C13, c4 * C23
    d = u - t
    uX, tY = u * X2, t * Y2
    r12 = c2 * ((u - s2e * X2) * k2) - uX
    r13 = c3 * ((t - s2e * Y2) * k3) - tY
    r23 = (c4 * d) * (t * X2 - u * Y2) - uX * tY
    Gc = u * t + m2 * (X3 * t) + m3 * (Y3 * u)
    L1 = u * ((t * (1 - A6 * X3)) * Wi + m3 * (Kc4 * d - (A4 * X3) * (Kc3 * k3))) - (A4 * t) * ((Kc2 * k2) * (u + m2 * X3))
    u2, t2 = u * u, t * t
    L2 = (tY * Kc2) * ((m2 + A6 * u) * (u2 - s2 * X2)) + (m3 * u) * ((X2 * Kc3) * (t2 - s2 * Y2) + Kc4 * (u2 * Y2 - t2 * X2)) - (u * Y2) * L1
    return B, [Q, Br, r12, r13, r23, Gc, L1, L2]


def prog_rows():
    P = LN.Prog()
    _, R = rows_of(P)
    nodes, rm = SR.prune(P.nodes, [r.i for r in R])
    return nodes, [rm[r.i] for r in R]


def body():
    FP, FO = prog_rows()
    return SR.link(FP, FO, 8)


def _zq():
    from fractions import Fraction as F

    class Zq:
        def __init__(s, r, i=0):
            s.r, s.i = F(r), F(i)

        def __add__(s, o):
            return Zq(s.r + o.r, s.i + o.i)

        def __sub__(s, o):
            return Zq(s.r - o.r, s.i - o.i)

        def __neg__(s):
            return Zq(-s.r, -s.i)

        def __mul__(s, o):
            return Zq(s.r * o, s.i * o) if isinstance(o, int) else Zq(s.r * o.r - s.i * o.i, s.r * o.i + s.i * o.r)

        def inv(s):
            m = s.r ** 2 + s.i ** 2
            return Zq(s.r / m, -s.i / m)

        def __eq__(s, o):
            return s.r == o.r and s.i == o.i
    return Zq, F


def check(n=4, seed=3):
    import random
    Zq, F = _zq()

    def one(a, b):
        return Zq(F(a, 2 ** 96), F(b, 2 ** 96))
    rng = random.Random(seed)

    def q():
        return F(rng.randint(-30, 30), rng.randint(1, 20))
    FP, FO = prog_rows()
    FU, OU = SR.LSES.prog_U_ses()
    FF, OF = SR.LSES.prog_F_ses('Ses')
    res = []
    for _ in range(n):
        pins = [Zq(q()) for _ in range(3)]
        x = [Zq(q(), q()) for _ in range(8)]
        r = SR.ev(FP, x, pins, one)
        u = SR.ev(FU, x[:2], pins, one)
        f = SR.ev(FF, x[2:], pins + x[:2], one)
        res.append([a == b for a, b in zip([r[k] for k in FO], [u[k] for k in OU] + [f[k] for k in OF])])
    return res, len(FP), len(FU) + len(FF)


