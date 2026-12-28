"""All numbers of one leaf of a pair tube whose explicit zero is a kite zero, out of its box, one zero, two radii and seven scales.

The same as leaf_pair.py with another explicit zero: W2 = -x2, W3 = -x3 and square roots in place of the collinear formula, and so
with another deflated equation."""
import math

import steps
from leaf_cell import SC, add, at_point, cube, equations, follow, linear_inverse, mul, number, over_box, scale, sub, turn, written
from leaf_pair import c_add, ce, differences, fitted, poly, tm2_absUb, tm2_mul, tm2_sub, tm2_subFromC, tm2_varU, tm2_varV


def last_equation(z, x2, x3):
    """the last equation divided by the kite zero, and its derivative, at a point"""
    W2, W3, v02, v12, v03, v13, v23 = z
    q02, q12, q03, q13, q23 = v02 * v02, v12 * v12, v03 * v03, v13 * v13, v23 * v23
    a, b, d, e = q02 * v02, q12 * v12, q13 * v13, q23 * v23
    s2 = q02 + v02 * v12 + q12
    s3 = q03 + v03 * v13 + q13
    S = a + d - e - 1
    adme = a * d - e
    g = (W2 - W3 - x2 + x3) + 1j * (x3 * W2 - x2 * W3)
    A1g, A2p, A3 = g * s2, g * s3, 1j * (b - d)
    A4p = A1g * S
    A5 = 1j * (adme - b * S)
    op2, op3 = 1 + x2 * x2, 1 + x3 * x3
    num2p, num3p = (v02 + v12) * op2, (v03 + v13) * op3
    den2 = 1j * (q02 + q12) - x2 * (q02 - q12)
    den3 = 1j * (q03 + q13) - x3 * (q03 - q13)
    K2, K3 = x2 * num3p * den2, x3 * num2p * den3
    Yv = A3 * A4p + A1g * A5
    dd23 = den2 * den3
    DD = 2 * K2 * Yv - A2p * A4p * dd23 - 2 * K3 * A2p * A5
    pA1 = 2 * K2 * A5
    pA2 = -A4p * dd23 - 2 * K3 * A5
    pA3 = 2 * K2 * A4p
    pA4 = 2 * K2 * A3 - A2p * dd23
    pA5 = 2 * K2 * A1g - 2 * K3 * A2p
    pN2 = -2 * x3 * den3 * A2p * A5
    pN3 = 2 * x2 * den2 * Yv
    pD2 = 2 * x2 * num3p * Yv - A2p * A4p * den3
    pD3 = -A2p * A4p * den2 - 2 * x3 * num2p * A2p * A5
    Gg = s2 * pA1 + s3 * pA2 + s2 * S * pA4
    Sig2 = g * pA1 + g * S * pA4
    Sig3 = g * pA2
    gs2pA4 = g * s2 * pA4
    Da = gs2pA4 + 1j * (d - b) * pA5
    Db = 1j * pA3 - 1j * S * pA5
    Dd = -1j * pA3 + gs2pA4 + 1j * (a - b) * pA5
    De = -gs2pA4 + 1j * (b - 1) * pA5
    return DD, [Gg * (1 + 1j * x3), -Gg * (1 + 1j * x2),
                Sig2 * (2 * v02 + v12) + Da * 3 * q02 + pN2 * op2 + pD2 * 2 * v02 * (1j - x2),
                Sig2 * (v02 + 2 * v12) + Db * 3 * q12 + pN2 * op2 + pD2 * 2 * v12 * (1j + x2),
                Sig3 * (2 * v03 + v13) + pN3 * op3 + pD3 * 2 * v03 * (1j - x3),
                Sig3 * (v03 + 2 * v13) + Dd * 3 * q13 + pN3 * op3 + pD3 * 2 * v13 * (1j + x3),
                De * 3 * q23]


def deflated_at(z, x2, x3):
    """value and derivative of the deflated system at a point"""
    F, J = at_point(z, x2, x3, steps.fused)
    F[6], J[6] = last_equation(z, x2, x3)
    return F, J


def deflated(z, x2, x3):
    """the deflated system on polynomials"""
    F = equations(z, x2, x3)
    W2, W3, v02, v12, v03, v13, v23 = z
    ONE = number(1.0, len(x2))
    (q02, a), (q12, b), (q13, d), (q23, e), q03 = cube(v02), cube(v12), cube(v13), cube(v23), mul(v03, v03)
    s2 = add(add(q02, mul(v02, v12)), q12)
    s3 = add(add(q03, mul(v03, v13)), q13)
    S = sub(sub(add(a, d), e), ONE)
    adme = sub(mul(a, d), e)
    g = add(add(sub(sub(W2, W3), x2), x3), turn(sub(mul(x3, W2), mul(x2, W3))))
    A1g, A2p, A3 = mul(g, s2), mul(g, s3), turn(sub(b, d))
    A4p = mul(A1g, S)
    A5 = turn(sub(adme, mul(b, S)))
    num2p = mul(add(v02, v12), add(mul(x2, x2), ONE))
    num3p = mul(add(v03, v13), add(mul(x3, x3), ONE))
    den2 = sub(turn(add(q02, q12)), mul(x2, sub(q02, q12)))
    den3 = sub(turn(add(q03, q13)), mul(x3, sub(q03, q13)))
    T1 = mul(mul(mul(x2, num3p), den2), add(mul(A3, A4p), mul(A1g, A5)))
    T2 = mul(mul(A2p, A4p), mul(den2, den3))
    T3 = mul(mul(mul(x3, num2p), den3), mul(A2p, A5))
    F[6] = sub(sub(scale(2.0, T1), T2), scale(2.0, T3))
    return F


# ---------------- The explicit kite zero

def tm2_addC(p, c):
    a = list(p[0]); a[0] = c_add(p[0][0], c); return (a, p[1])


def explicit(eps, x2c_i, hw2_i, x3c_i, hw3_i):
    """Polynomials of order 2 for the five distances of the explicit kite zero, with proved errors."""
    box = x2c_i / SC, hw2_i / SC, x3c_i / SC, hw3_i / SC
    x2T, x3T = tm2_varU(x2c_i, hw2_i), tm2_varV(x3c_i, hw3_i)
    delta = (x3c_i - hw3_i) - (x2c_i + hw2_i)
    out = []
    for j, xT in enumerate((x2T, x3T)):
        P = fitted(lambda *x: complex(eps[j] * (2.0 / math.sqrt(1.0 + x[j] * x[j]))), *box)
        g = tm2_absUb(tm2_addC(tm2_mul(tm2_mul(P, P), tm2_addC(tm2_mul(xT, xT), (SC, 0))), (-4 * SC, 0)))
        out += [(P[0], g + 2), (P[0], g + 2)]
    P = fitted(lambda a, b: complex(eps[2] * 2.0 / (b - a)), *box)
    g = tm2_absUb(tm2_subFromC((2 * eps[2] * SC, 0), tm2_mul(P, tm2_sub(x3T, x2T))))
    out.append((P[0], ce(g * SC, delta) + 2))
    return out


def leaf(zm, eps, box, near, rcert, rtube, sc, sky):
    """The 521 whole numbers of the leaf over box = (centre and half width in x2, in x3), scaled by 2^80; near: 1 if the explicit zero lies inside the tube."""
    x2c, hw2, x3c, hw3 = (v / SC for v in box)
    Y0 = steps.inverse(deflated_at(zm, x2c, x3c)[1], sky)
    x2, x3 = over_box(x2c, hw2, x3c, hw3)
    z = follow(deflated, zm, Y0, x2, x3, sky)
    f = written(box, z, Y0, *linear_inverse(Y0, *differences(deflated_at, z, x2, x3), sky))
    return f + [rcert, rtube] + list(sc) + [6, near] + poly(explicit(eps, *box))
