# The sum with a running correction is the method of A. Neumaier (1974) in the order of steps of the function sum() of CPython:
# Copyright (c) 2001-2025 Python Software Foundation, PSF-2.0; the licence text stands in THIRD_PARTY of this release.
"""All numbers of one leaf of a pair tube in swapped coordinates, out of its box, one zero, two radii and seven scales.

As leaf_pair.py, but the ordinary zero is written with s = W3 - x3 and t = (W2 - x2) / s: these stay regular where it runs into
the explicit collinear zero. A box in which the two meet holds seven further polynomials."""
import steps
from fit import SEVEN, solve
from leaf_cell import SC, add, at_point, equations, follow, linear_inverse, mul, over_box, scaled, sub, written
from leaf_pair import collinear, differences, explicit, factors, last_parts, poly


def deflated(z, x2, x3):
    """the system on polynomials: five equations of the distances, then those of the factors P t - Q and R2 t - T2"""
    s, t = z[0], z[1]
    F = equations([add(x2, mul(s, t)), add(x3, s)] + z[2:], x2, x3)
    P, Q, R2, T2 = last_parts(z, x2, x3)
    F[5], F[6] = sub(mul(t, P), Q), sub(mul(t, R2), T2)
    return F


def deflated_at(z, x2, x3):
    """value and derivative of the system at a point"""
    s, t = z[0], z[1]
    F, D = at_point([x2 + s * t, x3 + s] + z[2:], x2, x3, steps.fused)
    J = [[steps.fused(t, r[0]) + r[1], steps.fused(s, r[0])] + r[2:] for r in D]
    v02, v12, v03, v13, v23 = z[2:]
    (al, alb, be, beb), P, Q, R2, T2, dR2, dT2 = factors(z[2:], x2, x3)
    F[5], F[6] = t * P - Q, t * R2 - T2
    a, b, d, e = ((t * x - y) * 3 for x, y in zip(dR2, dT2))
    J[5] = [0j, P, (t * al - be) * 3 * v02 ** 2, (beb - t * alb) * 3 * v12 ** 2, (be - t * al) * 3 * v03 ** 2, (t * alb - beb) * 3 * v13 ** 2, 0j]
    J[6] = [0j, R2, a * v02 ** 2, b * v12 ** 2, 0j, d * v13 ** 2, e * v23 ** 2]
    return F, J


# ---------------- the further polynomials of a box in which the two zeros meet

def careful(L):
    """the sum of real numbers with the lost parts added at the end"""
    s, c = L[0], 0.0
    for x in L[1:]:
        t = s + x
        c += (s - t) + x if abs(s) >= abs(x) else (x - t) + s
        s = t
    return s + c


def value(p, u, v):
    """a polynomial of order 3 with whole coefficients at a point"""
    L = [complex(x, y) / SC * m for (x, y), m in zip(p, (1, u, v, u * u, u * v, v * v, u * u * u, u * u * v, u * v * v, v * v * v))]
    return complex(careful([z.real for z in L]), careful([z.imag for z in L]))


SIDE = [i * (2.0 / 6) - 1.0 for i in range(6)] + [1.0]


def meeting(z, eps, x2c, hw2, x3c, hw3):
    """Polynomials of order 2 for the seven quotients, by least squares on 7 x 7 points"""
    z = [[(scaled(c.real), scaled(c.imag)) for c in p] for p in z]
    Q7 = [[] for _ in range(7)]
    for u in SIDE:
        for v in SIDE:
            x, y = x2c + hw2 * u, x3c + hw3 * v
            s = value(z[0], u, v)
            w = collinear(eps, x, y)
            _, P, Q, R2, T2, _, _ = factors(w[2:], x, y)
            L = [Q * R2 - P * T2] + [value(z[j], u, v) - w[j] for j in range(2, 7)]
            for q, n in zip(Q7, L):
                q.append(steps.over(n, s))
            Q7[6].append(steps.over(Q - value(z[1], u, v) * P, s * P))
    return [([(scaled(c.real), scaled(c.imag)) for c in solve(SEVEN, q)], 0) for q in Q7]


def leaf(zm, eps, box, kind, rcert, rtube, sc, sky):
    """The 612 whole numbers of the leaf over box = (centre and half width in x2, in x3), scaled by 2^80. zm: the seven complex numbers s, t, v02, v12, v03, v13, v23
    of the zero at the centre; kind: 0 the explicit zero lies outside of the tube, 1 inside, 2 the two meet."""
    x2c, hw2, x3c, hw3 = (v / SC for v in box)
    Y0 = steps.inverse(deflated_at(zm, x2c, x3c)[1], sky)
    x2, x3 = over_box(x2c, hw2, x3c, hw3)
    z = follow(deflated, zm, Y0, x2, x3, sky)
    f = written(box, z, Y0, *linear_inverse(Y0, *differences(deflated_at, z, x2, x3), sky))
    more = meeting(z, eps, x2c, hw2, x3c, hw3) if kind == 2 else [([(0, 0)] * 6, 0)] * 7
    return f + [rcert, rtube] + list(sc) + [6, kind] + poly(explicit(eps, *box)) + poly(more)
