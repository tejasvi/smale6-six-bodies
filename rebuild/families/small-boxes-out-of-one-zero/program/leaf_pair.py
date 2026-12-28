"""All numbers of one leaf of a pair tube, out of its box, one zero, two radii and seven scales.

A pair tube follows two zeros of the equations of a central configuration of four bodies over a box of parameters (x2, x3):
an ordinary zero, found by a search, and one of the explicit collinear zeros, known by a formula. The box is cut into leaves.
A leaf holds 521 whole numbers (550 for a CROSS leaf), all scaled by 2^80: its box, a polynomial of order 3 for the ordinary
zero, an approximate inverse of the derivative that is linear in the box, two radii with seven scales, and polynomials of
order 2 for the explicit zero. Lean tests these numbers exactly; how they were found is of no account for the proof.
The table of a tube keeps of a leaf only the zero at the centre of its box, the radii and the scales. The rest is made here."""
import steps
from fit import FIVE, POINTS, solve
from leaf_cell import SC, add, at_point, cube, equations, follow, linear_inverse, mul, number, over_box, scale, scaled, sub, turn, written

C_ZERO, C_I, C_NEGI, C_2I = (0, 0), (0, SC), (0, -SC), (0, 2 * SC)


# ---------------- Exact arithmetic with whole numbers k standing for k / 2^80: polynomials of order 2 in the two variables of the box, with an error

def ce(a, b):
    return -((-a) // b)


def c_add(a, b): return (a[0] + b[0], a[1] + b[1])


def c_sub(a, b): return (a[0] - b[0], a[1] - b[1])


def c_neg(a): return (-a[0], -a[1])


def c_n1(a): return abs(a[0]) + abs(a[1])


def tm2_varU(c, hw): return ([(c, 0), (hw, 0), C_ZERO, C_ZERO, C_ZERO, C_ZERO], 0)


def tm2_varV(c, hw): return ([(c, 0), C_ZERO, (hw, 0), C_ZERO, C_ZERO, C_ZERO], 0)


def tm2_rad1(p): return c_n1(p[0][1]) + c_n1(p[0][2])


def tm2_rad2(p): return c_n1(p[0][3]) + c_n1(p[0][4]) + c_n1(p[0][5])


def tm2_absUb(p): return c_n1(p[0][0]) + tm2_rad1(p) + tm2_rad2(p) + p[1]


def tm2_sub(p, q): return ([c_sub(p[0][k], q[0][k]) for k in range(6)], p[1] + q[1])


def tm2_subFromC(c, p):
    a = [c_neg(p[0][k]) for k in range(6)]; a[0] = c_sub(c, p[0][0]); return (a, p[1])


def tm2_mul(p, q):
    pa, pe = p; qa, qe = q
    def mR(x, y): return x[0] * y[0] - x[1] * y[1]
    def mI(x, y): return x[0] * y[1] + x[1] * y[0]
    def mk(r, im): return (r >> 80, im >> 80)
    c0 = mk(mR(pa[0], qa[0]), mI(pa[0], qa[0]))
    c1 = mk(mR(pa[0], qa[1]) + mR(pa[1], qa[0]), mI(pa[0], qa[1]) + mI(pa[1], qa[0]))
    c2 = mk(mR(pa[0], qa[2]) + mR(pa[2], qa[0]), mI(pa[0], qa[2]) + mI(pa[2], qa[0]))
    c3 = mk(mR(pa[0], qa[3]) + mR(pa[3], qa[0]) + mR(pa[1], qa[1]),
            mI(pa[0], qa[3]) + mI(pa[3], qa[0]) + mI(pa[1], qa[1]))
    c4 = mk(mR(pa[0], qa[4]) + mR(pa[4], qa[0]) + mR(pa[1], qa[2]) + mR(pa[2], qa[1]),
            mI(pa[0], qa[4]) + mI(pa[4], qa[0]) + mI(pa[1], qa[2]) + mI(pa[2], qa[1]))
    c5 = mk(mR(pa[0], qa[5]) + mR(pa[5], qa[0]) + mR(pa[2], qa[2]),
            mI(pa[0], qa[5]) + mI(pa[5], qa[0]) + mI(pa[2], qa[2]))
    r1p = tm2_rad1(p); r2p = tm2_rad2(p)
    r1q = tm2_rad1(q); r2q = tm2_rad2(q)
    rap = c_n1(pa[0]) + r1p + r2p
    raq = c_n1(qa[0]) + r1q + r2q
    err = r1p * r2q + r2p * (r1q + r2q) + rap * qe + raq * pe + pe * qe
    return ([c0, c1, c2, c3, c4, c5], ce(err, SC) + 12)


# ---------------- Floating point: the equations with the last one divided by the explicit collinear zero

def last_parts(z, x2, x3):
    """the parts P, Q, R2, T2 of the last equation on polynomials"""
    (_, a), (_, b), (_, c), (_, d), (_, e) = (cube(v) for v in z[2:])
    amc, bmd = sub(a, c), sub(b, d)
    s1, s2 = sub(amc, bmd), add(amc, bmd)
    P, Q = add(s1, turn(mul(x3, s2))), add(s1, turn(mul(x2, s2)))
    S, adme = sub(sub(add(a, d), e), number(1.0, len(x2))), sub(mul(a, d), e)
    G3, G2 = add(sub(a, b), turn(mul(x3, add(a, b)))), add(sub(a, b), turn(mul(x2, add(a, b))))
    R2 = sub(scale(2.0, turn(mul(x3, adme))), mul(S, G3))
    T2 = sub(scale(2.0, turn(mul(x2, adme))), mul(S, G2))
    return P, Q, R2, T2


def deflated(z, x2, x3):
    """the deflated system on polynomials"""
    F = equations(z, x2, x3)
    P, Q, R2, T2 = last_parts(z, x2, x3)
    F[6] = sub(mul(Q, R2), mul(P, T2))
    return F


def factors(v, x2, x3):
    """for the five distances v: their cubes, and the parts of the last equation with their derivatives by a, b, d, e"""
    a, b, c, d, e = (t ** 3 for t in v)
    al, alb, be, beb = 1 + 1j * x3, 1 - 1j * x3, 1 + 1j * x2, 1 - 1j * x2
    P = (a - c - b + d) + 1j * x3 * (a - c + b - d)
    Q = (a - c - b + d) + 1j * x2 * (a - c + b - d)
    S = a + d - e - 1
    adme = a * d - e
    G3 = (a - b) + 1j * x3 * (a + b)
    G2 = (a - b) + 1j * x2 * (a + b)
    R2 = 2j * x3 * adme - S * G3
    T2 = 2j * x2 * adme - S * G2
    dR2 = 2j * x3 * d - G3 - S * al, S * alb, 2j * x3 * a - G3, -2j * x3 + G3
    dT2 = 2j * x2 * d - G2 - S * be, S * beb, 2j * x2 * a - G2, -2j * x2 + G2
    return (al, alb, be, beb), P, Q, R2, T2, dR2, dT2


def deflated_at(z, x2, x3):
    """value and derivative of the deflated system at a point"""
    F, J = at_point(z, x2, x3, steps.fused)
    (al, alb, be, beb), P, Q, R2, T2, dR2, dT2 = factors(z[2:], x2, x3)
    F[6] = Q * R2 - P * T2
    D = (be * R2 + Q * dR2[0] - al * T2 - P * dT2[0],
         -beb * R2 + Q * dR2[1] + alb * T2 - P * dT2[1],
         -be * R2 + al * T2,
         beb * R2 + Q * dR2[2] - alb * T2 - P * dT2[2],
         Q * dR2[3] - P * dT2[3])
    J[6] = [0j, 0j] + [t * 3 * v ** 2 for t, v in zip(D, z[2:])]
    return F, J


def differences(system, z, x2, x3, h=1e-6):
    """the parts of the derivative that are linear in the box, as differences"""
    def at(u, v):
        w = [p[0] + p[1] * u + p[2] * v for p in z]
        return system(w, (x2[0] + x2[1] * u).real, (x3[0] + x3[2] * v).real)[1]
    r = 1.0 / (2 * h)
    return [[[(a - b) * r for a, b in zip(p, q)] for p, q in zip(at(*s), at(*t))] for s, t in (((h, 0), (-h, 0)), ((0, h), (0, -h)))]


# ---------------- The explicit collinear zero

def collinear(eps, x2, x3):
    return [x2, x3, eps[0] * 2j / (1j - x2), eps[1] * 2j / (-1j - x2), eps[2] * 2j / (1j - x3), eps[3] * 2j / (-1j - x3), eps[4] * 2j / (x2 - x3)]


def fitted(f, x2c, hw2, x3c, hw3):
    """the polynomial of order 2 for f(x2, x3) by least squares on 5 x 5 points of the box, in whole numbers"""
    return ([(scaled(c.real), scaled(c.imag)) for c in solve(FIVE, [f(x2c + hw2 * u, x3c + hw3 * v) for u, v in POINTS])], 0)


def explicit(eps, x2c_i, hw2_i, x3c_i, hw3_i):
    """Polynomials of order 2 for the five distances of the explicit collinear zero, with proved errors."""
    box = x2c_i / SC, hw2_i / SC, x3c_i / SC, hw3_i / SC
    x2T, x3T = tm2_varU(x2c_i, hw2_i), tm2_varV(x3c_i, hw3_i)
    Ls = [tm2_subFromC(C_I, x2T), tm2_subFromC(C_NEGI, x2T), tm2_subFromC(C_I, x3T), tm2_subFromC(C_NEGI, x3T), tm2_sub(x2T, x3T)]
    delta = (x3c_i - hw3_i) - (x2c_i + hw2_i)   # min (x3 - x2) on the box
    out = []
    for j in range(5):
        P = fitted(lambda a, b: collinear(eps, a, b)[2 + j], *box)
        g = tm2_absUb(tm2_subFromC((eps[j] * C_2I[0], eps[j] * C_2I[1]), tm2_mul(P, Ls[j])))
        out.append((P[0], (g if j < 4 else ce(g * SC, delta)) + 2))
    return out


def poly(L):
    """polynomials with their errors, written one after the other"""
    return [v for co, e in L for v in [t for c in co for t in c] + [e]]


# ---------------- CROSS leaves: the zero crosses the explicit one

def crossing(z, eps, x2c, hw2, x3c, hw3):
    """The two vectors w and q of a CROSS leaf: z - collinear zero = - w D - q D^2 by least squares on 5 x 5 points, D the value of the last equation at the
    collinear zero. The numbers of the texts were fitted to zeros found point by point; here the polynomial z stands for them, and the table corrects the rest."""
    a = b = c = 0.0
    R, S = [0j] * 7, [0j] * 7
    for u, v in POINTS:
        x, y = x2c + hw2 * u, x3c + hw3 * v
        w = collinear(eps, x, y)
        _, P, Q, R2, T2, _, _ = factors(w[2:], x, y)
        d = Q * R2 - P * T2
        e = d * d
        f, g = d.conjugate(), e.conjugate()
        a, b, c = a + (f * d).real, b + f * e, c + (g * e).real
        m = u, v, u * u, u * v, v * v, u * u * u, u * u * v, u * v * v, v * v * v
        for k in range(7):
            r = w[k] - z[k][0]
            for s, t in zip(m, z[k][1:]):
                r -= s * t
            R[k], S[k] = R[k] + f * r, S[k] + g * r
    n = a * c - (b * b.conjugate()).real
    return [(c * r - b * s) / n for r, s in zip(R, S)] + [(a * s - b.conjugate() * r) / n for r, s in zip(R, S)]


# ---------------- one leaf

def leaf(zm, eps, box, kind, rcert, rtube, sc, sky):
    """The whole numbers of the leaf over box = (centre and half width in x2, in x3), scaled by 2^80, as a list of 521 or 550.
    zm: the seven complex numbers of the zero at the centre; eps: the five signs of the explicit zero;
    kind: 0 the explicit zero lies outside of the tube, 1 inside, 2 CROSS; rcert, rtube, sc: radii and scales."""
    x2c, hw2, x3c, hw3 = (v / SC for v in box)
    Y0 = steps.inverse(deflated_at(zm, x2c, x3c)[1], sky)
    x2, x3 = over_box(x2c, hw2, x3c, hw3)
    z = follow(deflated, zm, Y0, x2, x3, sky)
    f = written(box, z, Y0, *linear_inverse(Y0, *differences(deflated_at, z, x2, x3), sky))
    f += [rcert, rtube] + list(sc) + [6, 1 if kind == 1 else 0] + poly(explicit(eps, *box))
    if kind == 2:
        f += [1] + [scaled(t) for c in crossing(z, eps, x2c, hw2, x3c, hw3) for t in (c.real, c.imag)]
    return f
