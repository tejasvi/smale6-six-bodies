"""All numbers of one leaf of a pair tube, out of its box, one zero, two radii and seven scales.

A pair tube follows two zeros of the equations of a central configuration of four bodies over a box of parameters (x2, x3):
an ordinary zero, found by a search, and one of the explicit collinear zeros, known by a formula. The box is cut into leaves.
A leaf holds 521 whole numbers (550 for a CROSS leaf), all scaled by 2^80: its box, a polynomial of order 3 for the ordinary
zero, an approximate inverse of the derivative that is linear in the box, two radii with seven scales, and polynomials of
order 2 for the explicit zero. Lean tests these numbers exactly; how they were found is of no account for the proof.
The table of a tube keeps of a leaf only the zero at the centre of its box, the radii and the scales. The rest is made here.

The polynomials and the inverse were found in double precision with a library whose last digits depend on the processor.
series.py, fit.py and small_inverse.py write every step of it out, so the same digits come on every machine: sky = True as on
a processor with AVX-512."""
import math
from fit import fit
from series import series

SC = 1 << 80
C_ZERO, C_I, C_NEGI, C_2I = (0, 0), (0, SC), (0, -SC), (0, 2 * SC)


# ---------------- Exact arithmetic with whole numbers k standing for k / 2^80: polynomials of order 2 in the two variables of the box, with an error

def ce(a: int, b: int) -> int:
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


# ---------------- Double precision

def scaled(x):
    """the double x as a whole number of steps 2^-80, rounded"""
    if x == 0.0:
        return 0
    m, e = math.frexp(x)
    k, sh = int(m * 9007199254740992.0), e + 27
    return k << sh if sh >= 0 else (k + (1 << (-sh - 1))) >> (-sh)


def quotient(e, r, i):
    """2 i e / (r + i i) for a sign e"""
    e = 2.0 * e
    if abs(r) >= abs(i):
        t = i / r
        d = r + i * t
        return e * t / d, e / d
    t = r / i
    d = r * t + i
    return e / d, e * t / d


GRID = (-1.0, -0.5, 0.0, 0.5, 1.0)


# ---------------- The explicit collinear zero (x2, x3, 2 i e1 / (i - x2), 2 i e2 / (-i - x2), 2 i e3 / (i - x3), 2 i e4 / (-i - x3), 2 i e5 / (x2 - x3))

def explicit(eps, x2c, hw2, x3c, hw3):
    """polynomials of order 2 for its last five coordinates, with proved errors"""
    x2T, x3T = tm2_varU(x2c, hw2), tm2_varV(x3c, hw3)
    L = [tm2_subFromC(C_I, x2T), tm2_subFromC(C_NEGI, x2T), tm2_subFromC(C_I, x3T), tm2_subFromC(C_NEGI, x3T), tm2_sub(x2T, x3T)]
    delta = (x3c - hw3) - (x2c + hw2)                    # the smallest x3 - x2 in the box
    a, b = [x2c / SC + hw2 / SC * t for t in GRID], [x3c / SC + hw3 / SC * t for t in GRID]
    values = [[quotient(eps[0], -x, 1.0) for x in a for y in b], [quotient(eps[1], -x, -1.0) for x in a for y in b],
              [quotient(eps[2], -y, 1.0) for x in a for y in b], [quotient(eps[3], -y, -1.0) for x in a for y in b],
              [quotient(eps[4], x - y, 0.0) for x in a for y in b]]
    out = []
    for j in range(5):
        P = [(scaled(p), scaled(q)) for p, q in zip(*(fit([v[k] for v in values[j]]) for k in (0, 1)))]
        g = tm2_absUb(tm2_subFromC((0, eps[j] * C_2I[1]), tm2_mul((P, 0), L[j])))
        out.append((P, (g if j < 4 else ce(g * SC, delta)) + 2))
    return out


# ---------------- one leaf

def leaf(zm, eps, box, kind, rcert, rtube, sc, sky, cross=()):
    """The whole numbers of the leaf over box = (x2 low, x2 high, x3 low, x3 high), scaled by 2^80, as a list of 521 or 550.
    zm: the seven complex numbers of the zero at the centre, as pairs; eps: the five signs of the explicit zero;
    kind: 0 the explicit zero lies outside of the tube, 1 inside, 2 CROSS; rcert, rtube, sc: radii and scales;
    cross: for a CROSS leaf the 28 numbers of the two vectors w and q with  zero - explicit zero = -w D - q D^2  (nearly)."""
    f = [(box[0] + box[1]) // 2, (box[1] - box[0]) // 2, (box[2] + box[3]) // 2, (box[3] - box[2]) // 2]
    z, *Y = series(zm, *(v / SC for v in f), sky)
    polys = explicit(eps, *f)
    for row in z:
        for c in row:
            f += (scaled(c[0]), scaled(c[1]))
        f.append(0)
    for i in range(7):
        for j in range(7):
            for M in Y:
                c = M[i][j]
                f += (scaled(c[0]), scaled(c[1]))
    f += [rcert, rtube] + list(sc) + [6, 1 if kind == 1 else 0]
    for co, e in polys:
        for c in co:
            f += c
        f.append(e)
    return f + [1] + list(cross) if kind == 2 else f
