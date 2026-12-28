# The square root of a complex number is formed in the order of steps of the function cmath.sqrt of CPython (Modules/cmathmodule.c), written again here for single numbers:
# Copyright (c) 2001-2025 Python Software Foundation, PSF-2.0; the licence text stands in THIRD_PARTY of this release.
# The length of a complex number is formed after C. F. Borges, An Improved Algorithm for hypot(a,b), arXiv:1904.09481 (2019), as the GNU C Library does it.
"""One leaf of a tree over the core square: from its box to the whole number that stands in the text.

A box is (centre, half width) for x, t, Re W2, Im W2, Re W3, Im W3, whole numbers in units of 2^-80.  Over the box W2 = c2 + r2 u and W3 = c3 + r3 v with u, v in
the unit disc.  A model is a list of six pairs of whole numbers (the coefficients of 1, u, v, u^2, u v, v^2) and an error; all operations on models are on
whole numbers.  The four square roots at the centre of the box are ordinary doubles; the steps of the first writer's square root are written out below, so
that the last digit does not hang on the C library of the machine."""
import math
from fractions import Fraction

ONE = 1 << 80
CORNERS = None      # the rectangles for the four square roots (data/spec.json), set by write.py
NEAR = None         # which of the two square roots is meant: a point near it


def up(a, b):
    return -((-a) // b)


def size(c):
    return abs(c[0]) + abs(c[1])


def const(c, e=0):
    return [c, (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], e


def add(p, q):
    return [(x[0] + y[0], x[1] + y[1]) for x, y in zip(p[0], q[0])], p[1] + q[1]


def sub(p, q):
    return [(x[0] - y[0], x[1] - y[1]) for x, y in zip(p[0], q[0])], p[1] + q[1]


def neg(p):
    return [(-x[0], -x[1]) for x in p[0]], p[1]


def times_i(p):
    return [(-x[1], x[0]) for x in p[0]], p[1]


def scale(k, p):
    return [(k * x[0], k * x[1]) for x in p[0]], abs(k) * p[1]


def half(p):
    return [(x[0] // 2, x[1] // 2) for x in p[0]], up(p[1], 2) + 6


def plus(p, c):
    return [(p[0][0][0] + c[0], p[0][0][1] + c[1])] + p[0][1:], p[1]


def minus_from(c, p):
    q = neg(p)
    return [(c[0] - p[0][0][0], c[1] - p[0][0][1])] + q[0][1:], p[1]


def rad1(p):
    return size(p[0][1]) + size(p[0][2])


def rad2(p):
    return size(p[0][3]) + size(p[0][4]) + size(p[0][5])


PAIRS = [((0, 0),), ((0, 1), (1, 0)), ((0, 2), (2, 0)), ((0, 3), (3, 0), (1, 1)), ((0, 4), (4, 0), (1, 2), (2, 1)), ((0, 5), (5, 0), (2, 2))]


def mul(p, q):
    P, Q = p[0], q[0]
    out = []
    for pairs in PAIRS:
        r = i = 0
        for a, b in pairs:
            x, y = P[a], Q[b]
            r += x[0] * y[0] - x[1] * y[1]
            i += x[0] * y[1] + x[1] * y[0]
        out.append((r // ONE, i // ONE))
    p1, p2, q1, q2 = rad1(p), rad2(p), rad1(q), rad2(q)
    e = p1 * q2 + p2 * (q1 + q2) + (size(P[0]) + p1 + p2) * q[1] + (size(Q[0]) + q1 + q2) * p[1] + p[1] * q[1]
    return out, up(e, ONE) + 12


def cube(p):
    return mul(mul(p, p), p)


def upper(p):
    return size(p[0][0]) + rad1(p) + rad2(p) + p[1]


def lower(p):
    return max(abs(p[0][0][0]), abs(p[0][0][1])) - (rad1(p) + rad2(p) + p[1])


def root_up(n):
    """the square root of a whole number, rounded up"""
    if n <= 0:
        return 0
    r = math.isqrt(n)
    return r if r * r == n else r + 1


# ---- the square roots at the centre: doubles, step by step

def fma(a, b, c):
    return float(Fraction(a) * Fraction(b) + Fraction(c))


def hyp(x, y):
    x, y = abs(x), abs(y)
    if x < y:
        x, y = y, x
    if y <= x * 2.0 ** -54:
        return x + y
    if y + y >= x:
        d = x - y
        return math.sqrt(fma(y + y, x, d * d))
    return math.sqrt(fma(x, x, y * y))


def csqrt(re, im):
    ax, ay = abs(re) / 8.0, abs(im)
    s = 2.0 * math.sqrt(ax + hyp(ax, ay / 8.0))
    d = ay / (2.0 * s)
    if re >= 0.0:
        return s, math.copysign(d, im)
    return d, math.copysign(s, im)


def divided(a, zr, zi):
    """a / (zr + i zi) for a real a"""
    if abs(zr) >= abs(zi):
        r = zi / zr
        d = zr + zi * r
        return a / d, (-a * r) / d
    r = zr / zi
    d = zr * r + zi
    return (a * r) / d, -a / d


def branch(sign, wr, wi, x, near):
    """the square root of -4 / ((sign i - x) (sign i - W)) that lies near the given point"""
    ar, ai, br, bi = -x, sign * 1.0, -wr, sign * 1.0 - wi
    q = divided(-4.0, ar * br - ai * bi, ar * bi + ai * br)
    v = csqrt(*q)
    if (v[0] - near[0]) ** 2 + (v[1] - near[1]) ** 2 <= (v[0] + near[0]) ** 2 + (v[1] + near[1]) ** 2:
        return v
    return -v[0], -v[1]


def whole(x):
    """round(x 2^80) for a double x"""
    n, d = (x * 2.0 ** 80).as_integer_ratio()
    q, r = divmod(n, d)
    return q + (2 * r > d or (2 * r == d and q % 2 == 1))


def disc(sign, wr, wi, x, r, second, near, corner, line, W):
    """the linear model of one square root over the box and the bound of its error"""
    e = 1e-7
    a, b, c = branch(sign, wr + e, wi, x, near), branch(sign, wr - e, wi, x, near), branch(sign, wr, wi, x, near)
    f = r / ONE
    slope = tuple(whole(((p - q) / (2 * e)) * f) for p, q in zip(a, b))
    P = [(whole(c[0]), whole(c[1])), slope if not second else (0, 0), slope if second else (0, 0), (0, 0), (0, 0), (0, 0)], 0
    s = (0, sign * ONE)
    L = mul(minus_from(s, line), minus_from(s, W))
    rest = minus_from((-4 * ONE, 0), mul(mul(P, P), L))
    z = (-P[0][0][0], -P[0][0][1])
    m1 = max(corner[0] - z[0], z[0] - corner[1], corner[2] - z[1], z[1] - corner[3]) - rad1(P)
    return P[0], up(upper(rest) * ONE * ONE, m1 * lower(L)) + 16


def zigzag(v):
    return 2 * v if v >= 0 else -2 * v - 1


def pack(fields):
    n = 0
    for v in reversed(fields):
        z = zigzag(v)
        k = z.bit_length()
        n = (((n << k) | z) << 7) | k
    return n


def leaf(box, kind, long):
    """the leaf over the box as it stands in the text, long or as one number; kind: k, e, r, E, R, x, y or z (which test closes the leaf)"""
    xc, xh, tc, th, ac, ah, bc, bh, cc, ch, dc, dh = box
    X, T = const((xc, 0), xh), const((tc, 0), th)
    Y = add(X, T)
    r2, r3 = root_up(ah * ah + bh * bh) + 1, root_up(ch * ch + dh * dh) + 1
    W2 = [(ac, bc), (r2, 0), (0, 0), (0, 0), (0, 0), (0, 0)], 0
    W3 = [(cc, dc), (0, 0), (r3, 0), (0, 0), (0, 0), (0, 0)], 0
    x, y = xc / ONE, (xc + tc) / ONE
    D = []
    for n, (sign, second) in enumerate(((1, 0), (-1, 0), (1, 1), (-1, 1))):
        D.append(disc(sign, (cc if second else ac) / ONE, (dc if second else bc) / ONE, y if second else x, r3 if second else r2, second, NEAR[n], CORNERS[n],
                      Y if second else X, W3 if second else W2))
    if kind in 'ker':
        why = ['ker'.index(kind)]
    elif kind in 'ER':
        why = [3 + 'ER'.index(kind), up((tc + th) * ONE, lower(sub(W2, W3))) + 1]
    else:
        why = regular(X, T, W2, D, {'x': 1, 'y': 2, 'z': 4}[kind])
    if long:
        f = ['(LinC.mk %s) %s' % (' '.join('{ re := %s, im := %s }' % (num(a), num(b)) for a, b in P[:3]), num(e)) for P, e in D]
        name = ['kill', 'ex', 'r6', 'exI', 'r6I', 'reg6'][why[0]]
        w = 'Why3.' + name if why[1:] == [] else '(Why3.%s %s)' % (name, ' '.join(map(num, why[1:])))
        return '(RKTree3.leaf (LeafD3.mk %s %s %s %s))' % (' '.join(f), num(r2), num(r3), w)
    f = why + [r2, r3]
    for P, e in D:
        f += [P[0][0], P[0][1], P[1][0], P[1][1], P[2][0], P[2][1], e]
    return '(RKTree3P.leaf %d)' % pack(f)


def num(v):
    return '(%d : Int)' % v if v < 0 else '%d' % v


def regular(x, t, W2, D, times):
    """the four numbers of the test for a small distance of W2 and W3"""
    a, b, d = D[0], D[1], D[3]
    one, i = (ONE, 0), (0, ONE)
    x1, w1 = plus(mul(x, x), one), plus(mul(W2, W2), one)
    g = sub(scale(4, times_i(mul(a, plus(W2, i)))), scale(4, times_i(mul(b, minus_from(i, W2)))))
    G = neg(mul(x1, add(g, scale(2, times_i(mul(x, w1))))))
    h = sub(scale(4, times_i(mul(a, plus(x, i)))), scale(4, times_i(mul(b, minus_from(i, x)))))
    H = neg(mul(w1, add(h, scale(2, times_i(mul(W2, x1))))))
    g2, h2 = (p[0][0][0] ** 2 + p[0][0][1] ** 2 for p in (G, H))
    K = max(2, root_up(up(9 * h2, max(g2, 1)))) * times
    lam = const((0, 0), 2 * K * ONE)
    a3, b3, d3 = cube(a), cube(b), cube(d)
    m = times_i(add(mul(x, lam), W2))
    p = plus(lam, one)
    n = sub(mul(half(add(p, m)), a3), mul(half(sub(p, m)), b3))
    q = sub(mul(m, mul(a3, d3)), mul(n, plus(add(a3, d3), (-ONE, 0))))
    t3 = cube(t)
    rest = upper(mul(mul(q, q), mul(mul(t3, t3), cube(lam))))
    eps = root_up(up(rest * ONE, 16)) + 1
    return [5, K, up(ONE, K) + 1, eps, up(upper(mul(x1, w1)) * eps, ONE) + 1]
