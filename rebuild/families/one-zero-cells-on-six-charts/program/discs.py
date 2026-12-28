"""discs.py: the numbers of the last file of a cell (exact arithmetic with whole numbers and fractions; one search in double precision whose result is rounded down).

The certificate gives for every unknown an affine function of the parameters and a radius (`enclosure`).  From them follow discs for five quantities of the solution, R02, R03,
R12, R13, R23 (which polynomial in the unknowns each of them is hangs on the chart: `CHARTS`), and from the discs the numbers of one test with fractions that no solution of
the cell passes (`numbers`)."""
import math
from fractions import Fraction as Fr

SC = 1 << 80                                       # the scale of these whole numbers
N, WD = 10, 96


# ---------------------------------------------------------------- enclosures: a number c + l1 x1 + l2 x2 + l3 x3 with an error e, |x_i| <= h_i
def up(x):
    return -((-x) // SC)


def add(a, b):
    return a[0] + b[0], [x + y for x, y in zip(a[1], b[1])], a[2] + b[2]


def neg(a):
    return -a[0], [-x for x in a[1]], a[2]


def size(h, a):
    return up(sum(abs(x) * y for x, y in zip(a[1], h))) + a[2]


def mul(h, a, b):
    return ((a[0] * b[0]) // SC, [(a[0] * y + b[0] * x) // SC for x, y in zip(a[1], b[1])],
            up(abs(a[0]) * b[2] + abs(b[0]) * a[2] + size(h, a) * size(h, b)) + 1 + sum(up(x) + 1 for x in h))


def value(D, e):
    """the enclosure (real part, imaginary part) of an expression"""
    k = e[0]
    if k == 'cst':
        return (e[1], [0, 0, 0], 0), (e[2], [0, 0, 0], 0)
    if k == 'var':
        return D['at'](e[1])
    if k == 'conj':
        a = value(D, e[1])
        return a[0], neg(a[1])
    a, b, h = value(D, e[1]), value(D, e[2]), D['h']
    if k == 'add':
        return add(a[0], b[0]), add(a[1], b[1])
    if k == 'sub':
        return add(a[0], neg(b[0])), add(a[1], neg(b[1]))
    return add(mul(h, a[0], b[0]), neg(mul(h, a[1], b[1]))), add(mul(h, a[0], b[1]), mul(h, a[1], b[0]))


def positive(D, e):
    r = value(D, e)[0]
    return size(D['h'], r) < r[0]


def var(i):
    return 'var', i


def times(*a):
    r = a[0]
    for x in a[1:]:
        r = ('mul', r, x)
    return r


def plus(a, b):
    return 'add', a, b


def minus(a, b):
    return 'sub', a, b


def square(e):
    return 'mul', e, ('conj', e)


def whole(c):
    return 'cst', c, 0


def box_of(pc, h, cR, cI, V, rR, rI):
    """the enclosures of the 3 parameters and the 10 unknowns"""
    def at(t):
        if t < 3:
            return (pc[t], [SC if s == t else 0 for s in range(3)], 0), (0, [0, 0, 0], 0)
        j = t - 3
        return (cR[j], list(V[j]), rR[j]), (cI[j], list(V[N + j]), rI[j])
    return dict(pc=pc, h=h, cR=cR, cI=cI, V=V, rR=rR, rI=rI, at=at)


def enclosure(box, centres, radii):
    """constant and linear part of the centres, everything else in the radius"""
    f, first = SC >> 64, [tuple(int(i == b) for i in range(3)) for b in range(3)]
    cc, hh = [box[t].get((0, 0, 0), 0) for t in range(3)], [box[t][first[t]] for t in range(3)]
    c, r, V = [[0] * N, [0] * N], [[0] * N, [0] * N], [None] * (2 * N)
    for j in range(N):
        for part in (0, 1):
            z, a = centres[j][part], j + N * part
            c0, c1 = z.get((0, 0, 0), 0), [z.get(t, 0) for t in first]
            rest = sum(abs(v) for t, v in z.items() if sum(t) > 1)
            V[a] = [round(Fr(c1[t] * SC, hh[t])) for t in range(3)]
            err = sum(abs(c1[t] * SC - V[a][t] * hh[t]) for t in range(3))
            c[part][j], r[part][j] = c0 * f, -((-((radii[a] + rest) * SC + err)) // ONE) + 1
    return box_of([x * f for x in cc], [x * f for x in hh], c[0], c[1], V, r[0], r[1])


ONE = 1 << 64


def recentred(D, a, b):
    """the same enclosures seen from the middle of the box [a, b] inside"""
    pc, h = [int((a[t] + b[t]) / 2 * SC) for t in range(3)], [int((b[t] - a[t]) / 2 * SC) for t in range(3)]
    assert all(Fr(pc[t], SC) == (a[t] + b[t]) / 2 and Fr(h[t], SC) == (b[t] - a[t]) / 2 for t in range(3)), 'the box has other denominators than powers of two'
    c, r = [[], []], [[], []]
    for j in range(N):
        for part, (cc, rr) in enumerate(((D['cR'], D['rR']), (D['cI'], D['rI']))):
            q, m = divmod(sum(D['V'][j + N * part][t] * (pc[t] - D['pc'][t]) for t in range(3)), SC)
            c[part].append(cc[j] + q)
            r[part].append(rr[j] + (1 if m else 0))
    return box_of(pc, h, c[0], c[1], D['V'], r[0], r[1])


# ---------------------------------------------------------------- the five quantities in the charts, numbered 5 (R02), 6 (R03), 7 (R12), 8 (R13), 9 (R23)
def _q():
    k2 = times(var(1), var(1))
    k4 = times(k2, k2)
    return {5: times(k4, var(8)), 6: var(9), 7: times(k4, var(10)), 8: plus(var(9), times(k2, var(11))), 9: plus(var(9), times(k2, var(12)))}


def _qs():
    sn, s2 = times(var(1), var(2)), times(var(1), var(1))
    tau = minus(times(s2, var(3)), plus(whole(SC), times(var(0), var(0), var(0))))
    e2 = times(var(4), var(4))
    return {5: times(times(sn, sn), var(8)), 6: var(9), 7: times(times(sn, sn), plus(times(times(tau, tau), var(8)), times(s2, var(10)))),
            8: plus(var(9), times(times(sn, var(1)), times(e2, var(11)))), 9: plus(var(9), times(times(sn, var(1)), times(e2, var(12))))}


def _corner(s6, k2, w):
    return {5: times(w, var(8)), 6: var(9), 7: times(w, plus(var(8), times(s6, var(10)))),
            8: plus(plus(plus(var(9), times(k2, var(12))), times(k2, var(12))), times(k2, times(s6, var(11)))), 9: plus(var(9), times(k2, var(12)))}


def _a():
    s2, g2 = times(var(1), var(1)), times(var(2), var(2))
    s6 = times(times(s2, s2), s2)
    return _corner(s6, times(s6, g2), times(times(times(s2, s2), times(s2, s2)), times(g2, g2)))


def _l():
    s2 = times(var(1), var(1))
    s6, g = times(times(s2, s2), s2), plus(var(0), times(times(times(var(1), var(1)), var(1)), var(2)))
    return _corner(s6, times(s6, g), times(s6, times(g, g)))


def _v(sign):
    s = times(var(1), var(2))
    s2 = times(s, s)
    s6, v3 = times(times(s2, s2), s2), times(times(var(1), var(1)), var(1))
    g, u2, t2 = (minus if sign < 0 else plus)(var(0), v3), times(var(1), var(1)), times(var(2), var(2))
    w = times(times(s6, times(g, g)), t2) if sign < 0 else times(times(times(times(u2, u2), u2), times(t2, t2)), times(g, g))
    return _corner(s6, times(s6, g), w)


CHARTS = {'Q': _q(), 'QS': _qs(), 'A': _a(), 'L': _l(), 'Vm': _v(-1), 'Vp': _v(1)}


def exactly(e, env):
    """the value of an expression at a point, with fractions"""
    k = e[0]
    if k == 'cst':
        return Fr(e[1], SC), Fr(e[2], SC)
    if k == 'var':
        return env[e[1]]
    x, y = exactly(e[1], env), exactly(e[2], env)
    if k == 'add':
        return x[0] + y[0], x[1] + y[1]
    if k == 'sub':
        return x[0] - y[0], x[1] - y[1]
    return x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0]


def disc(D, e):
    """a disc for the expression: centre = its value at the middle, the square of the radius by doubling and halving"""
    env = {t: (Fr(D['pc'][t], SC), Fr(0)) for t in range(3)}
    env.update({3 + i: (Fr(D['cR'][i], SC), Fr(D['cI'][i], SC)) for i in range(N)})
    z = exactly(e, env)
    a, b = round(z[0] * SC), round(z[1] * SC)
    inside = lambda k: positive(D, minus(whole(k), square(minus(e, ('cst', a, b)))))        # noqa: E731
    k = 1
    while not inside(k):
        k *= 2
        if k > 16 * SC:
            raise ArithmeticError('no disc')
    lo, hi = k // 2, k
    while hi - lo > max(1, hi >> 7):
        m = (lo + hi) // 2
        if inside(m):
            hi = m
        else:
            lo = m
    return a, b, hi, math.isqrt(hi) + 1            # the last number over 2^40 is a radius


def away_from_zero(D):
    """chart QS only: a number below |e1|^2 on the whole box, and a fraction below |e1|"""
    r = value(D, square(var(4)))[0]
    k = r[0] - size(D['h'], r) - 1
    k = k - (k >> 20) - 1
    if k <= 0 or not positive(D, minus(square(var(4)), whole(k))):
        raise ArithmeticError('e1 may vanish')
    return k, Fr(math.isqrt(k * (1 << 80) // SC), 1 << 40)


# ---------------------------------------------------------------- the box of (k, sg, g) that holds the image of a box of the charts L, Vm, Vp
def _down(x, e=24):
    return Fr(math.floor(x * (1 << e)), 1 << e)


def _above(x, e=24):
    return Fr(math.ceil(x * (1 << e)), 1 << e)


def _root_down(x, e=24):
    return Fr(0) if x <= 0 else Fr(math.isqrt(math.floor(x * (1 << (2 * e)))), 1 << e)


def _root_above(x, e=24):
    return Fr(math.isqrt(math.ceil(x * (1 << (2 * e)))) + 1, 1 << e)


C_LO, C_HI = Fr(4367902, 10 ** 7), Fr(4367903, 10 ** 7)      # 12^(-1/3) lies between them


def in_chart_a(chart, a, b):
    k = max(Fr(0), _down((1 / b[0] - 1) / C_HI)), _above((1 / a[0] - 1) / C_LO)
    if chart == 'L':
        g = [q + s ** 3 * t for q in (a[0], b[0]) for s in (a[1], b[1]) for t in (a[2], b[2])]
        return [k[0], a[1], _root_down(min(g))], [k[1], b[1], _root_above(max(g))]
    g = (a[0] - b[1] ** 3, b[0] - a[1] ** 3) if chart == 'Vm' else (a[0] + a[1] ** 3, b[0] + b[1] ** 3)
    return [k[0], _down(a[1] * a[2]), _root_down(g[0])], [k[1], _above(b[1] * b[2]), _root_above(g[1])]


def bounds(chart, a, b):
    """bounds over the box: 1/m3 <= W0, m1/m3 <= W1, cl <= m2/m3 <= cw; and the box in the coordinates of chart A where it is needed"""
    if chart == 'Q':
        return (b[2] * b[0] ** 3 * b[1] ** 6, b[0] ** 3 * b[1] ** 6, a[1] ** 6, b[1] ** 6), None
    if chart == 'QS':
        W1 = b[0] ** 6 * (b[1] * b[2]) ** 3
        return ((1 + b[1] ** 2) / (1 + a[0] ** 3) ** 2 * W1, W1, (a[1] * a[2]) ** 3, (b[1] * b[2]) ** 3), None
    A, B = (a, b) if chart == 'A' else in_chart_a(chart, a, b)
    W0 = B[0] ** 3 * (B[1] ** 3 * B[2]) ** 6
    return (W0, W0, (A[1] ** 3 * A[2]) ** 6, (B[1] ** 3 * B[2]) ** 6), None if chart == 'A' else (A, B)


# ---------------------------------------------------------------- the last test
def _u(x, b=30):
    return Fr(math.ceil(Fr(x) * 2 ** b), 2 ** b)


def _d(x, b=30):
    return Fr(math.floor(Fr(x) * 2 ** b), 2 ** b)


def _sq(x):
    return Fr(math.isqrt(math.ceil(Fr(x) * 2 ** 80)) + 1, 2 ** 40)


def numbers(discs, W0, W1, cl, cw):
    """all numbers of the last test and its value, which has to be below 1"""
    R = {j: (Fr(a, SC), Fr(b, SC), Fr(n, 1 << 40)) for j, (a, b, _, n) in discs.items()}
    top = lambda d: _u(_sq(d[0] ** 2 + d[1] ** 2) + d[2] + Fr(1, 2 ** 60), 50)               # noqa: E731
    low = lambda d: _d(_sq(d[0] ** 2 + d[1] ** 2) - Fr(1, 2 ** 39) - d[2], 40)               # noqa: E731
    R03, R13, R23 = R[6], R[8], R[9]
    lD = low((Fr(1), Fr(0), Fr(0)))
    h02, h12 = top(R[5]), top(R[7])
    m02, m12, lA, hA, m03, m13 = _u(h02 / lD, 50), _u(h12 / lD, 50), low(R23), top(R23), top(R03), top(R13)
    assert lA > 0, 'R23 may vanish'
    T0, T1 = max(Fr(1), _u((2 * m03 + hA + m02) / lA)), max(Fr(1), _u((2 * m13 + hA + m12) / lA))
    ep, c1 = _u(W0 * T0 + W1 * T1, 50), _u(cw / (1 + cw), 40)
    xl, x3 = max(Fr(0), _d(cl / (1 + W0 + W1 + cl), 40)), _u(c1 + ep, 50)
    assert x3 < 1, 'x3'
    if not xl < c1:
        xl = _d(c1 - Fr(1, 2 ** 30), 40)
    r = {}

    def direction(X):
        best = None
        for k in range(720):
            t = k * math.pi / 360
            d = Fr(math.floor(math.cos(t) * 4095), 4096), Fr(math.floor(math.sin(t) * 4095), 4096)
            if d[0] ** 2 + d[1] ** 2 > 1:
                continue
            m = min(d[0] * (X[0] - y * R23[0]) - d[1] * (X[1] - y * R23[1]) - X[2] - y * R23[2] for y in (xl, c1))
            if best is None or m > best[0]:
                best = m, d
        return _d(best[0], 40), best[1]
    for j, (X, m2, m3, T, W) in enumerate(((R03, m02, m03, T0, W0), (R13, m12, m13, T1, W1))):
        dl, d = direction(X)
        assert dl - hA * ep > 0, 'the sign of body %d' % j
        g = _d(((1 - x3) * (dl - hA * ep) - m2 * x3) / (hA * (x3 + T) + m3 + hA + m2), 40)
        assert g > 0, 'g%d' % j
        r['d%d' % j], r['δ%d' % j], r['g%d' % j], r['e%d' % j] = d, dl, g, _u(_sq(W ** 2 * x3 / g))
    d = _u(cw ** 2 * ep / ((1 - x3) * (1 - c1)), 50)
    assert d <= Fr(1, 4), 'd'
    rp, rm = _u(_sq(d)), _u(cw ** 2 * c1 / (1 - c1), 50)
    e2, et = _u(_sq(rm + d)), r['e0'] + r['e1']
    tail = 2 * et * (1 + e2) + et ** 2
    last = min(2 * rp + rm + d + tail, max(2 * rp + Fr(1, 2) + d + tail, 3 * d + rm + tail))
    assert last < 1, 'the last test'
    r.update(lA=lA, hA=hA, m02=m02, m03=m03, m12=m12, m13=m13, T0=T0, T1=T1, W0=W0, W1=W1, c1=c1, ep=ep, x3=x3, lD=lD, h02=h02, h12=h12, e2=e2, cw=cw, d=d, rp=rp, rm=rm, cl=cl, xl=xl)
    return r, last
