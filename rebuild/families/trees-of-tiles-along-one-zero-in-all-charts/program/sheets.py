"""sheets.py: the numbers and the texts of trees of tiles (called by make_file.py)

A sheet is one zero of a system of seven equations in seven complex unknowns that is followed over a box of two real parameters
(x, y). The box is cut into halves again and again; over each piece there is one TILE: a cubic polynomial for the zero, an
approximate inverse of the derivative that depends linearly on (x, y), two radii and seven weights. The Lean test
`checkTileG` proves from these numbers that the zero exists, is unique in the wide tube and lies in the narrow one.

Everything is computed here from one line of data/<family>.tsv.zst: the box, the shape of the tree, the zero at the centre of every
tile (IEEE doubles) and a few corrections of single units in the last place. From the zero at the centre the numbers of a tile
follow by fixed steps in double precision (part 3, linear.py) and in whole numbers (part 4). Part 5 puts them into the text; the lines that all
files of one form have in common stand in data/forms.json.
"""
import math
import struct

from hypot_glibc import modulus
from linear import inverse, length, product, real_times, times

SC = 1 << 80   # all integers of the certificates are multiples of 2^-80


# ---------------------------------------------------------------- 1. polynomials in (u, v) with an error bound, in whole numbers
# ([c0, c1, ..], e): coefficients (re, im) of the monomials up to degree D in the order 1, u, v, u^2, u v, v^2, u^3, ..; |u|, |v| <= 1
def ceil_div(a, b):
    return -((-a) // b)


def norm1(c):
    return abs(c[0]) + abs(c[1])


SIZE = {2: 6, 3: 10, 5: 21}
MONO = [(d - b, b) for d in range(6) for b in range(d + 1)]
WHERE = {m: k for k, m in enumerate(MONO)}
FULL = {D: [[(i, WHERE[(MONO[k][0] - MONO[i][0], MONO[k][1] - MONO[i][1])]) for i in range(k + 1)
             if MONO[i][0] <= MONO[k][0] and MONO[i][1] <= MONO[k][1]] for k in range(SIZE[D])] for D in SIZE}
LINEAR = {D: [[(i, j) for i, j in t if i < 3] for t in FULL[D]] for D in SIZE}
ROUND_MUL = {2: 12, 3: 20, 5: 42}
ROUND_HALF = {2: 6, 3: 10, 5: 21}


def radii(p, D):
    a = [norm1(c) for c in p[0]]
    r = [a[0], a[1] + a[2], a[3] + a[4] + a[5]]
    if D > 2:
        r.append(a[6] + a[7] + a[8] + a[9])
    if D > 3:
        r.append(sum(a[10:15]))
        r.append(sum(a[15:21]))
    return r


def size(p, D):
    return sum(radii(p, D)) + p[1]


def p_add(p, q):
    return [(a[0] + b[0], a[1] + b[1]) for a, b in zip(p[0], q[0])], p[1] + q[1]


def p_sub(p, q):
    return [(a[0] - b[0], a[1] - b[1]) for a, b in zip(p[0], q[0])], p[1] + q[1]


def products(table, pa, qa):
    out = []
    for terms in table:
        r = i = 0
        for a, b in terms:
            xr, xi = pa[a]
            yr, yi = qa[b]
            r += xr * yr - xi * yi
            i += xr * yi + xi * yr
        out.append((r >> 80, i >> 80))
    return out


def p_mul(p, q, D):
    rp, rq = radii(p, D), radii(q, D)
    tail = sum(rp[i] * sum(rq[D + 1 - i:]) for i in range(1, D + 1))
    err = tail + sum(rp) * q[1] + sum(rq) * p[1] + p[1] * q[1]
    return products(FULL[D], p[0], q[0]), ceil_div(err, SC) + ROUND_MUL[D]


def p_mul_linear(lin, q, D):
    """lin = three coefficients (constant, u, v) without an error"""
    r1 = norm1(lin[1]) + norm1(lin[2])
    err = r1 * radii(q, D)[D] + (norm1(lin[0]) + r1) * q[1]
    return products(LINEAR[D], lin, q[0]), ceil_div(err, SC) + ROUND_MUL[D]


def constant(c, D):
    return [c] + [(0, 0)] * (SIZE[D] - 1), 0


def lift(p, D):
    return p[0] + [(0, 0)] * (SIZE[D] - len(p[0])), p[1]


def to_degree_2(p, extra=0):
    return p[0][:6], radii(p, 3)[3] + p[1] + extra


def range_re(p):
    r = sum(abs(c[0]) for c in p[0][1:]) + p[1]
    return p[0][0][0] - r, p[0][0][0] + r


def range_im(p):
    r = sum(abs(c[1]) for c in p[0][1:]) + p[1]
    return p[0][0][1] - r, p[0][0][1] + r


# ---------------------------------------------------------------- 2. the systems of equations, as expressions
PX, PY = ('x',), ('y',)


def var(i): return ('var', i)
def cst(c): return ('cst', c)
def add(a, b): return ('add', a, b)
def sub(a, b): return ('sub', a, b)
def neg(a): return ('neg', a)
def mul(a, b): return ('mul', a, b)
def sq(a): return ('sq', a)
def cb(a): return ('cb', a)
def sci(k, a): return ('sci', k, a)
def half(a): return ('half', a)
def mulI(a): return ('mulI', a)
def conj(a): return ('conj', a)


ZERO, ONE = cst((0, 0)), cst((SC, 0))
I_, NI, FOUR = cst((0, SC)), cst((0, -SC)), cst((4 * SC, 0))


def is0(e): return e[0] == 'cst' and e[1] == (0, 0)
def add0(a, b): return b if is0(a) else (a if is0(b) else add(a, b))
def sub0(a, b): return a if is0(b) else (neg(b) if is0(a) else sub(a, b))
def mul0(a, b): return ZERO if is0(a) or is0(b) else mul(a, b)
def wrap0(f, a): return ZERO if is0(a) else f(a)


def derivative(j, e):
    op = e[0]
    if op == 'var': return ONE if e[1] == j else ZERO
    if op in ('x', 'y', 'cst', 'conj'): return ZERO
    if op == 'add': return add0(derivative(j, e[1]), derivative(j, e[2]))
    if op == 'sub': return sub0(derivative(j, e[1]), derivative(j, e[2]))
    if op == 'neg': return wrap0(neg, derivative(j, e[1]))
    if op == 'mul': return add0(mul0(derivative(j, e[1]), e[2]), mul0(e[1], derivative(j, e[2])))
    if op == 'sq': return mul0(sci(2, e[1]), derivative(j, e[1]))
    if op == 'cb': return mul0(sci(3, sq(e[1])), derivative(j, e[1]))
    if op == 'sci': return wrap0(lambda a: sci(e[1], a), derivative(j, e[2]))
    if op == 'half': return wrap0(half, derivative(j, e[1]))
    if op == 'mulI': return wrap0(mulI, derivative(j, e[1]))
    raise ValueError(op)


def exact(e, D, z, x, y, memo):
    """the expression on polynomials of degree D; z, x, y are polynomials (of degree 3 for D = 3 and 5, of degree 2 for D = 2)"""
    k = id(e)
    if k in memo: return memo[k]
    op = e[0]
    if op == 'var': r = z[e[1]] if D < 5 else lift(z[e[1]], 5)
    elif op == 'x': r = x if D < 5 else lift(x, 5)
    elif op == 'y': r = y if D < 5 else lift(y, 5)
    elif op == 'cst': r = constant(e[1], D)
    elif op == 'add': r = p_add(exact(e[1], D, z, x, y, memo), exact(e[2], D, z, x, y, memo))
    elif op == 'sub': r = p_sub(exact(e[1], D, z, x, y, memo), exact(e[2], D, z, x, y, memo))
    elif op == 'mul': r = p_mul(exact(e[1], D, z, x, y, memo), exact(e[2], D, z, x, y, memo), D)
    elif op == 'sq':
        t = exact(e[1], D, z, x, y, memo); r = p_mul(t, t, D)
    elif op == 'cb':
        t = exact(e[1], D, z, x, y, memo); r = p_mul(p_mul(t, t, D), t, D)
    elif op == 'sci':
        t = exact(e[2], D, z, x, y, memo)
        r = ([(e[1] * c[0], e[1] * c[1]) for c in t[0]], abs(e[1]) * t[1]) if D == 2 else p_mul(constant((e[1] * SC, 0), D), t, D)
    else:
        t = exact(e[1], D, z, x, y, memo)
        if op == 'neg': r = ([(-c[0], -c[1]) for c in t[0]], t[1])
        elif op == 'half': r = ([(c[0] // 2, c[1] // 2) for c in t[0]], ceil_div(t[1], 2) + ROUND_HALF[D])
        elif op == 'mulI': r = ([(-c[1], c[0]) for c in t[0]], t[1])
        elif op == 'conj': r = ([(c[0], -c[1]) for c in t[0]], t[1])
        else: raise ValueError(op)
    memo[k] = r
    return r


class Number(complex):
    """a complex number whose product is formed by two products and one sum, each rounded; only used where Python's own is not"""
    __slots__ = ()
    def __mul__(a, b): return Number(a.real * b.real - a.imag * b.imag, a.real * b.imag + a.imag * b.real)
    def __add__(a, b): return Number(a.real + b.real, a.imag + b.imag)
    def __sub__(a, b): return Number(a.real - b.real, a.imag - b.imag)
    def __neg__(a): return Number(-a.real, -a.imag)


def plain_products():
    """does Python on this computer round the two products of a complex product one by one? (On some processors the compiler fuses them.)"""
    x, y = 0.1, 0.7
    for _ in range(40):
        x, y = 3.9 * x * (1 - x), 3.8 * y * (1 - y)
        a, b = complex(x, y), complex(y, x * x)
        if a * b != complex(a.real * b.real - a.imag * b.imag, a.real * b.imag + a.imag * b.real): return False
    return True


if plain_products(): Number = complex  # noqa: F811


def at_point(e, w, x, y, memo):
    """the value at a point; x, y and w[i] are Numbers"""
    k = id(e)
    if k in memo: return memo[k]
    op = e[0]
    if op == 'var': r = w[e[1]]
    elif op == 'x': r = x
    elif op == 'y': r = y
    elif op == 'cst': r = Number(e[1][0] / SC, e[1][1] / SC)
    elif op == 'add': r = at_point(e[1], w, x, y, memo) + at_point(e[2], w, x, y, memo)
    elif op == 'sub': r = at_point(e[1], w, x, y, memo) - at_point(e[2], w, x, y, memo)
    elif op == 'neg': r = -at_point(e[1], w, x, y, memo)
    elif op == 'mul': r = at_point(e[1], w, x, y, memo) * at_point(e[2], w, x, y, memo)
    else:
        t = at_point(e[2] if op == 'sci' else e[1], w, x, y, memo)
        if op == 'sq': r = t * t
        elif op == 'cb': r = t * (t * t)
        elif op == 'sci': r = Number(e[1] * t.real, e[1] * t.imag)
        elif op == 'half': r = Number(0.5 * t.real, 0.5 * t.imag)
        elif op == 'mulI': r = Number(-t.imag, t.real)
        elif op == 'conj': r = Number(t.real, -t.imag)
        else: raise ValueError(op)
    memo[k] = r
    return r


def cubic_product(a, b):
    a0, a1, a2, a3, a4, a5, a6, a7, a8, a9 = a
    b0, b1, b2, b3, b4, b5, b6, b7, b8, b9 = b
    return [
        a0 * b0,
        a0 * b1 + a1 * b0,
        a0 * b2 + a2 * b0,
        a0 * b3 + a1 * b1 + a3 * b0,
        a0 * b4 + a1 * b2 + a2 * b1 + a4 * b0,
        a0 * b5 + a2 * b2 + a5 * b0,
        a0 * b6 + a1 * b3 + a3 * b1 + a6 * b0,
        a0 * b7 + a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1 + a7 * b0,
        a0 * b8 + a1 * b5 + a2 * b4 + a4 * b2 + a5 * b1 + a8 * b0,
        a0 * b9 + a2 * b5 + a5 * b2 + a9 * b0,
    ]


def on_cubics(e, z, x, y, memo):
    """the expression on cubic polynomials in (u, v), ten coefficients each"""
    k = id(e)
    if k in memo: return memo[k]
    op = e[0]
    if op == 'var': r = z[e[1]]
    elif op == 'x': r = x
    elif op == 'y': r = y
    elif op == 'cst': r = [Number(e[1][0] / SC, e[1][1] / SC)] + [Number(0, 0)] * 9
    elif op == 'add': r = [a + b for a, b in zip(on_cubics(e[1], z, x, y, memo), on_cubics(e[2], z, x, y, memo))]
    elif op == 'sub': r = [a - b for a, b in zip(on_cubics(e[1], z, x, y, memo), on_cubics(e[2], z, x, y, memo))]
    elif op == 'mul': r = cubic_product(on_cubics(e[1], z, x, y, memo), on_cubics(e[2], z, x, y, memo))
    else:
        t = on_cubics(e[2] if op == 'sci' else e[1], z, x, y, memo)
        if op == 'neg': r = [-a for a in t]
        elif op == 'sq': r = cubic_product(t, t)
        elif op == 'cb': r = cubic_product(cubic_product(t, t), t)
        elif op == 'sci': r = [Number(e[1] * a.real, e[1] * a.imag) for a in t]
        elif op == 'half': r = [Number(0.5 * a.real, 0.5 * a.imag) for a in t]
        elif op == 'mulI': r = [Number(-a.imag, a.real) for a in t]
        elif op == 'conj': r = [Number(a.real, -a.imag) for a in t]
        else: raise ValueError(op)
    memo[k] = r
    return r


MIRROR = [0, 1, 3, 2, 5, 4, 6]   # complex conjugation maps unknown i of a zero to unknown MIRROR[i] of its mirror image


class Chart:
    """rows = the seven equations; kills = (expression, test): a test that holds shows that no positive masses belong to the zero;
    nonzero = two factors that must not vanish when the zero is its own mirror image (kind 3)"""

    def __init__(self, rows, kills, mirror, nonzero):
        self.rows, self.kills, self.mirror, self.nonzero = rows, kills, mirror, nonzero
        self.jac = [[derivative(j, rows[i]) for j in range(7)] for i in range(7)]

    def J(self, w, x, y):
        """the matrix of derivatives at a point, as rows of pairs"""
        m = {}
        x, y = Number(x, 0), Number(y, 0)
        v = [[at_point(e, w, x, y, m) for e in row] for row in self.jac]
        return [[(a.real, a.imag) for a in row] for row in v]

    def F3(self, z, x, y):
        """the seven equations on cubic polynomials"""
        m = {}
        return [on_cubics(r, z, x, y, m) for r in self.rows]


def kill_tests(k2, k3, kg):
    return [(k2, 0), (k2, 1), (k3, 0), (k3, 1), (k2, 2), (k3, 2), (kg, 3)]


def chart_1(turned):
    h, u, a, b, c, d, e = (var(i) for i in range(7))
    if turned:
        h, a, b, e = mulI(h), neg(mulI(a)), neg(mulI(b)), neg(mulI(e))
    h2, h3 = sq(h), cb(h)
    g0 = add(mul(mul(sq(a), sub(I_, PX)), sub(mul(I_, h2), ONE)), FOUR)
    g1 = add(mul(mul(sq(b), sub(NI, PX)), sub(mul(NI, h2), ONE)), FOUR)
    g2 = add(mul(mul(sq(c), sub(I_, PY)), sub(I_, u)), FOUR)
    g3 = add(mul(mul(sq(d), sub(NI, PY)), sub(NI, u)), FOUR)
    g4 = add(mul(mul(sq(e), sub(PX, PY)), sub(ONE, mul(u, h2))), FOUR)
    im = mulI(sub(PY, mul(h2, mul(PX, u))))
    base = add(ONE, mul(h2, sub(sub(PY, PX), u)))
    e1, e0 = half(add(base, im)), half(sub(base, im))
    a3, b3, c3, d3, f3 = cb(a), cb(b), cb(c), cb(d), cb(e)
    g5 = sub(mul(e1, sub(mul(h3, a3), c3)), mul(e0, sub(mul(h3, b3), d3)))
    g6 = sub(mul(im, sub(mul(a3, d3), f3)), mul(sub(mul(e1, a3), mul(e0, b3)), add(sub(d3, ONE), mul(h3, sub(a3, f3)))))
    n = sub(mul(e1, a3), mul(e0, b3))
    m = sub(im, mul(h3, n))
    n2, d2 = mul(sub(u, PY), m), mul(e1, sub(mul(im, a3), n))
    n3, d3_ = mul(sub(mul(PX, h2), ONE), m), mul(e1, sub(mul(im, c3), mul(h3, n)))
    k2 = mul(mul(n2, conj(d2)), mul(h, sq(conj(h))))
    k3 = mul(n3, conj(d3_))
    kg = sub(mul(k3, sub(PY, PX)), sci(2, mul(PX, mul(d3_, conj(d3_)))))
    return Chart([g0, g1, g2, g3, g4, g5, g6], kill_tests(k2, k3, kg), MIRROR, [e0, e1])


def chart_2(turned, more=False):
    """more: six further tests for the masses"""
    h, u, a, b, c, d, e = (var(i) for i in range(7))
    if turned:
        h, c, d, e = mulI(h), neg(mulI(c)), neg(mulI(d)), neg(mulI(e))
    h2, h3 = sq(h), cb(h)
    g0 = add(mul(mul(sq(a), sub(I_, PX)), sub(I_, u)), FOUR)
    g1 = add(mul(mul(sq(b), sub(NI, PX)), sub(NI, u)), FOUR)
    g2 = add(mul(mul(sq(c), sub(I_, PY)), sub(mul(I_, h2), ONE)), FOUR)
    g3 = add(mul(mul(sq(d), sub(NI, PY)), sub(mul(NI, h2), ONE)), FOUR)
    g4 = add(mul(mul(sq(e), sub(PX, PY)), sub(mul(u, h2), ONE)), FOUR)
    im = mulI(sub(mul(PY, mul(h2, u)), PX))
    base = sub(mul(h2, add(sub(u, PX), PY)), ONE)
    f1, f0 = half(add(base, im)), half(sub(base, im))
    a3, b3, c3, d3, e3 = cb(a), cb(b), cb(c), cb(d), cb(e)
    g5 = sub(mul(f1, sub(a3, mul(h3, c3))), mul(f0, sub(b3, mul(h3, d3))))
    g6 = sub(sub(mul(im, sub(mul(a3, d3), e3)), mul(sub(mul(f1, a3), mul(f0, b3)), sub(d3, e3))), mul(sub(a3, ONE), sub(mul(f1, c3), mul(f0, d3))))
    n = sub(mul(f1, a3), mul(f0, b3))
    m = sub(im, n)
    n2, d2 = mul(sub(ONE, mul(PY, h2)), m), mul(f1, sub(mul(im, a3), n))
    n3, d3_ = mul(sub(PX, u), m), mul(f1, sub(mul(im, mul(h3, c3)), n))
    k2 = mul(n2, conj(d2))
    k3 = mul(mul(n3, conj(d3_)), h2)
    kg = sub(mul(k3, sub(PY, PX)), sci(2, mul(PX, mul(d3_, conj(d3_)))))
    kills = kill_tests(k2, k3, kg)
    if more:
        q2 = mul(mul(sub(ONE, mul(PY, h2)), sub(ONE, mul(h3, d3))), conj(mul(f1, sub(a3, mul(h3, e3)))))
        q3 = mul(mul(mul(h2, sub(PX, u)), sub(ONE, b3)), conj(mul(f1, mul(h3, sub(c3, e3)))))
        kills += [(q2, 0), (q2, 1), (q3, 0), (q3, 1), (q2, 2), (q3, 2)]
    return Chart([g0, g1, g2, g3, g4, g5, g6], kills, MIRROR, [f0, f1])


def mass_tests(n2, n3, t2, t3, t):
    """tests for the ratio of two masses and for each of them against a third quantity t (t2, t3 = n2, n3 times a real factor)"""
    r, q2, q3 = mul(n2, conj(n3)), mul(t2, conj(t)), mul(t3, conj(t))
    qg = sub(mul(q3, sub(PY, PX)), sci(2, mul(PX, mul(t, conj(t)))))
    return [(q, k) for q in (r, q2, q3) for k in (0, 1, 2)] + [(qg, 3)]


def chart_3(kind):
    """kind '' (no mirror test), 'S' (with it), 'K' (tests of the masses times powers of two), 'R' (other tests of the masses, with the mirror test)"""
    h, r, a, b, c, d, e = (var(i) for i in range(7))
    h2 = sq(h)
    g0 = add(mul(mul(sq(a), sub(I_, PX)), sub(mul(I_, h2), ONE)), FOUR)
    g1 = add(mul(mul(sq(b), sub(NI, PX)), sub(mul(NI, h2), ONE)), FOUR)
    g2 = add(mul(mul(sq(c), sub(I_, PY)), sub(mul(I_, h2), r)), FOUR)
    g3 = add(mul(mul(sq(d), sub(NI, PY)), sub(mul(NI, h2), r)), FOUR)
    g4 = add(mul(mul(sq(e), sub(PX, PY)), sub(ONE, r)), FOUR)
    base = add(sub(ONE, r), mul(h2, sub(PY, PX)))
    im = mulI(sub(PY, mul(PX, r)))
    f1, f0 = half(add(base, im)), half(sub(base, im))
    a3, b3, c3, d3, e3 = cb(a), cb(b), cb(c), cb(d), cb(e)
    g5 = sub(mul(f1, sub(a3, c3)), mul(f0, sub(b3, d3)))
    h3 = cb(h)
    g6 = sub(mul(im, sub(mul(mul(h3, a3), d3), e3)), mul(sub(mul(f1, a3), mul(f0, b3)), sub(mul(h3, sub(add(a3, d3), e3)), ONE)))
    n = sub(mul(f1, a3), mul(f0, b3))
    m = sub(im, mul(h3, n))
    d2, d3_ = mul(f1, sub(mul(im, a3), n)), mul(f1, sub(mul(im, c3), n))
    if kind == 'K':
        m, hs = sci(2 ** 26, m), sci(2 ** 8, h)
        f = mul(sq(sq(conj(hs))), hs)
        last = sci(2 ** 3, mul(PX, mul(mul(d3_, conj(d3_)), sq(sq(mul(hs, conj(hs)))))))
    else:
        f = mul(sq(sq(conj(h))), h)
        last = sci(2, mul(PX, mul(mul(d3_, conj(d3_)), sq(sq(mul(h, conj(h)))))))
    k2 = mul(mul(mul(sub(r, mul(PY, h2)), m), conj(d2)), f)
    k3 = mul(mul(mul(sub(mul(PX, h2), ONE), m), conj(d3_)), f)
    kg = sub(mul(k3, sub(PY, PX)), last)
    s = kind in ('S', 'R')
    kills = kill_tests(k2, k3, kg)
    if kind == 'R':
        n2, n3 = mul(sub(r, mul(PY, h2)), sub(d3, c3)), mul(sub(mul(PX, h2), ONE), sub(b3, a3))
        kills = mass_tests(n2, n3, n2, n3, sub(mul(f1, sub(e3, c3)), mul(f0, sub(e3, d3))))
    return Chart([g0, g1, g2, g3, g4, g5, g6], kills, MIRROR if s else [], [f0, f1] if s else [])


def chart_5(kind):
    """kind '' (the usual tests of the masses), 'R' and 'S' (more of them)"""
    w2 = add(var(0), var(1))
    a = add(sub(var(0), PX), PY)
    b = sub(mul(PY, w2), mul(PX, var(1)))
    d0, d1 = half(sub(a, mulI(b))), half(add(a, mulI(b)))
    ea, eb, ec, ed = cb(var(2)), cb(var(3)), cb(var(4)), cb(var(5))
    n = sub(mul(d1, ea), mul(d0, eb))
    ib = mulI(b)
    g0 = add(mul(sq(var(2)), mul(sub(I_, PX), sub(I_, w2))), FOUR)
    g1 = add(mul(sq(var(3)), mul(sub(NI, PX), sub(NI, w2))), FOUR)
    g2 = add(mul(sq(var(4)), mul(sub(I_, PY), sub(I_, var(1)))), FOUR)
    g3 = add(mul(sq(var(5)), mul(sub(NI, PY), sub(NI, var(1)))), FOUR)
    g4 = sub(mul(sub(PY, PX), var(0)), sci(4, sq(var(6))))
    g5 = sub(mul(d1, sub(ea, ec)), mul(d0, sub(eb, ed)))
    g6 = add(sub(n, ib), mul(cb(var(6)), sub(mul(ib, mul(ea, ed)), mul(n, sub(add(ea, ed), ONE)))))
    n2, k2d = mul(sub(var(1), PY), sub(ib, n)), mul(d1, sub(mul(ib, ea), n))
    n3, k3d = mul(sub(PX, w2), sub(ib, n)), mul(d1, sub(mul(ib, ec), n))
    k2, k3 = mul(n2, conj(k2d)), mul(n3, conj(k3d))
    kg = sub(mul(k3, sub(PY, PX)), sci(2, mul(PX, mul(k3d, conj(k3d)))))
    kills = kill_tests(k2, k3, kg)
    if kind:
        f2, f3, q3 = sub(var(1), PY), sub(PX, w2), cb(var(6))
        m2, m3 = mul(f2, sub(ed, ec)), mul(f3, sub(eb, ea))
        kills += mass_tests(m2, m3, mul(q3, m2), mul(q3, m3), sub(mul(d1, sub(ONE, mul(ec, q3))), mul(d0, sub(ONE, mul(ed, q3)))))
    if kind == 'S':
        for f, one, other, d in ((f2, ed, ea, d1), (f3, eb, ec, d1), (f2, ec, eb, d0), (f3, ea, ed, d0)):
            k = mul(mul(q3, mul(f, sub(ONE, one))), conj(mul(d, sub(mul(other, q3), ONE))))
            kills += [(k, 0), (k, 1), (k, 2)]
    return Chart([g0, g1, g2, g3, g4, g5, g6], kills, MIRROR, [d0, d1])


def chart_6():
    """near a pole: s^2 = the inverse of a large quantity, W2 = i + s^2 a, W3 = i + s^2 b"""
    a, b, u, v, c, d, s = (var(i) for i in range(7))
    n2i = cst((0, -2 * SC))
    s2 = sq(s)
    W2, W3, ab = add(I_, mul(s2, a)), add(I_, mul(s2, b)), sub(a, b)
    xab = sub(mul(PY, a), mul(PX, b))
    d1 = half(add(ab, mulI(xab)))
    d0 = add(sub(PY, PX), mul(s2, half(sub(ab, mulI(xab)))))
    ib = add(sub(PX, PY), mul(s2, mulI(xab)))
    u3, v3, c3, d3 = cb(u), cb(v), cb(c), cb(d)
    n = sub(mul(d1, u3), mul(s, mul(d0, v3)))
    g0 = sub(FOUR, mul(sq(u), mul(sub(I_, PX), a)))
    g1 = add(mul(sq(v), mul(sub(NI, PX), sub(n2i, mul(s2, a)))), FOUR)
    g2 = sub(FOUR, mul(sq(c), mul(sub(I_, PY), b)))
    g3 = add(mul(sq(d), mul(sub(NI, PY), sub(n2i, mul(s2, b)))), FOUR)
    g4 = sub(mul(sub(PY, PX), ab), FOUR)
    g5 = sub(mul(d1, sub(u3, c3)), mul(s, mul(d0, sub(v3, d3))))
    g6 = add(mul(n, sub(ONE, u3)), mul(s, sub(mul(ib, sub(mul(u3, d3), ONE)), mul(s2, mul(n, sub(d3, ONE))))))
    m = sub(mul(s, ib), n)
    k2 = mul(mul(sub(W3, PY), m), conj(mul(d1, sub(mul(ib, u3), mul(s2, n)))))
    t3 = mul(d1, sub(mul(ib, c3), mul(s2, n)))
    k3 = mul(mul(sub(PX, W2), m), conj(t3))
    kg = sub(mul(k3, sub(PY, PX)), sci(2, mul(PX, mul(t3, conj(t3)))))
    return Chart([g0, g1, g2, g3, g4, g5, g6], kill_tests(k2, k3, kg), [], [d0, d1])


def chart_8(short):
    """two far bodies at once: U3, T, h, b, G, d, E with U2 = G U3 - h T, W2 = i + h^2 U2, W3 = i + h^2 U3; short = rows without products that cancel"""
    U3, T, h, b, G, d, E = (var(i) for i in range(7))
    gu, ht, h2 = mul(G, U3), mul(h, T), sq(h)
    U2 = sci(1, sub(gu, ht))
    w2, w3 = mul(h2, U2), mul(h2, U3)
    W2, W3 = add(I_, w2), add(I_, w3)
    A, B = add(sub(sub(w2, w3), PX), PY), sub(mul(PY, W2), mul(PX, W3))
    d0 = half(sub(A, mulI(B)))
    g0 = sub(FOUR, mul(sub(I_, PX), U2))
    g1 = add(mul(sq(b), mul(sub(NI, PX), sub(NI, W2))), FOUR)
    g2 = sub(FOUR, mul(sq(G), mul(sub(I_, PY), U3)))
    g3 = add(mul(sq(d), mul(sub(NI, PY), sub(NI, W3))), FOUR)
    g4 = add(mul(sq(E), mul(sub(PX, PY), sub(U2, U3))), FOUR)
    sg = mulI(sci(2, mul(sub(sci(2, gu), ht), T)))
    kp = mul(sq(G), mul(U2, U3))
    ka = mul(kp, d0)
    b3, d3, G3, E3, h3 = cb(b), cb(d), cb(G), cb(E), cb(h)
    g5 = sub(mul(sg, sub(ONE, G3)), mul(ka, sub(b3, d3)))
    last = add(sub(ONE, E3), mul(h3, sub(d3, ONE)))
    g6 = sub(mul(sub(mul(h3, sg), ka), sub(d3, E3)), mul(sub(sg, mul(ka, b3)), last))
    m = add(mul(sub(h3, ONE), sg), mul(ka, sub(b3, ONE)))
    k2 = mul(mul(sub(W3, PY), m), conj(mul(mul(sg, d0), sub(mul(b3, h3), ONE))))
    t3 = add(mul(h3, mul(sub(G3, ONE), sq(sg))), mul(sg, mul(ka, sub(mul(b3, h3), G3))))
    k3 = mul(mul(kp, mul(sub(PX, W2), m)), conj(t3))
    kg = sub(mul(k3, sub(PY, PX)), sci(2, mul(PX, mul(t3, conj(t3)))))
    rows = [g0, g1, g2, g3, g4, g5, g6]
    if short:
        ix, iy, jx, jy = sub(I_, PX), sub(I_, PY), add(I_, PX), add(I_, PY)
        yg = mul(iy, sq(G))
        r6 = sub(mul(sub(mul(h3, sub(b3, d3)), sub(ONE, G3)), sub(d3, E3)), mul(sub(sub(b3, d3), mul(b3, sub(ONE, G3))), last))
        rows = [sub(sci(4, sub(ix, mul(iy, G))), mul(mul(ix, iy), mul(G, ht))),
                add(mul(mul(sq(b), jx), add(mulI(sci(2, ix)), sci(4, h2))), sci(4, ix)),
                g2,
                add(mul(mul(sq(d), jy), add(mulI(sci(2, yg)), sci(4, h2))), sci(4, yg)),
                add(mul(sq(E), mul(sub(PX, PY), sub(yg, ix))), mul(ix, yg)),
                sub(mulI(mul(mul(T, add(ix, mul(iy, G))), sub(ONE, G3))), sci(2, mul(mul(G, d0), sub(b3, d3)))),
                mul(d0, r6)]
    return Chart(rows, kill_tests(k2, k3, kg), [], [])


def bent(ch, numbers):
    """the same equations with y replaced by y + (m0 + m1 y + m2 s) s, s = x - c"""
    m0, m1, m2, c = (cst((m, 0)) for m in numbers)
    s = sub(PX, c)
    line = add(PY, mul(add(add(m0, mul(m1, PY)), mul(m2, s)), s))
    done = {}

    def put(e):
        if id(e) not in done:
            done[id(e)] = line if e == PY else (e if e[0] in ('var', 'x', 'cst') else (e[0], e[1], put(e[2])) if e[0] == 'sci' else (e[0],) + tuple(put(q) for q in e[1:]))
        return done[id(e)]
    return Chart([put(r) for r in ch.rows], [(put(e), k) for e, k in ch.kills], ch.mirror, [put(e) for e in ch.nonzero])


CHARTS = {'E1': lambda: chart_1(False), 'E1N': lambda: chart_1(True), 'E2': lambda: chart_2(False), 'E2N': lambda: chart_2(True),
          'E2Q': lambda: chart_2(False, True),
          'E3': lambda: chart_3(''), 'E3S': lambda: chart_3('S'), 'E3K': lambda: chart_3('K'), 'E3R': lambda: chart_3('R'),
          'E5': lambda: chart_5(''), 'E5R': lambda: chart_5('R'), 'E5S': lambda: chart_5('S'), 'E6': chart_6,
          'E8': lambda: chart_8(False), 'E8R': lambda: chart_8(True)}
_made = {}


def chart(name, bend=''):
    k = (name, bend)
    if k not in _made: _made[k] = bent(chart(name), [int(m) for m in bend.split()[:4]]) if bend else CHARTS[name]()
    return _made[k]


# ---------------------------------------------------------------- 3. the numbers of a tile in double precision
def to_int(x):
    """x * 2^80, rounded"""
    if x == 0.0: return 0
    m, e = math.frexp(x)
    mi, sh = int(round(m * (1 << 53))), e + 27
    return mi << sh if sh >= 0 else (mi + (1 << (-sh - 1))) >> (-sh)


def pair(z):
    return to_int(z.real), to_int(z.imag)


def polynomials(ch, box, w, own_mirror, sky):
    """box = (centre x, half width, centre y, half width) in units of 2^-80, w = the zero at the centre: the cubic of the zero and the
    inverse of the derivative as a linear function of (u, v): 70 + 147 pairs of integers"""
    xc, hx, yc, hy = [b / SC for b in box]
    none = Number(0, 0)
    Y0 = inverse(ch.J(w, xc, yc), sky)
    x, y = [Number(xc, 0), Number(hx, 0)] + [none] * 8, [Number(yc, 0), none, Number(hy, 0)] + [none] * 7
    z = [[a] + [none] * 9 for a in w]
    for degree in ((1, 2), (3, 4, 5), (6, 7, 8, 9)):
        F = ch.F3(z, x, y)
        for m in degree:
            step = times(Y0, [(f[m].real, f[m].imag) for f in F], sky)
            for i in range(7): z[i][m] = z[i][m] - Number(*step[i])
    for _ in range(2):
        step = product(Y0, [[(a.real, a.imag) for a in f] for f in ch.F3(z, x, y)], sky)
        z = [[w[i]] + [z[i][m] - Number(*step[i][m]) for m in range(1, 10)] for i in range(7)]
    if own_mirror:
        z = [[Number(0.5 * (a.real + b.real), 0.5 * (a.imag - b.imag)) for a, b in zip(z[i], z[ch.mirror[i]])] for i in range(7)]
    rows = [[(a.real, a.imag) for a in p] for p in z]

    def J(u, v):
        u2, uv, v2 = u * u, u * v, v * v
        p = times(rows, [(c, 0.0) for c in (1.0, u, v, u2, uv, v2, u2 * u, u2 * v, u * v2, v2 * v)], sky)
        return ch.J([Number(*a) for a in p], xc + hx * u, yc + hy * v)

    def slope(A, B):
        """- Y0 (A - B) / 2h Y0"""
        D = [[((a[0] - b[0]) * r, (a[1] - b[1]) * r) for a, b in zip(p, q)] for p, q in zip(A, B)]
        return [[(-a, -b) for a, b in row] for row in product(product(Y0, D, sky), Y0, sky)]
    h = 1e-6
    r = 1.0 / (2 * h)
    Y1, Y2 = slope(J(h, 0), J(-h, 0)), slope(J(0, h), J(0, -h))
    return [pair(a) for p in z for a in p] + [(to_int(a[i][j][0]), to_int(a[i][j][1])) for i in range(7) for j in range(7) for a in (Y0, Y1, Y2)]


def last_place(n):
    """the unit of the last place of a double with this value (times 2^80)"""
    return 1 << max(0, abs(n).bit_length() - 53)


def corrected(numbers, changes):
    """changes = (place, units of the last place): where a part of the zero is smaller than 2^-27, its last digits are lost in the
    whole number, and one or the other of the 434 numbers that follow from it is one unit off, or many are where the zero is nearly
    its own mirror image (places 434 to 440: the seven weights); (place, number, True) = the number itself"""
    flat = [n for c in numbers for n in c]
    for i, d, *whole in changes:
        if i < 434: flat[i] = d if whole else flat[i] + d * last_place(flat[i])
    c = list(zip(flat[0::2], flat[1::2]))
    return [(c[10 * i:10 * i + 10], 0) for i in range(7)], [[tuple(c[70 + 21 * i + 3 * j + k] for k in range(3)) for j in range(7)] for i in range(7)]


# ---------------------------------------------------------------- 4. the two radii and the seven weights, in whole numbers
def radii_and_weights(ch, box, z, Y, w, kind, sky, changes=()):
    """the first radii that pass the Lean test (this function repeats the test in Python): (narrow, wide, weights)"""
    xc, hx, yc, hy = box
    zero = (0, 0)
    x3, y3 = ([(xc, 0), (hx, 0)] + [zero] * 8, 0), ([(yc, 0), zero, (hy, 0)] + [zero] * 7, 0)
    x2, y2 = ([(xc, 0), (hx, 0)] + [zero] * 4, 0), ([(yc, 0), zero, (hy, 0)] + [zero] * 3, 0)
    m3, m5 = {}, {}
    f = [exact(ch.rows[i], 3, z, x3, y3, m3) for i in range(5)] + [exact(ch.rows[i], 5, z, x3, y3, m5) for i in (5, 6)]
    defect = []
    for r in Y:
        s = p_mul_linear(r[0], f[0], 3)
        for k in range(1, 5): s = p_add(s, p_mul_linear(r[k], f[k], 3))
        s = p_add(lift(s, 5), p_add(p_mul_linear(r[5], f[5], 5), p_mul_linear(r[6], f[6], 5)))
        defect.append(size(s, 5))
    if max(defect) > SC << 100: return None

    def attempt(sc):
        if not all(s > 0 for s in sc): return None, None
        alpha = max(ceil_div(defect[i] * SC, sc[i]) for i in range(7))
        last = None
        for factor in (65, 42, 30, 23):
            wide = max((alpha * factor) // 10 + (1 << 24), 1 << 28)
            tube = [to_degree_2(z[i], wide * sc[i] // SC) for i in range(7)]
            memo = {}
            J = [[exact(ch.jac[i][j], 2, tube, x2, y2, memo) for j in range(7)] for i in range(7)]
            rho, M, bad = [], [[0.0] * 7 for _ in range(7)], False
            for i in range(7):
                total = 0
                for c in range(7):
                    q = p_mul_linear(Y[i][0], J[0][c], 2)
                    for k in range(1, 7): q = p_add(q, p_mul_linear(Y[i][k], J[k][c], 2))
                    if c == i: q = p_sub(constant((SC, 0), 2), q)
                    n = size(q, 2)
                    if n > SC << 200: return None, None
                    M[i][c] = n / SC + 1e-18
                    total += ceil_div(n * sc[c], sc[i])
                bad = bad or 100 * total >= 60 * SC
                rho.append(total)
            if bad:
                last = M
                continue
            need = 1 << 22
            for i in range(7):
                low = ceil_div((defect[i] + 2) * SC, SC - rho[i]) + 4
                need = max(need, ceil_div((low + 2) * SC, sc[i]))
            narrow = max(need + need // 20 + 64, 1 << 24)
            good = True
            for i in range(7):
                rw, rl, rn = wide * sc[i] // SC, narrow * sc[i] // SC, ceil_div(narrow * sc[i], SC)
                if not (10 < rw and 0 < rl and 100 * rn < 70 * rw and 100 * rho[i] < 60 * SC
                        and 100 * (defect[i] + ceil_div(rho[i] * rw, SC)) < 85 * rw and defect[i] + ceil_div(rho[i] * rl, SC) < rl):
                    good = False
                    break
            if not good: continue
            if kind == '0':
                near = [to_degree_2(z[i], ceil_div(narrow * sc[i], SC)) for i in range(7)]
                memo = {}

                def holds(e, k):
                    p = exact(e, 2, near, x2, y2, memo)
                    return [lambda: range_im(p)[0] > 0, lambda: range_im(p)[1] < 0, lambda: range_re(p)[1] < 0, lambda: range_re(p)[0] > 0][k]()
                if not any(holds(e, k) for e, k in ch.kills): return None, None
            elif kind == '3':
                memo = {}
                for e in ch.nonzero:
                    p = exact(e, 2, tube, x2, y2, memo)
                    if not 0 < max(abs(p[0][0][0]), abs(p[0][0][1])) - (sum(radii(p, 2)[1:]) + p[1]): return None, None
                good = True
                for i in range(7):
                    j = ch.mirror[i]
                    gap = size(p_sub(([(c[0], -c[1]) for c in z[j][0]], z[j][1]), z[i]), 3)
                    if not gap + ceil_div(narrow * sc[j], SC) < wide * sc[i] // SC: good = False; break
                if not good: continue
            return (narrow, wide, list(sc)), None
        return None, last

    radii_and_weights.second = None
    first = [max(modulus(w[k]), 1e-3) for k in range(7)]
    found, M = attempt([max(1, to_int(s)) for s in first])
    if found or M is None: return found
    d = [a / SC for a in defect]
    dn, v = length(d, sky) + 1e-30, first
    for _ in range(10):
        f = length(v, sky) / dn
        v = [a + 0.3 * b * f for a, b in zip(real_times(M, v), d)]
        n = length(v, sky)
        if n > 0: v = [a / n for a in v]
    mid = sorted(v)[3]
    v = [min(max(a, mid * 1e-3), mid * 1e3) for a in v]
    sc = [max(1, to_int(s)) for s in v]
    radii_and_weights.second = list(sc)
    for i, d, *whole in changes:
        if i >= 434: sc[i - 434] = d if whole else sc[i - 434] + d * last_place(sc[i - 434])
    return attempt(sc)[0]


# ---------------------------------------------------------------- 5. the texts
# a form (data/forms.json) = the lines that all files of one kind have in common, with @M@ for the name of the module, @N@ for the
# name of the tree, @k@ for the number of the tile, @FILES@ for the imports of the files of tiles; proofs = the lines behind a tile,
# chart_file = the file of a bent chart, test = what the test says of a tile T, leaf_more / cut_more = a further line for every tile / every cut of the tree
def t_complex(c): return '{ re := %d, im := %d }' % c


def t_tile(box, z, Y, narrow, wide, sc, kind):
    zs = ', '.join('z%d := { %s, e := %d }' % (i, ', '.join('a%d := %s' % (k, t_complex(p[0][k])) for k in range(10)), p[1]) for i, p in enumerate(z))
    ys = ', '.join('Y%d := { %s }' % (i, ', '.join('r%d := { a0 := %s, a1 := %s, a2 := %s }' % ((j,) + tuple(t_complex(c) for c in t)) for j, t in enumerate(r))) for i, r in enumerate(Y))
    return ('{ x2c := %d, hw2 := %d, x3c := %d, hw3 := %d,\n' % tuple(box) + '  zCub := { %s },\n  %s,\n' % (zs, ys) + '  rCert := %d, rTube := %d,\n' % (narrow, wide)
            + '  %s, killKind := %d }' % (', '.join('sc%d := %d' % (i, s) for i, s in enumerate(sc)), kind))


def parse_shape(s):
    """'x' / 'y' = cut into halves by a line x = const / y = const (then the two halves), 'X<number>;' / 'Y<number>;' = cut at that number;
    '0' / '3' = a tile of that kind, 'n' = a tile of kind 0 whose masses are excluded by another test than the usual ones"""
    at = 0

    def node():
        nonlocal at
        c = s[at]; at += 1
        if c in '03n': return (c,)
        if c in 'XY':
            e = s.index(';', at); mid = int(s[at:e]); at = e + 1
        else: mid = None
        first = node()
        return (c.lower(), mid, first, node())
    t = node()
    if at != len(s): raise ValueError('shape')
    return t


def spread(shape, box):
    """nodes in the order of the names n0, n1, ..: ('leaf', number of the tile, box) or ('x' / 'y', middle, first, second, box); tiles = (centre, half width, .., kind)"""
    nodes, tiles = [], []

    def walk(t, a, b, c, d):
        i = len(nodes); nodes.append(None)
        if len(t) == 1:
            nodes[i] = ('leaf', len(tiles), (a, b, c, d)); tiles.append((((a + b) // 2, (b - a) // 2, (c + d) // 2, (d - c) // 2), t[0]))
        elif t[0] == 'x':
            m = (a + b) // 2 if t[1] is None else t[1]
            l = walk(t[2], a, m, c, d); r = walk(t[3], m, b, c, d); nodes[i] = ('x', m, l, r, (a, b, c, d))
        else:
            m = (c + d) // 2 if t[1] is None else t[1]
            l = walk(t[2], a, b, c, m); r = walk(t[3], a, b, m, d); nodes[i] = ('y', m, l, r, (a, b, c, d))
        return i
    walk(shape, *box)
    return nodes, tiles


def tiles_text(form, name, last, tile_texts, choice, head=0):
    """a file of tiles; choice[k] = which of the proofs of the form stands behind tile k, head = which of the heads stands above"""
    out = [form['tiles_head'][head]]
    for k, t in enumerate(tile_texts): out += ['noncomputable def t%d : TileCert :=\n' % k, t, form['proofs'][choice[k]].replace('@k@', str(k))]
    return ''.join(out + [form['tiles_tail']]).replace('@M@', name + '.' + last).replace('@N@', name)


def tree_text(form, name, box, nodes, per_file, side=()):
    """side = the two ends in y, for a bent chart (there the box of the tree is a box in x and t)"""
    n_tiles = sum(1 for n in nodes if n[0] == 'leaf')
    files = ['%s.S%03d' % (name, s) for s in range((n_tiles + per_file - 1) // per_file)]
    tile = lambda k: '%s.t%d' % (files[k // per_file], k % per_file)
    order = []

    def post(i):
        if nodes[i][0] != 'leaf': post(nodes[i][2]); post(nodes[i][3])
        order.append(i)
    post(0)
    names = ('xLo', 'xHi', 'yLo', 'yHi') + (('tLo', 'tHi') if side else ())
    out = ['noncomputable def %s : Int := %d' % (a, b) for a, b in zip(names, box[:2] + tuple(side) + box[2:])] + ['']
    for i in order:
        n = nodes[i]
        if n[0] == 'leaf': out.append('noncomputable def n%d : SheetTree := SheetTree.leaf %s' % (i, tile(n[1])))
        else: out.append('noncomputable def n%d : SheetTree := SheetTree.split%s (%d) n%d n%d' % (i, n[0].upper(), n[1], n[2], n[3]))
    out += ['', 'noncomputable def tr : SheetTree := n0', '', 'theorem tr_box : tr.checkBox xLo xHi %s %s = true := by decide +kernel' % names[-2:], '']
    for i in order:
        n = nodes[i]; b = n[-1]; leaves = 'theorem n%d_a : AllLeaves (fun T => %s) n%d := ' % (i, form['test'], i)
        if n[0] == 'leaf':
            out.append('theorem n%d_s : checkSeamsFuel n%d (%d) (%d) (%d) (%d) = true := seamsFuel_leaf _ _ _ _ _' % ((i, i) + b))
            out.append(leaves + tile(n[1]) + '_ok')
            if form['leaf_more']: out.append(form['leaf_more'].replace('@i@', str(i)).replace('@tile@', tile(n[1])))
            continue
        l, r = n[2], n[3]
        A, p, q, ends = ('X', 'rightEdge', 'leftEdge', b[2:]) if n[0] == 'x' else ('Y', 'topEdge', 'botEdge', b[:2])
        out.append('theorem n%d_st : checkSeamStrip%sFuel (n%d.%s.length + n%d.%s.length + 1) n%d.%s n%d.%s (%d) (%d) = true := by decide +kernel' % ((i, A, l, p, r, q, l, p, r, q) + tuple(ends)))
        out.append('theorem n%d_s : checkSeamsFuel n%d (%d) (%d) (%d) (%d) = true := seamsFuel_split%s n%d_s n%d_s n%d_st' % ((i, i) + b + (A, l, r, i)))
        out.append(leaves + 'And.intro n%d_a n%d_a' % (l, r))
        if form['cut_more']: out.append(form['cut_more'].replace('@i@', str(i)).replace('@l@', str(l)).replace('@r@', str(r)))
    head = form['tree_head'].replace('@FILES@', ''.join('import %s\n' % f for f in files))
    return (head + '\n'.join(out) + '\n' + form['tree_tail']).replace('@M@', name + '.Tree').replace('@N@', name)


# ---------------------------------------------------------------- 6. one line of the table
def zeros_of(kinds, digits):
    """the zeros at the centres: 14 doubles a tile (re, im), or 7 for a tile of kind 3, whose zero is its own mirror image; each double
    is written as the 16 hexadecimal digits of its eight bytes, lowest byte first"""
    raw = bytes.fromhex(digits)
    a = struct.unpack('<%dd' % (len(raw) // 8), raw); at = 0; out = []
    for k in kinds:
        if k == '3':
            v = a[at:at + 7]; at += 7
            out.append([Number(v[0], 0), Number(v[1], 0), Number(v[3], v[4]), Number(v[3], -v[4]), Number(v[5], v[6]), Number(v[5], -v[6]), Number(v[2], 0)])
        else:
            v = a[at:at + 14]; at += 14
            out.append([Number(v[2 * i], v[2 * i + 1]) for i in range(7)])
    if at != len(a): raise ValueError('number of zeros')
    return out


class Tree:
    """fields: name, form, tiles in a file, box, shape, zeros, corrections, kind of processor on which the tiles were made (S = with AVX-512,
    H = without; one sign for all or one a tile), choice of the proofs (one sign a tile), choice of the heads (one sign a file), the numbers
    of a bent chart (four, and the ends of the box in y), and for every file the first 16 digits of its SHA-256 (Tree, Chart, S000, ..)"""

    def __init__(self, line, forms):
        self.name, f, per, box, shape, raw, changes, self.processor, choice, heads, bend, sums = line.rstrip('\n').split('\t')
        self.form, self.per, self.box = forms[f], int(per), tuple(int(b) for b in box.split())
        self.chart, self.heads, self.bend, self.sums = chart(self.form['chart'], bend), [int(c, 36) for c in heads], bend, sums
        self.nodes, self.tiles = spread(parse_shape(shape), self.box)
        self.zeros = zeros_of([k for _, k in self.tiles], raw)
        self.choice = [int(c, 36) for c in choice] if choice else [0] * len(self.tiles)
        self.changes = {}
        for t in changes.split():   # tile:place,units;place=number;..
            k, v = t.split(':')
            self.changes[int(k)] = [tuple(map(int, c.split(','))) if ',' in c else (*map(int, c.split('=')), True) for c in v.split(';')]

    def tile(self, k, numbers=None):
        box, kind = self.tiles[k]
        changes = self.changes.get(k, [])
        sky = self.processor[k if len(self.processor) > 1 else 0] == 'S'
        z, Y = corrected(numbers or polynomials(self.chart, box, self.zeros[k], kind == '3', sky), changes)
        r = radii_and_weights(self.chart, box, z, Y, self.zeros[k], kind, sky, changes)
        if r is None: raise SystemExit('tile %d of %s: no radii found, see README.md' % (k, self.name))
        return t_tile(box, z, Y, *r, 3 if kind == '3' else 0)

    def text(self, last):
        """the text of one file: 'Tree', 'Chart' or 'S000', 'S001', .."""
        if last == 'Tree': return tree_text(self.form, self.name, self.box, self.nodes, self.per, [int(b) for b in self.bend.split()[4:]])
        if last == 'Chart':
            t = self.form['chart_file'].replace('@N@', self.name)
            for k, m in enumerate(self.bend.split()): t = t.replace('@%d@' % k, m)
            return t
        s = int(last[1:]); r = range(s * self.per, min(len(self.tiles), (s + 1) * self.per))
        if not r: raise SystemExit('no such file: %s.%s' % (self.name, last))
        return tiles_text(self.form, self.name, last, [self.tile(k) for k in r], [self.choice[k] for k in r], self.heads[s] if self.heads else 0)

    def files(self):
        """the names of all files of the tree, in the order of their sums"""
        return ['Tree'] + (['Chart'] if 'chart_file' in self.form else []) + ['S%03d' % s for s in range((len(self.tiles) + self.per - 1) // self.per)]

    def sum_of(self, last):
        i = 16 * self.files().index(last)
        return self.sums[i:i + 16]
