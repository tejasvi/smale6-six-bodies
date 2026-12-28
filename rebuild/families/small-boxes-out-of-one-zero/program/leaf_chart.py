"""All numbers of one small box in a chart: other coordinates for the zero, used where one or two of its parts run to infinity.

The seven equations of a chart are written as small expression trees in the unknowns w0..w6 and the two parameters X, T of the box.
They are evaluated in floating point at a point and on Taylor polynomials of order 3; the derivative is taken on the trees.
The table keeps of a box only the box, the zero at its centre, two radii, seven scales and the number of a test; the rest is made here."""
import steps
from leaf_cell import SC, add as p_add, follow, linear_inverse, mul as p_mul, neg as p_neg, number, over_box, scale, sub as p_sub, turn, written

# ---------------- expression trees


def var(i): return ("var", i)


X, T = ("px",), ("pt",)
ZERO, ONE, FOUR, I, NEG_I = (("cst", c) for c in (0j, 1 + 0j, 4 + 0j, 1j, -1j))


def add(a, b): return ("add", a, b)
def sub(a, b): return ("sub", a, b)
def neg(a): return ("neg", a)
def mul(a, b): return ("mul", a, b)
def sq(a): return ("sq", a)
def cb(a): return ("cb", a)
def sci(k, a): return ("sci", k, a)
def half(a): return ("half", a)
def mulI(a): return ("mulI", a)


def is0(e): return e[0] == "cst" and e[1] == 0


def diff(j, e):
    """the derivative of e by the unknown j, without terms that are zero"""
    op = e[0]
    if op == "var": return ONE if e[1] == j else ZERO
    if op in ("px", "pt", "cst"): return ZERO
    if op == "add":
        a, b = diff(j, e[1]), diff(j, e[2]); return b if is0(a) else (a if is0(b) else add(a, b))
    if op == "sub":
        a, b = diff(j, e[1]), diff(j, e[2]); return a if is0(b) else (neg(b) if is0(a) else sub(a, b))
    if op == "neg":
        a = diff(j, e[1]); return ZERO if is0(a) else neg(a)
    if op == "mul":
        def times(a, b): return ZERO if is0(a) or is0(b) else mul(a, b)
        a, b = times(diff(j, e[1]), e[2]), times(e[1], diff(j, e[2])); return b if is0(a) else (a if is0(b) else add(a, b))
    if op == "sq":
        a = diff(j, e[1]); return ZERO if is0(a) else mul(sci(2, e[1]), a)
    if op == "cb":
        a = diff(j, e[1]); return ZERO if is0(a) else mul(sci(3, sq(e[1])), a)
    if op == "sci":
        a = diff(j, e[2]); return ZERO if is0(a) else sci(e[1], a)
    a = diff(j, e[1]); return ZERO if is0(a) else (op, a)


def at_point(e, w, x, y, memo):
    k = id(e)
    if k in memo: return memo[k]
    op = e[0]
    if op == "var": r = w[e[1]]
    elif op == "px": r = x
    elif op == "pt": r = y
    elif op == "cst": r = e[1]
    elif op == "add": r = at_point(e[1], w, x, y, memo) + at_point(e[2], w, x, y, memo)
    elif op == "sub": r = at_point(e[1], w, x, y, memo) - at_point(e[2], w, x, y, memo)
    elif op == "neg": r = -at_point(e[1], w, x, y, memo)
    elif op == "mul": r = at_point(e[1], w, x, y, memo) * at_point(e[2], w, x, y, memo)
    elif op == "sq":
        t = at_point(e[1], w, x, y, memo); r = t * t
    elif op == "cb":
        t = at_point(e[1], w, x, y, memo); r = t * t * t
    elif op == "sci": r = e[1] * at_point(e[2], w, x, y, memo)
    elif op == "half": r = at_point(e[1], w, x, y, memo) / 2
    else: r = 1j * at_point(e[1], w, x, y, memo)
    memo[k] = r
    return r


def on_box(e, z, x, y, memo):
    k = id(e)
    if k in memo: return memo[k]
    op = e[0]
    if op == "var": r = z[e[1]]
    elif op == "px": r = x
    elif op == "pt": r = y
    elif op == "cst":
        r = number(e[1], len(x))
    elif op == "add": r = p_add(on_box(e[1], z, x, y, memo), on_box(e[2], z, x, y, memo))
    elif op == "sub": r = p_sub(on_box(e[1], z, x, y, memo), on_box(e[2], z, x, y, memo))
    elif op == "neg": r = p_neg(on_box(e[1], z, x, y, memo))
    elif op == "mul": r = p_mul(on_box(e[1], z, x, y, memo), on_box(e[2], z, x, y, memo))
    elif op == "sq":
        t = on_box(e[1], z, x, y, memo); r = p_mul(t, t)
    elif op == "cb":
        t = on_box(e[1], z, x, y, memo); r = p_mul(p_mul(t, t), t)
    elif op == "sci": r = scale(e[1], on_box(e[2], z, x, y, memo))
    elif op == "half": r = scale(0.5, on_box(e[1], z, x, y, memo))
    else: r = turn(on_box(e[1], z, x, y, memo))
    memo[k] = r
    return r


# ---------------- the equations of the charts

def rows_2(rot):
    """W3 large: w0 = 1 / sqrt(W3) and the parts of the third body times it; rot: turned, for negative W3"""
    h, u, a, b, c, d, e = (var(i) for i in range(7))
    if rot:
        h, c, d, e = mulI(h), neg(mulI(c)), neg(mulI(d)), neg(mulI(e))
    h2, h3 = sq(h), cb(h)
    g0 = add(mul(mul(sq(a), sub(I, X)), sub(I, u)), FOUR)
    g1 = add(mul(mul(sq(b), sub(NEG_I, X)), sub(NEG_I, u)), FOUR)
    g2 = add(mul(mul(sq(c), sub(I, T)), sub(mul(I, h2), ONE)), FOUR)
    g3 = add(mul(mul(sq(d), sub(NEG_I, T)), sub(mul(NEG_I, h2), ONE)), FOUR)
    g4 = add(mul(mul(sq(e), sub(X, T)), sub(mul(u, h2), ONE)), FOUR)
    im = mulI(sub(mul(T, mul(h2, u)), X))
    base = sub(mul(h2, add(sub(u, X), T)), ONE)
    f1, f0 = half(add(base, im)), half(sub(base, im))
    a3, b3, c3, d3, e3 = cb(a), cb(b), cb(c), cb(d), cb(e)
    g5 = sub(mul(f1, sub(a3, mul(h3, c3))), mul(f0, sub(b3, mul(h3, d3))))
    g6 = sub(sub(mul(im, sub(mul(a3, d3), e3)), mul(sub(mul(f1, a3), mul(f0, b3)), sub(d3, e3))),
             mul(sub(a3, ONE), sub(mul(f1, c3), mul(f0, d3))))
    return [g0, g1, g2, g3, g4, g5, g6]


def rows_3():
    """W2 and W3 large with a finite quotient"""
    h, r, a, b, c, d, e = (var(i) for i in range(7))
    h2 = sq(h)
    g0 = add(mul(mul(sq(a), sub(I, X)), sub(mul(I, h2), ONE)), FOUR)
    g1 = add(mul(mul(sq(b), sub(NEG_I, X)), sub(mul(NEG_I, h2), ONE)), FOUR)
    g2 = add(mul(mul(sq(c), sub(I, T)), sub(mul(I, h2), r)), FOUR)
    g3 = add(mul(mul(sq(d), sub(NEG_I, T)), sub(mul(NEG_I, h2), r)), FOUR)
    g4 = add(mul(mul(sq(e), sub(X, T)), sub(ONE, r)), FOUR)
    base = add(sub(ONE, r), mul(h2, sub(T, X)))
    im = mulI(sub(T, mul(X, r)))
    f1, f0 = half(add(base, im)), half(sub(base, im))
    a3, b3, c3, d3, e3 = cb(a), cb(b), cb(c), cb(d), cb(e)
    g5 = sub(mul(f1, sub(a3, c3)), mul(f0, sub(b3, d3)))
    h3 = cb(h)
    g6 = sub(mul(im, sub(mul(mul(h3, a3), d3), e3)),
             mul(sub(mul(f1, a3), mul(f0, b3)), sub(mul(h3, sub(add(a3, d3), e3)), ONE)))
    return [g0, g1, g2, g3, g4, g5, g6]


def rows_5():
    """the third and the second body close together: w0 = W2 - W3, w6 = 1 / v23"""
    W2 = add(var(0), var(1))
    A = add(sub(var(0), X), T)
    B = sub(mul(T, W2), mul(X, var(1)))
    f0, f1 = half(sub(A, mulI(B))), half(add(A, mulI(B)))
    a, b, c, d = cb(var(2)), cb(var(3)), cb(var(4)), cb(var(5))
    N, iB = sub(mul(f1, a), mul(f0, b)), mulI(B)
    g0 = add(mul(sq(var(2)), mul(sub(I, X), sub(I, W2))), FOUR)
    g1 = add(mul(sq(var(3)), mul(sub(NEG_I, X), sub(NEG_I, W2))), FOUR)
    g2 = add(mul(sq(var(4)), mul(sub(I, T), sub(I, var(1)))), FOUR)
    g3 = add(mul(sq(var(5)), mul(sub(NEG_I, T), sub(NEG_I, var(1)))), FOUR)
    g4 = sub(mul(sub(T, X), var(0)), sci(4, sq(var(6))))
    g5 = sub(mul(f1, sub(a, c)), mul(f0, sub(b, d)))
    g6 = add(sub(N, iB), mul(cb(var(6)), sub(mul(iB, mul(a, d)), mul(N, sub(add(a, d), ONE)))))
    return [g0, g1, g2, g3, g4, g5, g6]


MIRROR = [0, 1, 3, 2, 5, 4, 6]            # the reflection takes unknown i to the conjugate of unknown MIRROR[i]
CHARTS = {"R2": lambda: rows_2(False), "R2N": lambda: rows_2(True), "R3": rows_3, "R3K": rows_3, "R5": rows_5}
MADE = {}


def chart(name):
    if name not in MADE:
        rows = CHARTS[name]()
        MADE[name] = rows, [[diff(j, r) for j in range(7)] for r in rows]
    return MADE[name]


# ---------------- one box

def leaf(name, wm, box, rcert, rtube, sc, test, sky):
    """The 455 whole numbers. name: the chart; wm: the seven complex numbers of the zero at the centre in the chart; box = (centre and half width in X, in T), times 2^80."""
    rows, jac = chart(name)
    x2c, hw2, x3c, hw3 = (v / SC for v in box)

    def J(w, x, y):
        m = {}
        return [[at_point(e, w, x, y, m) for e in r] for r in jac]

    def F(z, x, y):
        m = {}
        return [on_box(r, z, x, y, m) for r in rows]
    fixed = all(wm[i] == wm[MIRROR[i]].conjugate() for i in range(7))
    Y0 = steps.inverse(J(wm, x2c, x3c), sky)
    x, y = over_box(x2c, hw2, x3c, hw3)
    z = follow(F, wm, Y0, x, y, sky)
    for _ in range(2):
        z = [[c] + p_sub(p, d)[1:] for c, p, d in zip(wm, z, steps.product(Y0, F(z, x, y), sky))]
    if fixed:
        z = [[(a + b.conjugate()) / 2 for a, b in zip(z[i], z[MIRROR[i]])] for i in range(7)]

    def at(u, v):
        u2, uv, v2 = u * u, u * v, v * v
        return J(steps.times(z, [1.0, u, v, u2, uv, v2, u2 * u, u2 * v, u * v2, v2 * v], sky), x2c + hw2 * u, x3c + hw3 * v)
    h = 1e-6
    r = 1.0 / (2 * h)
    J1, J2 = ([[(a - b) * r for a, b in zip(p, q)] for p, q in zip(at(*s), at(*t))] for s, t in (((h, 0.0), (-h, 0.0)), ((0.0, h), (0.0, -h))))
    return written(box, z, Y0, *linear_inverse(Y0, J1, J2, sky)) + [rcert, rtube] + list(sc) + [test]
