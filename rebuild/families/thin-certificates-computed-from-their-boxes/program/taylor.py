"""taylor.py: Taylor models of second order in nine noise symbols, in whole numbers over 2^64, step by step as Lean's kernel evaluates them.

A model is [c0, L, Q, r, s, z]: the constant term, 9 linear and 45 quadratic coefficients (for the products e_i e_j with i <= j, row by row), a radius for all that is left out, its shape and the sizes of L and Q.
In the Lean files a model has only as many coefficients as it needs, and a product adds the number of coefficients that it rounds to the radius. Here all lists are full and the shape keeps the count: how many
linear coefficients, and how many in each row. A complex number is a pair of models. The bound 2^256 above which the kernel refuses a number is never near here: no size passes 2^143."""
from math import isqrt
from operator import itemgetter
ONE = 1 << 64; N = 9; PAIRS = [(i, j) for i in range(N) for j in range(i, N)]; SQUARES = [k for k, (i, j) in enumerate(PAIRS) if i == j]
I, J = itemgetter(*(i for i, j in PAIRS)), itemgetter(*(j for i, j in PAIRS)); I2, J2 = itemgetter(*(i if i < j else N for i, j in PAIRS)), itemgetter(*(j if i < j else N for i, j in PAIRS))
DIAGONAL, REST = itemgetter(*SQUARES), itemgetter(*(k for k in range(len(PAIRS)) if k not in SQUARES)); L0, Q0 = [0] * N, [0] * len(PAIRS)

# ---- shapes: number of linear coefficients, lengths of the rows
SHAPES = [(0, ())]; NUMBER = {(0, ()): 0}; ADDED, OUTER, COUNT = {}, {}, {}


def shape(n, rows):
    if (n, rows) not in NUMBER: NUMBER[n, rows] = len(SHAPES); SHAPES.append((n, rows))
    return NUMBER[n, rows]


def longer(x, y): m = max(len(x), len(y)); f = lambda t: t + (0,) * (m - len(t)); return tuple(map(max, f(x), f(y)))


def added(s, t):
    if (s, t) not in ADDED: (n, x), (m, y) = SHAPES[s], SHAPES[t]; ADDED[s, t] = shape(max(n, m), longer(x, y))
    return ADDED[s, t]


def outer(s, t):
    """shape of the products of the linear parts"""
    if (s, t) not in OUTER: n, m = SHAPES[s][0], SHAPES[t][0]; OUTER[s, t] = shape(0, tuple(max(n, m) - i for i in range(min(n, m))))
    return OUTER[s, t]


def count(s, t):
    """shape of a product, and how many coefficients it rounds"""
    if (s, t) not in COUNT: u, v = added(s, t), outer(s, t); COUNT[s, t] = added(u, v), SHAPES[u][0] + sum(SHAPES[u][1]) + sum(SHAPES[v][1]) + 1
    return COUNT[s, t]


# ---- models
ZERO = [0, L0, Q0, 0, 0, (0, 0)]; UNIT = [ONE, L0, Q0, 0, 0, (0, 0)]
def affine(c, l=()): return [c, list(l) + L0[len(l):], Q0, 0, shape(len(l), ()), None]
def sizes(A):
    if A[5] is None: A[5] = sum(map(abs, A[1])), sum(map(abs, A[2]))
    return A[5]


def add(A, C): return [A[0] + C[0], [p + q for p, q in zip(A[1], C[1])], [p + q for p, q in zip(A[2], C[2])], A[3] + C[3], added(A[4], C[4]), None]
def sub(A, C): return [A[0] - C[0], [p - q for p, q in zip(A[1], C[1])], [p - q for p, q in zip(A[2], C[2])], A[3] + C[3], added(A[4], C[4]), None]
def neg(A): return [-A[0], [-p for p in A[1]], [-p for p in A[2]], A[3], A[4], A[5]]


def mul(A, C):
    a, x, X, r, s, _ = A; c, y, Y, t, u, _ = C; la, qa = sizes(A); lc, qc = sizes(C); s, k = count(s, u)
    e = la * qc + qa * (lc + qc) + (abs(a) + la + qa) * t + (abs(c) + lc + qc) * r + r * t
    if lc == 0 == la: Q = [a * q + c * p >> 64 for p, q in zip(X, Y)]
    else: x0, y0 = x + [0], y + [0]; Q = [(a * q + c * p >> 64) + (f * g + h * i >> 64) for p, q, f, g, h, i in zip(X, Y, I(x), J(y), J2(x0), I2(y0))]
    return [a * c >> 64, [a * q + c * p >> 64 for p, q in zip(x, y)], Q, (e + ONE - 1 >> 64) + k, s, None]


def interval(A):
    """lower end, upper end, bound for the size"""
    d = DIAGONAL(A[2]); s = sum(map(abs, A[1])) + sum(map(abs, REST(A[2]))) + A[3]; lo, hi = A[0] - s + sum(x for x in d if x < 0), A[0] + s + sum(x for x in d if x > 0); return lo, hi, max(abs(lo), abs(hi))


# ---- complex numbers: pairs of models
def real(A): return not A[0] and not A[4] and not A[3]                         # the part that is exactly 0
def cadd(A, C): return add(A[0], C[0]), add(A[1], C[1])
def csub(A, C): return sub(A[0], C[0]), sub(A[1], C[1])
def cneg(A): return neg(A[0]), neg(A[1])


def cmul(A, C):
    if real(A[1]): return mul(A[0], C[0]), ZERO if real(C[1]) else mul(A[0], C[1])
    if real(C[1]): return mul(A[0], C[0]), mul(A[1], C[0])
    return sub(mul(A[0], C[0]), mul(A[1], C[1])), add(mul(A[0], C[1]), mul(A[1], C[0]))


def csquare(A):
    if real(A[1]): return mul(A[0], A[0]), ZERO
    p = mul(A[0], A[1]); return sub(mul(A[0], A[0]), mul(A[1], A[1])), add(p, p)


def kmul(a, b, c, d): return (a * c >> 64) - (b * d >> 64), (a * d >> 64) + (b * c >> 64)      # (a + b i) (c + d i) for constants
def kinverse(a, b): n = ONE * ONE // ((a * a >> 64) + (b * b >> 64)); return a * n >> 64, -(b * n >> 64)
def scale(k, l): return [k * p >> 64 for p in l]


def guess(A, c, k, l):
    """c + k (A - A0) + l (A - A0)^2 with complex constants c, k, l; the radius is still missing"""
    (_, x, X, _, s, _), (_, y, Y, _, t, _) = A; (a, b), (e, f) = k, l; o = lambda u, v: [p * q + g * h >> 64 for p, q, g, h in zip(I(u), J(v), J2(u + [0]), I2(v + [0]))]
    P = [p - q for p, q in zip(o(x, x), o(y, y))]; Q = [p + q for p, q in zip(o(x, y), o(y, x))]; m = added(added(s, t), added(added(outer(s, s), outer(t, t)), outer(s, t)))
    return ([c[0], [p - q for p, q in zip(scale(a, x), scale(b, y))], [p - q + g - h for p, q, g, h in zip(scale(a, X), scale(b, Y), scale(e, P), scale(f, Q))], 0, m, None],
            [c[1], [p + q for p, q in zip(scale(a, y), scale(b, x))], [p + q + g + h for p, q, g, h in zip(scale(a, Y), scale(b, X), scale(e, Q), scale(f, P))], 0, m, None])


def norm(Z): a, b = interval(Z[0])[2], interval(Z[1])[2]; return isqrt(a * a + b * b) + 1
def up(a, b): return -(-a // b)
def with_radius(G, r): return [*G[0][:3], r, *G[0][4:]], [*G[1][:3], r, *G[1][4:]]


def inverse(A):
    """1 / A for a real model"""
    a, x, X, _, s, _ = A; g = ONE * ONE // abs(a); g = g if a > 0 else -g; k = -(g * g >> 64); l = -k * g >> 64; S = [p * q + f * h >> 64 for p, q, f, h in zip(I(x), J(x), J2(x + [0]), I2(x + [0]))]
    G = [g, scale(k, x), [p + q for p, q in zip(scale(k, X), scale(l, S))], 0, added(s, outer(s, s)), None]; d, m = interval(sub(UNIT, mul(A, G)))[2], interval(G)[2]
    if d >= ONE: raise ArithmeticError('inverse')
    return [*G[:3], up(m * d, ONE - d), *G[4:]]


def cinverse(A):
    if real(A[1]): return inverse(A[0]), ZERO
    g = kinverse(A[0][0], A[1][0]); h = kmul(*g, *g); G = guess(A, g, (-h[0], -h[1]), kmul(*h, *g)); d, m = norm(csub((UNIT, ZERO), cmul(A, G))), norm(G)
    if d >= ONE: raise ArithmeticError('inverse')
    return with_radius(G, up(m * d, ONE - d))


def kroot(a, b): m = isqrt(a * a + b * b); s = isqrt((m + a) // 2 * ONE); q = abs(b) * ONE // (2 * s); return s, q if b >= 0 else -q


def cinverse_root(turned, A):
    """1 / the square root with positive real part (turned: with positive imaginary part)"""
    if real(A[1]): raise ArithmeticError('inverse root of a real model: not needed here')
    a, b = A[0][0], A[1][0]
    if turned: p, q = kroot(-a, -b); s = -q, p
    else: s = kroot(a, b)
    u = kinverse(*s); u2 = kmul(*u, *u); u3 = kmul(*u2, *u); u5 = kmul(*u3, *u2); U = guess(A, u, (-(u3[0] >> 1), -(u3[1] >> 1)), (3 * u5[0] >> 3, 3 * u5[1] >> 3))
    d, m = norm(csub((UNIT, ZERO), cmul(A, csquare(U)))), norm(U); r = up(m * d, 2 * ONE - 3 * d) if 3 * d < 2 * ONE else 0
    if not r or (interval(U[1])[1] + r >= 0 if turned else interval(U[0])[0] <= r): raise ArithmeticError('inverse root')
    return with_radius(U, r)


def power(A, n):
    P = UNIT, ZERO
    for _ in range(n): P = cmul(P, A)
    return P


STEP = {'cst': lambda R, a, b, e: (affine(a << 64 + e), affine(b << 64 + e)), 'add': lambda R, i, j: cadd(R[i], R[j]), 'sub': lambda R, i, j: csub(R[i], R[j]), 'mul': lambda R, i, j: cmul(R[i], R[j]),
        'neg': lambda R, i: cneg(R[i]), 'conj': lambda R, i: (R[i][0], neg(R[i][1])), 'inv': lambda R, i: cinverse(R[i]), 'pow': lambda R, i, n: power(R[i], n), 'isqrt': lambda R, turned, i: cinverse_root(turned, R[i])}


def run(steps, inputs):
    """all registers: the inputs (real models), then one for each step"""
    R = [(A, ZERO) for A in inputs]
    for s in steps: R.append(STEP[s[0]](R, *s[1:]))
    return R
