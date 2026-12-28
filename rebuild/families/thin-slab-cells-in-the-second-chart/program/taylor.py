"""taylor.py: Taylor models of second order in up to 16 noise symbols, in whole numbers over 2^64, step by step as Lean's kernel evaluates them.

A model is (c0, c1, c2, r, a): the constant term, the linear coefficients, the rows of the quadratic ones (row i holds the coefficients of e_i e_i, e_i e_(i+1), ..), a radius for all that is left out,
and a bound for the size of all these numbers; a bound above 2^256 marks a model that says nothing. A complex number is a pair of models. In the Lean files every coefficient stands with 2^512 added, so that
it is a natural number; here the numbers are signed."""
from math import isqrt
ONE = 1 << 64; LIMIT = 1 << 256; TWO128 = 1 << 128; TWO256 = 1 << 256
BAD = (0, (), (), 0, LIMIT + 1); ZERO = (0, (), (), 0, 0); UNIT = (ONE, (), (), 0, ONE)


def good(T): return T[4] <= LIMIT
def size1(l): return sum(map(abs, l))
def size2(rows): return sum(sum(map(abs, r)) for r in rows)


def model(c0, c1, c2, r, ok=True):
    if not ok: return BAD
    a = max(abs(c0), r)
    if c1: a = max(a, max(map(abs, c1)))
    for q in c2:
        if q: a = max(a, max(map(abs, q)))
    return c0, tuple(c1), tuple(map(tuple, c2)), r, a


def add1(x, y):
    n = min(len(x), len(y)); return tuple(p + q for p, q in zip(x, y)) + tuple(x[n:] or y[n:])


def add2(x, y):
    n = min(len(x), len(y)); return tuple(add1(p, q) for p, q in zip(x, y)) + tuple(x[n:] or y[n:])


def neg1(x): return tuple(-p for p in x)
def neg2(x): return tuple(neg1(q) for q in x)
def add(A, C): return A[0] + C[0], add1(A[1], C[1]), add2(A[2], C[2]), A[3] + C[3], A[4] + C[4]
def neg(A): return -A[0], neg1(A[1]), neg2(A[2]), A[3], A[4]
def sub(A, C): return add(A, neg(C))


def times1(a, b, x, y):
    """a y + b x, coefficient by coefficient, each rounded down"""
    n = min(len(x), len(y)); return tuple([a * q + b * p >> 64 for p, q in zip(x, y)] + [b * p >> 64 for p in x[n:]] + [a * q >> 64 for q in y[n:]])


def times2(a, b, x, y):
    n = min(len(x), len(y)); return tuple([times1(a, b, p, q) for p, q in zip(x, y)] + [times1(a, b, p, ()) for p in x[n:]] + [times1(a, b, (), q) for q in y[n:]])


def outer(x, y): return tuple((x[i] * y[i] >> 64,) + times1(x[i], y[i], x[i + 1:], y[i + 1:]) for i in range(min(len(x), len(y))))


def mul(A, C):
    la, qa, lc, qc = size1(A[1]), size2(A[2]), size1(C[1]), size2(C[2]); q = la * qc + qa * (lc + qc) + (abs(A[0]) + la + qa) * C[3] + (abs(C[0]) + lc + qc) * A[3] + A[3] * C[3]
    L = times1(A[0], C[0], A[1], C[1]); R, S = times2(A[0], C[0], A[2], C[2]), outer(A[1], C[1])
    return model(A[0] * C[0] >> 64, L, add2(R, S), (q + ONE - 1 >> 64) + len(L) + sum(map(len, R)) + sum(map(len, S)) + 1, good(A) and good(C))


def interval(T):
    """lower end, upper end, bound for the size"""
    s = size1(T[1]) + sum(size1(r[1:]) for r in T[2]) + T[3]; d = [r[0] for r in T[2] if r]; lo, hi = T[0] - s + sum(x for x in d if x < 0), T[0] + s + sum(x for x in d if x > 0)
    return lo, hi, max(abs(lo), abs(hi)) if good(T) else LIMIT + 1


def up(a, b): return -(-a // b) if b else 0
def scale1(k, x): return tuple(k * p >> 64 for p in x)
def scale2(k, x): return tuple(scale1(k, q) for q in x)
def guess(A, c, k1, k2, ok): return model(c, scale1(k1, A[1]), add2(scale2(k1, A[2]), scale2(k2, outer(A[1], A[1]))), 0, ok)      # c + k1 (A - A0) + k2 (A - A0)^2


def inverse(A):
    m = abs(A[0]); q = TWO128 // m if m else 0; g = q if A[0] >= 0 else -q; h = g * g >> 64; G = guess(A, g, -h, h * g >> 64, good(A) and m >= 1)
    d, k = interval(sub(UNIT, mul(A, G)))[2], interval(G)[2]; r = up(k * d, max(ONE - d, 0)); return (*G[:3], r, max(G[4], r)) if d < ONE and k <= LIMIT else BAD


def root(A):
    s = isqrt(max(A[0], 0) * ONE); S = guess(A, s, TWO128 // (2 * s) if s else 0, -(TWO256 // (8 * s ** 3)) if s else 0, good(A) and s >= 1); e = interval(sub(A, mul(S, S)))[2]; lo, _, k = interval(S); lo = max(lo, 0)
    r = up(e * ONE, lo); p = up(e * ONE, max(2 * lo - r, 0)); return (*S[:3], p, max(S[4], p)) if e <= LIMIT and k <= LIMIT and lo > 0 and e * ONE < lo * lo and r < 2 * lo else BAD


def cube_root(A):
    m = max(A[0], 0); n = m * TWO128; s = (m + 2 * ONE) // 3 + 1
    while True:
        y = (2 * s + n // (s * s)) // 3
        if y + 1 > s: break
        s = y
    S = guess(A, s, TWO128 * ONE // (3 * s * s) if s else 0, -(TWO256 * TWO128 // (9 * s ** 5)) if s else 0, good(A) and s >= 1); e = interval(sub(A, mul(S, mul(S, S))))[2]; lo, _, k = interval(S); lo = max(lo, 0)
    r = up(e * TWO128, lo * lo); p = up(e * TWO128, 3 * lo * max(lo - r, 0)); return (*S[:3], p, max(S[4], p)) if e <= LIMIT and k <= LIMIT and lo > 0 and e * TWO128 < lo ** 3 and r < lo else BAD


# ---- complex numbers: pairs of models
def real(T): return T[0] == 0 and not T[1] and not T[2] and T[3] == 0 and T[4] <= LIMIT          # the part that is exactly 0
def cadd(A, C): return add(A[0], C[0]), add(A[1], C[1])
def csub(A, C): return sub(A[0], C[0]), sub(A[1], C[1])


def cmul(A, C):
    if real(A[1]): return mul(A[0], C[0]), ZERO if real(C[1]) else mul(A[0], C[1])
    if real(C[1]): return mul(A[0], C[0]), mul(A[1], C[0])
    return sub(mul(A[0], C[0]), mul(A[1], C[1])), add(mul(A[0], C[1]), mul(A[1], C[0]))


def csquare(A):
    if real(A[1]): return mul(A[0], A[0]), ZERO
    p = mul(A[0], A[1]); return sub(mul(A[0], A[0]), mul(A[1], A[1])), add(p, p)


def kmul(a, b, c, d): return (a * c >> 64) - (b * d >> 64), (a * d >> 64) + (b * c >> 64)      # (a + b i) (c + d i) for constants
def kinverse(a, b): d = (a * a >> 64) + (b * b >> 64); n = TWO128 // d if d > 0 else 0; return a * n >> 64, -(b * n >> 64)


def cguess(A, c, k, l, ok):
    """c + k (A - A0) + l (A - A0)^2 with complex constants c, k, l"""
    x, y = A[0][1], A[1][1]; p = add2(outer(x, x), neg2(outer(y, y))); q = add2(outer(x, y), outer(y, x)); (a, b), (e, f) = k, l; s = lambda u, v: add2(u, neg2(v))
    return (model(c[0], add1(scale1(a, x), neg1(scale1(b, y))), add2(s(scale2(a, A[0][2]), scale2(b, A[1][2])), s(scale2(e, p), scale2(f, q))), 0, ok),
            model(c[1], add1(scale1(a, y), scale1(b, x)), add2(add2(scale2(a, A[1][2]), scale2(b, A[0][2])), add2(scale2(e, q), scale2(f, p))), 0, ok))


def norm(Z):
    """a bound for |Z|, and whether it may be used"""
    a, b = interval(Z[0])[2], interval(Z[1])[2]; return isqrt(a * a + b * b) + 1, a <= LIMIT and b <= LIMIT


def with_radius(G, r, ok): return tuple((*g[:3], r, max(g[4], r)) for g in G) if ok else (BAD, BAD)


def cinverse(A):
    if real(A[1]): return inverse(A[0]), ZERO
    g = kinverse(A[0][0], A[1][0]); h = kmul(*g, *g); G = cguess(A, g, (-h[0], -h[1]), kmul(*h, *g), good(A[0]) and good(A[1])); (d, u), (m, v) = norm(csub((UNIT, ZERO), cmul(A, G))), norm(G)
    return with_radius(G, up(m * d, max(ONE - d, 0)), u and v and d < ONE)


def kroot(a, b): m = isqrt(a * a + b * b); s = isqrt(max(m + a, 0) // 2 * ONE); q = abs(b) * ONE // (2 * s) if s else 0; return s, q if b >= 0 else -q


def croot(turned, A):
    """the square root with positive real part (turned: with positive imaginary part)"""
    if real(A[1]) and not turned: return root(A[0]), ZERO
    a, b = A[0][0], A[1][0]
    if turned: p, q = kroot(-a, -b); s = -q, p
    else: s = kroot(a, b)
    k = kinverse(2 * s[0], 2 * s[1]); l = kmul(*kmul(*k, *k), *k); S = cguess(A, s, k, (-l[0], -l[1]), good(A[0]) and good(A[1])); e, u = norm(csub(A, csquare(S))); lo, _, m = interval(S[1] if turned else S[0]); lo = max(lo, 0)
    r = up(e * ONE, lo); p = up(e * ONE, max(2 * lo - r, 0)); return with_radius(S, p, u and m <= LIMIT and lo > 0 and r < 2 * lo and p < lo)


def power(A, n):
    P = UNIT, ZERO
    for _ in range(n): P = cmul(P, A)
    return P


def constant(m, e): return model(m << 64 + e, (), (), 0)            # m 2^e
def variable(k, c, h): return model(c, (0,) * k + (h,), (), 0), ZERO


STEP = {'cst': lambda R, a, b, e: (constant(a, e), constant(b, e)), 'add': lambda R, i, j: cadd(R[i], R[j]), 'sub': lambda R, i, j: csub(R[i], R[j]), 'mul': lambda R, i, j: cmul(R[i], R[j]),
        'neg': lambda R, i: (neg(R[i][0]), neg(R[i][1])), 'conj': lambda R, i: (R[i][0], neg(R[i][1])), 'inv': lambda R, i: cinverse(R[i]), 'pow': lambda R, i, n: power(R[i], n),
        'csqrt': lambda R, turned, i: croot(turned, R[i]), 'cbrt': lambda R, i: (cube_root(R[i][0]), ZERO)}


def run(steps, inputs):
    """all registers: the inputs, then one for each step"""
    R = list(inputs)
    for s in steps: R.append(STEP[s[0]](R, *s[1:]))
    return R


def cut(T, n):
    """keep the first n noise symbols; the sizes of what is dropped go into the radius"""
    if not good(T): return BAD
    rows = tuple(q[:n - i] for i, q in enumerate(T[2][:n])); return model(T[0], T[1][:n], rows, T[3] + size1(T[1][n:]) + sum(size1(q[n - i:]) for i, q in enumerate(T[2][:n])) + size2(T[2][n:]))
