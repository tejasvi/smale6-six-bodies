"""block.py: a root of the six equations of a block as a polynomial of order two in the two mass ratios, in whole numbers.

The unknowns are a2, e, d35, d12, d13, d23 (plain chart) or a2, w = 1/e, s = d35/e, d12, d13, t = d23/e (chart for large e). Everything is computed in fixed point with 256 binary places: a complex number is a
pair of whole numbers; a series in u = r2 - centre and v = r3 - centre has the six coefficients of 1, u, v, u^2, u v, v^2. The polynomial that a record states is this one, every coefficient rounded to the nearest whole
number over 2^80 (rounded). Records near three equal masses were computed another way first, in the plane of a2, and turned into polynomials of the two ratios afterwards; centre and rounded_in_the_plane repeat that."""
from fractions import Fraction
W = 256; HALF = 1 << W - 1; O = (0, 0); I = (1 << W, 0)


def mul(a, b): (p, q), (r, s) = a, b; return (p * r - q * s + HALF) >> W, (p * s + q * r + HALF) >> W
def add(a, b): return a[0] + b[0], a[1] + b[1]
def sub(a, b): return a[0] - b[0], a[1] - b[1]
def neg(a): return -a[0], -a[1]
def inv(a): d = a[0] * a[0] + a[1] * a[1]; return ((a[0] << 2 * W) + (d >> 1)) // d, ((-a[1] << 2 * W) + (d >> 1)) // d


# the same three operations for series: lists of twelve numbers, real and imaginary parts of the six coefficients
def smul(a, b):
    a0, b0, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5 = a; c0, d0, c1, d1, c2, d2, c3, d3, c4, d4, c5, d5 = b; h = HALF; w = W
    return [a0 * c0 - b0 * d0 + h >> w, a0 * d0 + b0 * c0 + h >> w, a0 * c1 - b0 * d1 + a1 * c0 - b1 * d0 + h >> w, a0 * d1 + b0 * c1 + a1 * d0 + b1 * c0 + h >> w, a0 * c2 - b0 * d2 + a2 * c0 - b2 * d0 + h >> w, a0 * d2 + b0 * c2 + a2 * d0 + b2 * c0 + h >> w,
            a0 * c3 - b0 * d3 + a3 * c0 - b3 * d0 + a1 * c1 - b1 * d1 + h >> w, a0 * d3 + b0 * c3 + a3 * d0 + b3 * c0 + a1 * d1 + b1 * c1 + h >> w,
            a0 * c4 - b0 * d4 + a4 * c0 - b4 * d0 + a1 * c2 - b1 * d2 + a2 * c1 - b2 * d1 + h >> w, a0 * d4 + b0 * c4 + a4 * d0 + b4 * c0 + a1 * d2 + b1 * c2 + a2 * d1 + b2 * c1 + h >> w,
            a0 * c5 - b0 * d5 + a5 * c0 - b5 * d0 + a2 * c2 - b2 * d2 + h >> w, a0 * d5 + b0 * c5 + a5 * d0 + b5 * c0 + a2 * d2 + b2 * c2 + h >> w]


def sadd(a, b): return [x + y for x, y in zip(a, b)]
def ssub(a, b): return [x - y for x, y in zip(a, b)]


def equations(big, r2, r3, x, M, A, S, one):
    """the values of the six equations, for numbers or for series (M, A, S: product, sum, difference)"""
    a, e, s, x12, x13, x23 = x; aa = M(a, a); r = M(r3, r3); rr = M(r, r); p = A(one, M(r2, a)); pp = M(p, p); p4 = M(pp, pp); a4 = M(aa, aa); ee = M(e, e); ss = M(s, s); q12, q13, q23 = M(x12, x12), M(x13, x13), M(x23, x23); raa = M(r, aa); m = S(pp, r); n = S(pp, raa); rs = M(r, ss); f1 = A(M(A(aa, r2), pp), M(M(r, r3), aa))
    c = M(ss, s); g = M(ee, e); k12, k13, k23 = M(q12, x12), M(q13, x13), M(q23, x23)
    if not big:
        return [f1, S(S(M(c, A(aa, r2)), aa), M(r2, g)), S(M(M(q12, S(aa, one)), S(ee, aa)), M(aa, ee)), S(M(M(q13, m), S(rs, pp)), M(pp, rs)), S(M(M(q23, n), S(M(raa, ss), M(pp, ee))), M(M(M(aa, pp), ee), rs)),
                S(S(M(M(M(rr, ss), k12), S(ee, a4)), M(M(k13, S(M(rr, ss), p4)), ee)), M(k23, S(M(p4, ee), M(M(rr, a4), ss))))]
    ww = ee; return [f1, S(S(M(c, A(aa, r2)), M(aa, g)), r2), S(M(M(q12, S(aa, one)), S(one, M(aa, ww))), aa), S(M(M(q13, m), S(rs, M(pp, ww))), M(pp, rs)), S(M(M(q23, n), S(M(raa, ss), pp)), M(M(aa, pp), rs)),
                     S(S(M(M(M(rr, ss), k12), M(S(one, M(a4, ww)), e)), M(M(k13, S(M(rr, ss), M(p4, ww))), e)), M(k23, S(p4, M(M(rr, a4), ss))))]


def solve(big, r2, r3, x):
    """Newton's method for the root at the centre, then its series; r2, r3 = the centre, x = rough values, all with W binary places"""
    r2, r3 = (r2, 0), (r3, 0); D = 1 << 100
    for _ in range(60):
        v = equations(big, r2, r3, x, mul, add, sub, I); J = jacobian(big, r2, r3, x); L = lu(J); d = back(L, v); x = [sub(a, b) for a, b in zip(x, d)]
        if max(max(abs(a), abs(b)) for a, b in d) < 1 << W // 2 - 20: break
    else: raise ValueError('no root near the start')
    X = [[a, b] + [0] * 10 for a, b in x]; R2, R3 = [r2[0], 0, 1 << W] + [0] * 9, [r3[0], 0, 0, 0, 1 << W] + [0] * 7; one = [1 << W] + [0] * 11
    for order in (1, 2):                                             # one Newton step at the centre for the last digits, then order by order with the inverse at the centre
        V = equations(big, R2, R3, X, smul, sadd, ssub, one)
        for k in range(1 if order == 1 else 1, 3 if order == 1 else 6):
            d = back(L, [(f[2 * k], f[2 * k + 1]) for f in V])
            for g, (a, b) in zip(X, d): g[2 * k] -= a; g[2 * k + 1] -= b
    return X


ROOT = -1 << 79, 1046960471077192669696698                         # a third root of unity over 2^80


def centre(r2, r3, a, k, parts):
    """the point of the plane of a2 where a record was computed: a = a2 at the rounded centre r2, r3. Its distance from ROOT, a whole number over 2^(80 + k), is a short binary number; or, where a square was cut into 3 by 3 or 5 by 5 parts, the
    next whole number below a third or a fifth of one (parts = 3, 5), or, + 8 or + 16, the one below that in the first or second direction. Then the first equation gives both ratios, by Newton's method"""
    def cut(z, w, less): n = parts & 7; q = n * (z - (w << W - 80)) + (1 << W - 41) >> W - 40 << 40 + k; return (w << W - 80) + ((q if n == 1 else -(-q // n) - 1 - less) << W - 80 - k)
    a = cut(a[0], ROOT[0], parts >> 3 & 1), cut(a[1], ROOT[1], parts >> 4); aa = mul(a, a)
    for _ in range(60):
        x, y = (r2, 0), (r3, 0); p = add(I, mul(x, a)); q = add(aa, x); y2 = mul(y, y); f = add(mul(q, mul(p, p)), mul(mul(y2, y), aa)); b = mul(mul(q, p), a); u = add(mul(p, p), add(b, b)); v = mul((3 * y2[0], 0), aa)
        d = u[0] * v[1] - u[1] * v[0]; e, g = ((f[0] * v[1] - f[1] * v[0]) << W) // d, ((u[0] * f[1] - u[1] * f[0]) << W) // d; r2 -= e; r3 -= g
        if max(abs(e), abs(g)) < 1 << 8: return r2, r3, a
    raise ValueError('no centre')


def rounded_in_the_plane(r2, r3, a2, X, k):
    """the twelve lists of a record that was computed first in the plane of a2: with a2 = centre + (s + i t) / 2^k both ratios and the other unknowns are polynomials of order two in s and t, their coefficients rounded to whole numbers over
    2^80; these rounded polynomials are then solved for s and t, exactly, in fractions, and put in, and the result is rounded again"""
    m = lambda *a: a[0] if len(a) == 1 else a[0] * m(*a[1:]) + HALF >> W; near = lambda z: z + (1 << W - 81) >> W - 80; up = lambda z: (2 * z.numerator + z.denominator) // (2 * z.denominator)
    (e, f), (g, h) = [(X[0][2 + part] << k, X[0][4 + part] << k) for part in (0, 1)]; d = m(e, h) - m(f, g); G = [(z << W) // d for z in (h, -f, -g, e)]; a, b, c, d = G                    # u = a s + b t, v = c s + d t to the first order
    def put(q): x, y, z = q; return m(x, a, a) + m(y, a, c) + m(z, c, c), 2 * m(x, a, b) + m(y, m(a, d) + m(b, c)) + 2 * m(z, c, d), m(x, b, b) + m(y, b, d) + m(z, d, d)      # a quadratic form in u, v as one in s, t
    H = [put([X[0][i + part] << k for i in (6, 8, 10)]) for part in (0, 1)]; R = [[-m(p, x) - m(q, y) for x, y in zip(*H)] for p, q in ((a, b), (c, d))]
    T = [[near(z) for z in l] for l in ([r2, a, b, *R[0]], [r3, c, d, *R[1]])]; rows = []; n = T[0][1] * T[1][2] - T[0][2] * T[1][1]; N = [[Fraction(z << 80, n) for z in l] for l in ((T[1][2], -T[0][2]), (-T[1][1], T[0][1]))]
    for part in (0, 1):
        for j in range(6):
            x = X[j][part::2]; l = [near(z) for z in ([m(x[1], a) + m(x[2], c), m(x[1], b) + m(x[2], d)] + [m(x[1], p) + m(x[2], q) + z for p, q, z in zip(*R, put(x[3:]))])]
            if j == 0: l = [(1 << 80 - k) * (part == 0), (1 << 80 - k) * (part == 1), 0, 0, 0]
            A = [l[0] * N[0][i] + l[1] * N[1][i] for i in (0, 1)]; p, q, r = [l[2 + i] - A[0] * T[0][3 + i] / (1 << 80) - A[1] * T[1][3 + i] / (1 << 80) for i in range(3)]; (a_, b_), (c_, d_) = N
            B = [p * a_ * a_ + q * a_ * c_ + r * c_ * c_, 2 * p * a_ * b_ + q * (a_ * d_ + b_ * c_) + 2 * r * c_ * d_, p * b_ * b_ + q * b_ * d_ + r * d_ * d_]; rows.append([a2[part] >> W - 80 if j == 0 else near(x[0]), up(A[1]), up(B[2]), up(A[0]), up(B[1]), up(B[0])])
    return rows


def jacobian(big, r2, r3, x):
    """the derivatives by the six unknowns"""
    M, A, S = mul, add, sub; T = lambda n, z: (n * z[0], n * z[1]); a, e, s, x12, x13, x23 = x; aa = M(a, a); r = M(r3, r3); rr = M(r, r); p = A(I, M(r2, a)); pp = M(p, p); p3 = M(pp, p); p4 = M(pp, pp); a3 = M(aa, a); a4 = M(aa, aa); ee = M(e, e); ss = M(s, s)
    q12, q13, q23 = M(x12, x12), M(x13, x13), M(x23, x23); raa = M(r, aa); m = S(pp, r); n = S(pp, raa); rs = M(r, ss); c = M(ss, s); g = M(ee, e); k12, k13, k23 = M(q12, x12), M(q13, x13), M(q23, x23); rrs = M(rr, ss); dp = T(2, M(p, r2)); dp4 = T(4, M(p3, r2))      # derivatives of p^2 and p^4 by a
    f1 = [A(A(T(2, M(a, pp)), M(A(aa, r2), dp)), T(2, M(M(r, r3), a))), O, O, O, O, O]
    if not big:
        t3 = M(S(aa, I), S(ee, aa)); t4 = S(rs, pp); y = M(raa, ss); z = M(pp, ee); t5 = S(y, z); u5 = M(M(aa, pp), rs); u6 = S(ee, a4); v6 = S(rrs, p4); w6 = S(M(p4, ee), M(M(rr, a4), ss))
        return [f1, [S(T(2, M(c, a)), T(2, a)), T(-3, M(r2, ee)), T(3, M(ss, A(aa, r2))), O, O, O],
                [S(M(q12, S(T(2, M(a, S(ee, aa))), T(2, M(a, S(aa, I))))), T(2, M(a, ee))), S(T(2, M(M(q12, S(aa, I)), e)), T(2, M(aa, e))), O, T(2, M(x12, t3)), O, O],
                [S(M(q13, S(M(dp, t4), M(m, dp))), M(dp, rs)), O, S(T(2, M(M(M(q13, m), r), s)), T(2, M(M(pp, r), s))), O, T(2, M(x13, M(m, t4))), O],
                [S(M(q23, A(M(S(dp, T(2, M(r, a))), t5), M(n, S(T(2, M(M(r, a), ss)), M(dp, ee))))), M(M(ee, rs), A(T(2, M(a, pp)), M(aa, dp)))), S(neg(T(2, M(M(M(q23, n), pp), e))), T(2, M(u5, e))),
                 S(T(2, M(M(M(q23, n), raa), s)), T(2, M(M(M(aa, pp), ee), M(r, s)))), O, O, T(2, M(x23, M(n, t5)))],
                [S(A(T(-4, M(M(rrs, k12), a3)), M(M(k13, dp4), ee)), M(k23, S(M(dp4, ee), T(4, M(M(rr, a3), ss))))), S(S(T(2, M(M(rrs, k12), e)), T(2, M(M(k13, v6), e))), T(2, M(M(k23, p4), e))),
                 A(S(T(2, M(M(M(rr, s), k12), u6)), T(2, M(M(M(k13, rr), s), ee))), T(2, M(M(k23, M(rr, a4)), s))), T(3, M(M(rrs, q12), u6)), T(-3, M(M(q13, v6), ee)), T(-3, M(q23, w6))]]
    ww = ee; z3 = S(I, M(aa, ww)); t4 = S(rs, M(pp, ww)); y = M(raa, ss); t5 = S(y, pp); u6 = S(I, M(a4, ww)); v6 = S(rrs, M(p4, ww)); w6 = S(p4, M(M(rr, a4), ss))
    return [f1, [S(T(2, M(c, a)), T(2, M(a, g))), T(-3, M(aa, ww)), T(3, M(ss, A(aa, r2))), O, O, O],
            [S(M(q12, S(T(2, M(a, z3)), T(2, M(M(S(aa, I), a), ww)))), T(2, a)), T(-2, M(M(q12, S(aa, I)), M(aa, e))), O, T(2, M(x12, M(S(aa, I), z3))), O, O],
            [S(M(q13, S(M(dp, t4), M(M(m, dp), ww))), M(dp, rs)), T(-2, M(M(M(q13, m), pp), e)), S(T(2, M(M(M(q13, m), r), s)), T(2, M(M(pp, r), s))), O, T(2, M(x13, M(m, t4))), O],
            [S(M(q23, A(M(S(dp, T(2, M(r, a))), t5), M(n, S(T(2, M(M(r, a), ss)), dp)))), M(rs, A(T(2, M(a, pp)), M(aa, dp)))), O, S(T(2, M(M(M(q23, n), raa), s)), T(2, M(M(aa, pp), M(r, s)))), O, O, T(2, M(x23, M(n, t5)))],
            [S(A(T(-4, M(M(M(rrs, k12), a3), g)), M(M(M(k13, dp4), ww), e)), M(k23, S(dp4, T(4, M(M(rr, a3), ss))))), S(M(M(rrs, k12), S(I, T(3, M(a4, ww)))), M(k13, S(rrs, T(3, M(p4, ww))))),
             A(S(T(2, M(M(M(rr, s), k12), M(u6, e))), T(2, M(M(M(k13, rr), s), e))), T(2, M(M(k23, M(rr, a4)), s))), T(3, M(M(rrs, q12), M(u6, e))), T(-3, M(M(q13, v6), e)), T(-3, M(q23, w6))]]


def lu(J):
    """Gauss elimination with the largest pivot"""
    n = 6; A = [list(r) for r in J]; order = list(range(n))
    for k in range(n):
        i = max(range(k, n), key=lambda i: abs(A[i][k][0]) + abs(A[i][k][1])); A[k], A[i] = A[i], A[k]; order[k], order[i] = order[i], order[k]; p = inv(A[k][k]); A[k][k] = p
        for i in range(k + 1, n):
            if A[i][k] == O: continue
            f = mul(A[i][k], p); A[i][k] = f
            for j in range(k + 1, n):
                if A[k][j] != O: A[i][j] = sub(A[i][j], mul(f, A[k][j]))
    return A, order


def back(L, v):
    A, order = L; y = [v[i] for i in order]
    for i in range(6):
        for j in range(i):
            if A[i][j] != O: y[i] = sub(y[i], mul(A[i][j], y[j]))
    for i in range(5, -1, -1):
        for j in range(i + 1, 6):
            if A[i][j] != O: y[i] = sub(y[i], mul(A[i][j], y[j]))
        y[i] = mul(y[i], A[i][i])
    return y


def rounded(X):
    """the twelve lists of a record: real parts of the six unknowns, then the imaginary ones, each with the coefficients of 1, v, v^2, u, u v, u^2 over 2^80"""
    c = lambda z: z + (1 << W - 81) >> W - 80; return [[c(f[2 * k + part]) for k in (0, 2, 5, 1, 4, 3)] for part in (0, 1) for f in X]
