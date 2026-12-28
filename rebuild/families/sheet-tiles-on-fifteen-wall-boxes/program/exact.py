"""exact.py: the numbers of one tile in whole numbers with 240 binary places (no library, the same on every machine): the cubic through ten points of the box, the inverse of the
derivative at the middle and half its differences between the four neighbours, everything rounded to multiples of 2^-80."""
P = 240; ONE = 1 << P; SH = P - 80; HALF = 1 << (SH - 1)


def mul(a, b): return (a[0] * b[0] - a[1] * b[1]) >> P, (a[0] * b[1] + a[1] * b[0]) >> P


def rs(a, x): return (a[0] * x) >> P, (a[1] * x) >> P


def sub(a, b): return a[0] - b[0], a[1] - b[1]


def equations(z, x2, x3):            # the seven equations and their derivative
    W2, W3, p, q, r, s, t = z; i2, m2, i3, m3 = (-x2, ONE), (-x2, -ONE), (-x3, ONE), (-x3, -ONE); w = sub(W2, W3); x = x2 - x3
    L02 = mul(i2, (-W2[0], ONE - W2[1])); L12 = mul(m2, (-W2[0], -ONE - W2[1])); L03 = mul(i3, (-W3[0], ONE - W3[1])); L13 = mul(m3, (-W3[0], -ONE - W3[1])); L23 = rs(w, x)
    p2, q2, r2, s2, t2 = mul(p, p), mul(q, q), mul(r, r), mul(s, s), mul(t, t); a, b, c, d, e = mul(p2, p), mul(q2, q), mul(r2, r), mul(s2, s), mul(t2, t)
    A = (w[0] - x, w[1]); B = sub(rs(W2, x3), rs(W3, x2)); g = (-B[1], B[0]); d0 = ((A[0] - g[0]) >> 1, (A[1] - g[1]) >> 1); d1 = ((A[0] + g[0]) >> 1, (A[1] + g[1]) >> 1)
    N = sub(mul(d1, a), mul(d0, b)); S = (a[0] + d[0] - e[0] - ONE, a[1] + d[1] - e[1]); ad = mul(a, d); m = (ad[0] - e[0], ad[1] - e[1]); ac, bd = sub(a, c), sub(b, d); four = 4 << P
    F = [mul(p2, L02), mul(q2, L12), mul(r2, L03), mul(s2, L13), mul(t2, L23)]; F = [(f[0] + four, f[1]) for f in F] + [sub(mul(d1, ac), mul(d0, bd)), sub(mul(g, m), mul(N, S))]
    h2, h3, o = x2 >> 1, x3 >> 1, ONE >> 1; e02, e12, e03, e13 = (o, -h3), (o, h3), (-o, h2), (-o, -h2)
    J = [[None] * 7 for _ in range(7)]; y = mul(p2, i2); J[0][0] = (-y[0], -y[1]); y = mul(p, L02); J[0][2] = (2 * y[0], 2 * y[1]); y = mul(q2, m2); J[1][0] = (-y[0], -y[1]); y = mul(q, L12); J[1][3] = (2 * y[0], 2 * y[1])
    y = mul(r2, i3); J[2][1] = (-y[0], -y[1]); y = mul(r, L03); J[2][4] = (2 * y[0], 2 * y[1]); y = mul(s2, m3); J[3][1] = (-y[0], -y[1]); y = mul(s, L13); J[3][5] = (2 * y[0], 2 * y[1])
    y = rs(t2, x); J[4][0] = y; J[4][1] = (-y[0], -y[1]); y = mul(t, L23); J[4][6] = (2 * y[0], 2 * y[1])
    J[5][0] = sub(mul(e12, ac), mul(e02, bd)); J[5][1] = sub(mul(e13, ac), mul(e03, bd)); T = [(3 * v[0], 3 * v[1]) for v in (p2, q2, r2, s2, t2)]
    J[5][2] = mul(d1, T[0]); y = mul(d0, T[1]); J[5][3] = (-y[0], -y[1]); y = mul(d1, T[2]); J[5][4] = (-y[0], -y[1]); J[5][5] = mul(d0, T[3])
    n2 = sub(mul(e12, a), mul(e02, b)); n3 = sub(mul(e13, a), mul(e03, b)); J[6][0] = sub((-(m[1] * x3) >> P, (m[0] * x3) >> P), mul(n2, S)); J[6][1] = sub(((m[1] * x2) >> P, -(m[0] * x2) >> P), mul(n3, S))
    u = mul(g, d); v = mul(d1, S); J[6][2] = mul((u[0] - v[0] - N[0], u[1] - v[1] - N[1]), T[0]); J[6][3] = mul(mul(d0, S), T[1]); u = mul(g, a); J[6][5] = mul(sub(u, N), T[3]); J[6][6] = mul(sub(N, g), T[4])
    return F, J


def solve(J, R):                     # J X = R by elimination with the largest pivot; R: list of 7 rows; None if singular
    M = [[v or (0, 0) for v in J[i]] + list(R[i]) for i in range(7)]; n = len(M[0])
    for c in range(7):
        k = max(range(c, 7), key=lambda i: abs(M[i][c][0]) + abs(M[i][c][1])); M[c], M[k] = M[k], M[c]; x, y = M[c][c]; q = x * x + y * y
        if not q: return None
        h = ((x << 2 * P) // q, (-y << 2 * P) // q); T = M[c]
        for j in range(c + 1, n): T[j] = mul(T[j], h)
        for i in range(7):
            if i != c:
                f = M[i][c]
                if f[0] or f[1]:
                    r = M[i]; f0, f1 = f
                    for j in range(c + 1, n): t0, t1 = T[j]; r[j] = (r[j][0] - ((f0 * t0 - f1 * t1) >> P), r[j][1] - ((f0 * t1 + f1 * t0) >> P))
    return [M[i][7:] for i in range(7)]


UNIT = [[(ONE if i == j else 0, 0) for j in range(7)] for i in range(7)]


def newton(z, x2, x3, steps=60):     # the zero next to z, or None
    for _ in range(steps):
        F, J = equations(z, x2, x3); D = solve(J, [[f] for f in F])
        if D is None: return None
        z = [sub(z[i], D[i][0]) for i in range(7)]; m = max(max(abs(d[0][0]), abs(d[0][1])) for d in D)
        if m >> (P + 40): return None    # it runs away
        if not m >> 90: return z         # the last step was below 2^-150
    return None


def series(z, x2, h2, x3, h3):       # z: start values near the zero at the middle of the box -> cubic (7 x 10) and three 7 x 7 matrices, or None
    z0 = newton(z, x2, x3)
    if z0 is None: return None
    add = lambda k, *t: [(sum(c * v[i][0] for c, v in t) >> k, sum(c * v[i][1] for c, v in t) >> k) for i in range(7)]; G = {(0, 0): z0}
    for u, v, s in ((1, 0, ((1, (0, 0)),)), (2, 0, ((2, (1, 0)), (-1, (0, 0)))), (-2, 0, ((2, (0, 0)), (-1, (2, 0)))), (0, 1, ((1, (0, 0)),)), (0, 2, ((2, (0, 1)), (-1, (0, 0)))), (0, -2, ((2, (0, 0)), (-1, (0, 2)))),
                    (2, 2, ((1, (2, 0)), (1, (0, 2)), (-1, (0, 0)))), (-2, 2, ((1, (-2, 0)), (1, (0, 2)), (-1, (0, 0)))), (2, -2, ((1, (2, 0)), (1, (0, -2)), (-1, (0, 0))))):
        q = newton(add(0, *((c, G[k]) for c, k in s)), x2 + (u * h2 >> 1), x3 + (v * h3 >> 1))
        if q is None: return None
        G[u, v] = q
    C = []
    for i in range(7):
        row = [None] * 10
        for part in (0, 1):
            f = lambda u, v: G[u, v][i][part]; c = [0] * 10; c[0] = f(0, 0); D = [None] * 2
            for lin, qu, cu, p, m, h in ((1, 3, 6, f(2, 0), f(-2, 0), f(1, 0)), (2, 5, 9, f(0, 2), f(0, -2), f(0, 1))):
                s, t, r = p - c[0], m - c[0], h - c[0]; g = s - t; c[qu] = (s + t) >> 1; c[lin] = (16 * r - 2 * (s + t) - g) // 6; c[cu] = (g >> 1) - c[lin]
            a = f(2, 2) - c[0] - c[1] - c[2] - c[3] - c[5] - c[6] - c[9]; b = f(-2, 2) - c[0] + c[1] - c[2] - c[3] - c[5] + c[6] - c[9]; e = f(2, -2) - c[0] - c[1] + c[2] - c[3] - c[5] - c[6] + c[9]
            c[7] = (a + b) >> 1; c[8] = (a + e) >> 1; c[4] = -((b + e) >> 1)
            for k in range(10): row[k] = (c[k],) if part == 0 else row[k] + (c[k],)
        C.append(row)
    Y = []
    for u, v in ((0, 0), (2, 0), (-2, 0), (0, 2), (0, -2)):
        q = solve(equations(G[u, v], x2 + (u * h2 >> 1), x3 + (v * h3 >> 1))[1], UNIT)
        if q is None: return None
        Y.append(q)
    half = lambda A, B: [[((A[i][j][0] - B[i][j][0]) >> 1, (A[i][j][1] - B[i][j][1]) >> 1) for j in range(7)] for i in range(7)]
    return C, Y[0], half(Y[1], Y[2]), half(Y[3], Y[4])


def r80(x): return (x + HALF) >> SH


def numbers(M):                      # rounded to multiples of 2^-80, in the order of the text: 140 of the cubic, 294 of the inverse
    C, A, B, D = M; return [r80(t) for i in range(7) for k in range(10) for t in C[i][k]] + [r80(t) for i in range(7) for j in range(7) for Y in (A, B, D) for t in Y[i][j]]


def fixed(z): return [(int(z[2 * i] * 1099511627776.0) << (P - 40), int(z[2 * i + 1] * 1099511627776.0) << (P - 40)) for i in range(7)]   # 14 floats -> start values
