"""The line `st` of a part: 22 polynomials in the three parameters, each with a real and an imaginary part, that stand near the denominators and the coefficients of the size test on the part.

They were made with numpy's least squares routine; its last digits hang on the library and the processor.  Here the same fits are computed in 80 bits in a fixed order; what the numbers of the text differ from them stands in
data/rest (about 15 bits a number, the rounding noise of the first computation)."""
import numpy as np
from certificate import LD, CL, fields, monomials_of_the_fit as monomials
NG = 8; ONES = {'1': (-1, -1, 1), '2': (-1, -1, -1), '3': (1, 1, -1)}; BASIS = {}
r2 = np.sqrt(LD(2)); X1 = np.array([np.sqrt(2 + np.sqrt(2 + r2)), np.sqrt(2 + np.sqrt(2 - r2)), np.sqrt(2 - np.sqrt(2 - r2)), np.sqrt(2 - np.sqrt(2 + r2))]) / 2; X1 = np.concatenate([X1, -X1[::-1]])   # cos((k + 1/2) pi / 8)
GRID = np.array([(a, b, c) for a in X1 for b in X1 for c in X1], LD).T; CHEB = [[1], [0, 1]]; VAL = [np.ones((3, NG ** 3), LD), GRID.copy()]
for _ in range(9): a, b = CHEB[-2], CHEB[-1]; CHEB.append([(2 * b[k - 1] if k else 0) - (a[k] if k < len(a) else 0) for k in range(len(b) + 1)]); VAL.append(2 * GRID * VAL[-1] - VAL[-2])


def basis(d):
    """monomials, products of Chebyshev polynomials on the grid, the sums of their squares, and their coefficients"""
    if d not in BASIS:
        M = monomials(d); ix = {m: k for k, m in enumerate(M)}; B = np.stack([VAL[m[0]][0] * VAL[m[1]][1] * VAL[m[2]][2] for m in M]); q = np.array([LD(NG) ** 3 / 2 ** sum(1 for x in m if x) for m in M]); C = np.zeros((len(M), len(M)), LD)
        for k, m in enumerate(M):
            for i, a in enumerate(CHEB[m[0]]):
                for j, b in enumerate(CHEB[m[1]]):
                    for l, c in enumerate(CHEB[m[2]]):
                        if a * b * c: C[ix[i, j, l], k] += a * b * c
        BASIS[d] = M, B, q, C, sorted(range(len(M)), key=lambda k: -sum(M[k]))
    return BASIS[d]


def cholesky(A, r):
    A, r, n = A.copy(), r.copy(), len(A)
    for k in range(n): A[k, k] = np.sqrt(A[k, k]); A[k + 1:, k] = A[k + 1:, k] / A[k, k]; A[k + 1:, k + 1:] -= A[k + 1:, k:k + 1] * A[k + 1:, k][None, :]
    for k in range(n): r[k] = r[k] / A[k, k]; r[k + 1:] -= A[k + 1:, k:k + 1] * r[k][None, :]
    for k in range(n - 1, -1, -1): r[k] = r[k] / A[k, k]; r[:k] -= A[k, :k][:, None] * r[k][None, :]
    return r


def size(z): return np.sqrt(z.real * z.real + z.imag * z.imag)


def fit(v, d, w=None):
    """the best polynomial of degree d for the values v with the weights w, in units 2^-64: columns real part, imaginary part"""
    M, B, q, C, _ = basis(d); V = np.stack([v.real, v.imag], 1)
    if w is None: c = (B @ V) / q[:, None]
    else: w2 = w * w; A = (B * w2) @ B.T; c = cholesky(A, (B * w2) @ V); c = c + cholesky(A, (B * w2) @ (V - B.T @ c))
    return C @ c * LD(2) ** 64


def polynomials(q, kind):
    """the fits of a part in the order of the line: kind F all 22, A or B only the first and 1 / mu in the place of side A or B (the others are nought): [(degree, columns or None)]"""
    ts, chart, box = q['ts'], q['tube']['chart'], q['box']; P = [np.ones((3, NG ** 3), LD)]
    for _ in range(max(map(max, ts))): P.append(P[-1] * GRID)
    V = np.stack([P[t[0]][0] * P[t[1]][1] * P[t[2]][2] for t in ts], 1); y = []; u = LD(2) ** 64
    for c in q['cen']: a, b = [np.array([LD(x) for x in fields(c[k], len(ts))]) / u for k in (0, 1)]; y.append(V @ a + CL(1j) * (V @ b))
    l, u1, u2 = [LD(box[2 * i]) / u + LD(box[2 * i + 1]) / u * GRID[i] for i in range(3)]; l2 = l * l; t, h2 = (l2, l2 * u1 + 1) if chart[1] == 'T' else (l2 * u1, l2 + 1); h3, it = l2 * u2 + 1, t * CL(1j); pl, mi = it + 1, 1 - it; a = y[0]; cube = lambda z: z * z * z
    p, r = (pl + (h2 * a) * mi, mi) if chart[0] == '1' else (mi + (h2 * a) * pl, mi) if chart[0] == '2' else ((h2 * a + 1) * mi, pl); z = p / (r * h3); A, Y = a * a, z * z; e, f, d1, d2, d3 = y[1:6]; E2, F2, E3, F3 = e * e, f * f, cube(e), cube(f); p1, p2, p3 = cube(d1), cube(d2), cube(d3)
    n1, g, h = E3 - F3, F3 - 1, 1 - E3; FY, EA, A1, Y1, YA = F2 - Y, E2 - A, A - 1, Y - 1, Y - A; AY, EF = A * Y, E2 * F2; gA, hY = g * A, h * Y; nA = n1 + gA; gh = gA + hY; gg = E2 * FY + Y * EA; aF, yE = A * A * FY, Y * Y * EA; mu = p1 * (gg - aF) + p2 * (yE - gg) + p3 * (aF - yE)
    if kind != 'F': m = (4, fit(1 / mu, 4, size(mu))); no = (4, None); return [(6, fit(Y, 6)), no, no, no] + ([m, no] if kind == 'A' else [no, m]) + [no] * 16
    sig = A1 * F3 * p1 - Y1 * E3 * p2 + YA * p3; Qd = AY * sig * EF; b1, b2, b0 = AY * E2 * FY * A1 * g * p1, AY * F2 * EA * Y1 * h * p2, EA * FY * mu; bs = b1 + b2 + b0; t1, t2, tg = n1 * AY, E2 * E3 * g * Y, Y * E3 * EA * g + A * F3 * FY * h; v1, v2, w3 = n1 * p2 * d2 * d2 * Y1 * Y1 * AY, g * p3 * d3 * d3 * YA * YA * Y, mu * F2 * F3
    C9 = F3 * mu + AY * (2 * sig + n1 * p2 + p3 * gh); Dx = A1 * YA * Y1; qd = EF * Y * Dx * g; Den = qd * A * n1; S3 = AY * (nA + hY); s, eps, st = ONES[chart[0]]; T = t * st; W = (T - CL(1j)) - cube(a) * s * (T - eps * CL(1j)); Xa, Xb = mu + S3, mu - S3; M = [[v1, bs, -t1], [-v2, b1, t2], [w3, -b0, tg]]
    c = lambda i, j: M[(i + 1) % 3][(j + 1) % 3] * M[(i + 2) % 3][(j + 2) % 3] - M[(i + 1) % 3][(j + 2) % 3] * M[(i + 2) % 3][(j + 1) % 3]; det = M[0][0] * c(0, 0) + M[0][1] * c(0, 1) + M[0][2] * c(0, 2); inv = [[c(j, i) / det for j in range(3)] for i in range(3)]; k1 = -qd * C9; k2 = -qd * A * h * EA * FY * (p2 - p1); three = lambda a, b, c, j: a * inv[0][j] + b * inv[1][j] + c * inv[2][j]; yr = [three(k1 / Den, k2 / Den, h, j) for j in range(3)]
    np1 = nA * p1; s2 = 2 * sig; C2, C3 = AY * (np1 + hY * p2 + s2) + mu, AY * (np1 + hY * p3 + s2) + E3 * mu; nu = ((Y * F2) * ((YA * Y1) * A)) * ((EA * p1) * nA) - ((A * Y * Y) * (A1 * Y1)) * ((p3 * gh) * (E2 * Y - F2 * A)) + ((A * Dx) * F2) * E3 * mu - ((Y * Y * (A1 * YA)) * (gA * E2)) * (p2 * FY)
    w = [inv[i][0] * C2 + inv[i][1] * C3 - inv[i][2] * (h * mu) for i in range(3)]; kg = (k1 * w[0] + k2 * w[1]) / Den + h * w[2] - 9 * h * nu / Den; Q5 = mu * EF + AY * ((gA * p1) * (EA * F2) + (hY * p2) * (FY * E2)); b = kg * mu * (Q5 - Qd) / Qd / (W * W); Kq = n1 * gA + n1 * hY + gA * hY; near = lambda z: (4, fit(1 / z, 4, size(z)))
    return [(6, fit(Y, 6))] + [near(z) for z in (Qd, Den, W, Xa, Xb)] + [(4, fit(inv[i][j], 4)) for i in range(3) for j in range(3)] + [(4, fit(z, 4)) for z in yr] + [near(z) for z in (b / Xa, b / Xb, (AY * AY * Kq + mu * S3) / (Xa * Xa), (AY * AY * Kq - mu * S3) / (Xb * Xb))]


def unit(v): return max(0, abs(v).bit_length() - 53)


def walk(d, c, take):
    """the numbers of one list, highest degree first.  take(k, p, u) gives the number for the predicted p (rounded to the unit 2^u of a double of its size); its difference counts as a multiple of ONE product of Chebyshev polynomials and is carried into the lower ones"""
    M, _, _, C, order = basis(d); c = c.copy(); W = [0] * len(M)
    for k in order: p = int(np.rint(c[k])); u = unit(p); p = (p + (1 << u >> 1) >> u) << u; W[k] = take(k, p, u); c = c + (LD(W[k]) - c[k]) / C[k, k] * C[:, k]
    return W


class Rest:
    """reads the differences: for each list one byte t; a number is z = 2 x or -2 x - 1, its low max(0, t - u) bits in one stream, the others as a byte in a second (127: the next ten bytes hold it).  Every byte carries seven bits and has the eighth set: so nothing in these packs can look like a word"""
    def __init__(s, scale, high, low): s.t, s.h, s.n, s.i, s.j, s.k = bytes(x & 127 for x in scale), bytes(x & 127 for x in high), 7 * len(low), 0, 0, 0; s.l = np.packbits(np.unpackbits(np.frombuffer(low, np.uint8), bitorder='little').reshape(-1, 8)[:, :7].ravel(), bitorder='little').tobytes() + bytes(16)

    def used_up(s): return s.i == len(s.t) and s.j == len(s.h) and 0 <= s.n - s.k < 15

    def list(s, d, c):
        t = s.t[s.i]; s.i += 1

        def take(k, p, u):
            r = max(0, t - u); h = s.h[s.j]; s.j += 1
            if h == 127: h = sum(s.h[s.j + q] << 7 * q for q in range(10)); s.j += 10
            z = h << r | int.from_bytes(s.l[s.k >> 3:(s.k >> 3) + 16], 'little') >> (s.k & 7) & (1 << r) - 1; s.k += r; return p + ((z >> 1 if z & 1 == 0 else -(z >> 1) - 1) << u)
        return walk(d, c, take)


def rest(d, c, W):
    """the other way: (t, [high parts], [(low bits, how many)]) for the numbers W of a list"""
    o = []

    def take(k, p, u): e = W[k] - p; assert e % (1 << u) == 0, 'not a multiple of the unit'; e >>= u; o.append((2 * e if e >= 0 else -2 * e - 1, u)); return W[k]
    walk(d, c, take); cost = lambda t: sum(max(0, t - u) + (z >> max(0, t - u)) for z, u in o); t = 0; best = cost(0)
    for n in range(1, 64):
        v = cost(n)
        if v < best: t, best = n, v
        elif n > t + 12: break
    return t, [z >> max(0, t - u) for z, u in o], [(z & (1 << max(0, t - u)) - 1, max(0, t - u)) for z, u in o]


def line(q, i, kind, R):
    o = []; sg = lambda v: '.negSucc (nat_lit %d)' % (-v - 1) if v < 0 else '.ofNat (nat_lit %d)' % v
    for d, c in polynomials(q, kind):
        for k in (0, 1): W = [0] if c is None else R.list(d, c[:, k]); o.append('[%s]' % (', '.join('((%d, %d, %d), %s)' % (*m, sg(v)) for m, v in zip(basis(d)[0], W) if v) or '((0, 0, 0), .ofNat (nat_lit 0))'))
    return 'noncomputable def st%d : List (List ((ℕ × ℕ × ℕ) × ℤ)) := [%s]' % (i, ',\n  '.join(o))
