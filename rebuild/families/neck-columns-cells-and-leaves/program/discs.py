# The length is formed in the order of steps of the function math.hypot of CPython (Modules/mathmodule.c), written again here for two numbers:
# Copyright (c) 2001-2025 Python Software Foundation, PSF-2.0; the licence text stands in THIRD_PARTY of this release.
"""discs.py: discs in the complex plane as four whole numbers (re, im, r, d) = centre (re + i im) / d, radius r / d, and the key lists of a solution over the box of a cell.
Every step is exact; the last one rounds outward to whole numbers at 2^-128. The same numbers on every machine."""
import math
S96, KZ, KEYS = 96, 128, 65
I_, ONE = (0, 1, 0, 1), (1, 0, 0, 1)


def add(A, B):
    if A[3] == B[3]:
        return (A[0] + B[0], A[1] + B[1], A[2] + B[2], A[3])
    a, b = A[3], B[3]; return (A[0] * b + B[0] * a, A[1] * b + B[1] * a, A[2] * b + B[2] * a, a * b)


def mul(A, B):
    """product, |z| bounded by |re| + |im|"""
    a, b, r, d = A; c, e, s, f = B
    return (a * c - b * e, a * e + b * c, (abs(a) + abs(b)) * s + (abs(c) + abs(e)) * r + r * s, d * f)


def mult(A, B):
    """product, |z| bounded by max + 5/12 min"""
    a, b, r, d = A; c, e, s, f = B; x, y, u, v = abs(a), abs(b), abs(c), abs(e)
    p = 12 * x + 5 * y if x >= y else 12 * y + 5 * x; q = 12 * u + 5 * v if u >= v else 12 * v + 5 * u
    return (12 * (a * c - b * e), 12 * (a * e + b * c), p * s + q * r + 12 * r * s, 12 * d * f)


def inv(A):
    """1 / A, or None where the disc meets zero"""
    a, b, r, d = A; n = a * a + b * b - r * r
    return (a * d, -b * d, r * d, n) if r >= 0 and n > 0 else None


def real(lo, hi, d):
    return (lo + hi, 0, hi - lo, 2 * d)


class Box:
    """the first two parameters of a cell: e in [lo0, hi0], s in [lo1, hi1], at 2^-96"""
    def __init__(self, C, H):
        a, b, c, d = C[0] - H[0], C[0] + H[0], C[1] - H[1], C[1] + H[1]; q = 1 << S96
        self.e, self.s, self.es, self.g = real(a, b, q), real(c, d, q), real(a * c, b * d, q * q), real((a * c) ** 3, (b * d) ** 3, q ** 6)
        self.e2, self.pos = real(a * a, b * b, q * q), a >= 0 and c >= 0


def base(x):
    return (x[0], x[1], x[2], 1 << S96)


def raw(v, y, x, c13, c12):
    return [y, x, c13, c12, mul(v.g, y)]


def key4(v, tag, F, U):
    """kapEnc4: the five raw coordinates, then the own ones of the chart"""
    if tag == 2:
        u = mult(v.e, U); m = mult(u, u); y = mult(m, F[0]); R = [y, mult(m, F[1]), mult(m, F[2]), mult(m, F[3]), mult(v.g, y)]
    elif tag == 6:
        R = [None, None, mul(v.e, F[2]), mul(v.e, F[3]), inv(mul(v.e, F[0]))]
    elif tag == 0:
        R = raw(v, *F[:4])
    elif tag == 1:
        R = raw(v, *[mul(v.es, f) for f in F[:4]])
    elif tag == 3:
        R = [None, None, F[2], F[3], F[0]]
    else:
        u = mul(v.e, U); m = mul(u, u); s = (1 if tag == 4 else -1, 0, 0, 1); R = raw(v, mul(m, add(s, mul(v.g, F[0]))), mul(m, add(s, mul(v.g, F[1]))), mul(m, F[2]), mul(m, F[3]))
    ch = [None] * 42
    for k in range(min(6, len(F))):
        ch[6 * tag + k] = F[k]
    return R + ch


def scaled(v, F, m, c):
    """kapEncSes, kapEncW2E: raw = m F, own = c F"""
    R = [mul(m, f) for f in F[:4]]; R.append(mul(v.g, R[0])); ch = [None] * 42
    for k in range(min(5, len(F))):
        if c is not None:
            ch[6 + k] = c(F[k])
    return R + ch


def key_ses(v, F):
    return scaled(v, F, mul(v.s, mul(v.e, v.e)), lambda f: mul(v.e, f))


def key_w2e(v, F):
    i = inv(v.s); return scaled(v, F, mul(v.e, v.e), None if i is None else lambda f: mul(mul(v.e, i), f))


def key_nt(v, F):
    a = F[0]; x = add(a, mul(v.e2, F[1])); c13 = add(a, mul(v.e2, F[2])); c12 = add(a, mul(v.e2, add(F[1], F[3]))); y = mul(v.e2, a); i = inv(v.s); ch = [None] * 42
    if i is not None:
        for k, f in enumerate([a, x, c13, c12] + F[4:5]):
            ch[6 + k] = mul(mul(v.e, i), f)
    return [y, mul(v.e2, x), mul(v.e2, c13), mul(v.e2, c12), mul(v.g, y)] + ch


def key_w(v, w, F, U0, U1):
    """kapEncW, kapEncW2: raw, the coordinates of the charts S, O, Oa, the own ones"""
    U3 = add(mult(I_, U0), mult(v.g, U1)); X, Y = mult(mult(v.e, U0), F[0]), mult(mult(v.e, U3), F[1]); K = v.es if w == 0 else ONE if w == 1 else mult(v.e, U0)
    C12, C13 = mult(X, F[2]), mult(Y, F[3]); KX = mult(K, X); R = [KX, mult(K, Y), mult(K, C12), mult(K, C13), mult(v.g, KX)]
    own = [X, Y, C12, C13, mult(mult(X, mult(U3, F[1])), F[4]), None] if w < 2 else [F[0], None, mult(F[0], F[2]), None, None, None]
    ch = [None] * 42; p = 6 * (1, 0, 2)[w]; ch[p:p + 6] = own
    return R + ch + [None] * (6 * w) + F


def key_wa(v, w, F, U0, U1):
    """kapEncWA, kapEncWA2: the same with the own coordinates of the two other weights"""
    E = key_w(v, w, F, U0, U1); E += [None] * (KEYS - len(E)); eu = mult(v.e, U0); i, j = inv(v.s), inv(U0)
    R = {(0, 1): v.es, (1, 0): inv(v.es), (2, 1): eu, (1, 2): inv(eu), (2, 0): None if i is None else mult(U0, i), (0, 2): None if j is None else mult(v.s, j)}
    for t in range(3):
        if t != w:
            q, qi, p = R[w, t], R[t, w], 47 + 6 * t; E[p + 2], E[p + 3] = F[2], F[3]
            if q is not None:
                E[p], E[p + 1] = mult(F[0], q), mult(F[1], q)
            if qi is not None and len(F) > 4:
                E[p + 4] = mult(F[4], qi)
    return E


def opt(A, B):
    return None if A is None else mult(A, B)


def key_h(v, F, U0, U1):
    """kapEncH"""
    G = v.g; U3 = add(mult(I_, U0), mult(G, U1)); q = mult(mult(I_, add(ONE, mult(G, F[1]))), F[0]); y, x = opt(inv(mult(G, F[0])), U0), opt(inv(mult(G, q)), U3)
    c13, c12, gy = mult(mult(v.e, U0), F[2]), mult(mult(v.e, U3), F[3]), opt(inv(F[0]), U0); d = mult(v.e, G); ab = [None, None, mult(mult(d, F[0]), F[2]), mult(mult(d, q), F[3]), None, None]
    return [y, x, c13, c12, gy] + [y, x, c13, c12, opt(y, mult(U3, F[4])), None] + [None] * 36 + ab * 3


def key_i(v, F, U0, U1):
    """kapEncI"""
    E, G = v.e, v.g; U3, e2 = add(mult(I_, U0), mult(G, U1)), mult(E, E); y, x = opt(inv(mult(E, F[0])), U0), opt(inv(mult(E, F[1])), U3)
    c13, c12, c23 = mult(mult(E, U0), F[2]), mult(mult(E, U3), F[3]), opt(inv(E), mult(mult(U0, U3), F[4])); a, b = mult(mult(e2, F[0]), F[2]), mult(mult(e2, F[1]), F[3])
    ab, w1 = [None, None, a, b, None, None], [inv(mult(e2, F[0])), inv(mult(e2, F[1])), a, b, mult(mult(e2, mult(F[0], F[1])), F[4]), None]
    return [y, x, c13, c12, opt(y, G)] + [y, x, c13, c12, c23, None] + [None] * 36 + ab + w1 + ab


def outward(D):
    """the disc with whole numbers at 2^-128 that holds D"""
    if D is None:
        return None
    a, b, r, d = D; a <<= KZ; b <<= KZ; x, y = nearest(a, d), nearest(b, d)
    return (x, y, -(-(abs(a - x * d) + abs(b - y * d) + (r << KZ)) // d))


def nearest(n, d):
    """the whole number nearest to n / d, a half to the even one"""
    q, r = divmod(n, d); return q + (2 * r > d or (2 * r == d and q & 1))


def keys(v, name, tag, F, U):
    """the 65 key discs of a record, exact: name of the kernel's function, tag, discs"""
    F = [base(f) for f in F]; U = [base(u) for u in U]
    E = {'kapEnc4': lambda: key4(v, tag, F, U[0]), 'kapEncT': lambda: key4(v, tag, F, U[0]), 'kapEncSes': lambda: key_ses(v, F), 'kapEncW2E': lambda: key_w2e(v, F), 'kapEncNT': lambda: key_nt(v, F),
         'kapEncW': lambda: key_w(v, tag, F, *U), 'kapEncW2': lambda: key_w(v, 2, F, *U), 'kapEncWA': lambda: key_wa(v, tag, F, *U), 'kapEncWA2': lambda: key_wa(v, 2, F, *U), 'kapEncH': lambda: key_h(v, F, *U), 'kapEncI': lambda: key_i(v, F, *U)}[name]()
    return E + [None] * (KEYS - len(E))


def cover(D):
    """the disc with whole numbers that holds all the exact discs of the list, the centre in the middle of the box of the centres"""
    if any(x is None for x in D):
        return None
    q = math.lcm(*[x[3] for x in D]); D = [(x[0] * (q // x[3]), x[1] * (q // x[3]), x[2] * (q // x[3])) for x in D]
    a, b = [nearest((min(x[i] for x in D) + max(x[i] for x in D)) << KZ, 2 * q) for i in (0, 1)]
    return (a, b, max(-(-(abs((x[0] << KZ) - a * q) + abs((x[1] << KZ) - b * q) + (x[2] << KZ)) // q) for x in D))


def length(x, y):
    """the length of (x, y) in the steps of math.hypot of Python 3.11 and later, whatever Python runs: single steps on 64-bit numbers, the lost parts of the squares and sums carried along"""
    m = max(abs(x), abs(y))
    if m == 0.0:
        return 0.0
    s = math.ldexp(1.0, -math.frexp(m)[1]); c, f, g = 1.0, 0.0, 0.0
    for v in (x * s, y * s):
        t = v * 134217729.0; h = t - (t - v); l = v - h; p = v * v; f += ((h * h - p) + 2.0 * h * l) + l * l; u = c + p; g += (c - u) + p; c = u
    r = math.sqrt(c - 1.0 + (f + g)); t = r * 134217729.0; h = t - (t - r); l = r - h; p = r * r; f -= ((h * h - p) + 2.0 * h * l) + l * l; u = c - p; g += (c - u) - p; c = u
    r += (c - 1.0 + (f + g)) / (2.0 * r)
    return r / s


def farthest(D, c0, c1):
    """the first disc of the list whose far side is farthest from (c0, c1)"""
    L = []
    for x in D:
        a, b = x[0] - c0, x[1] - c1; L.append(math.sqrt(a * a + b * b) + x[2])
    m = max(L); near = [i for i, v in enumerate(L) if v > m * (1.0 - 1e-11)]
    if len(near) > 1:                                               # too close for plain floats: the steps of math.hypot decide
        L = [length(x[0] - c0, x[1] - c1) + x[2] for x in D]; m = max(L); near = [L.index(m)]
    return D[near[0]]


def hull(D):
    """a disc with whole numbers that holds all the discs of the list: 400 steps towards the farthest one, then the radius from whole numbers"""
    if any(x is None for x in D):
        return None
    c0, c1 = sum(x[0] for x in D) / len(D), sum(x[1] for x in D) / len(D)
    for i in range(400):
        f = farthest(D, c0, c1); w = 1.0 / (i + 2); c0, c1 = c0 + (f[0] - c0) * w, c1 + (f[1] - c1) * w
    a, b, r = round(c0), round(c1), 0
    for x in D:
        n = (x[0] - a) ** 2 + (x[1] - b) ** 2; s = math.isqrt(n); r = max(r, x[2] + s + (s * s < n))
    return (a, b, r)
