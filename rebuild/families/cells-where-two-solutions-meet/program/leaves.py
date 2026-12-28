"""leaves.py: what follows from a certificate for a smaller box inside its box, in whole numbers at 2^-80: the certificate restricted to the box, the way in which the two solutions E = S/2 +- s are separated from each other
(`split`: a linear form for s with a bound of its error; `mergedA`: one disc around S/2 when that disc is not larger), and a box in six unknowns B, E, D35, D12, D13, D23 around each of the two solutions.
A certificate is a list of whole numbers as in certificates.py; only its first 116 are used here."""
import math
SC = 1 << 80; N = 11; up = lambda a, b: -((-a) // b)
PAIRS = [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]


# polynomials of second order over the box, with a rest: (c, [l0, l1, l2], [q00, q01, q02, q11, q12, q22], e); a complex value is a pair of them
def add(a, b): return (a[0] + b[0], [x + y for x, y in zip(a[1], b[1])], [x + y for x, y in zip(a[2], b[2])], a[3] + b[3])
def neg(a): return (-a[0], [-x for x in a[1]], [-x for x in a[2]], a[3])
def con(x): return (x, [0, 0, 0], [0] * 6, 0)


class Box2:
    """the unknowns of a certificate as linear forms over its box, and products of such forms up to second order"""
    def __init__(s, o):
        s.o = o; s.pc = o[0:3]; s.h = h = o[3:6]; s.slack = 1 + sum(up(t, SC) + 1 for t in h) + sum(up(h[a] * h[b], SC * SC) + 1 for a, b in PAIRS)
    def var(s, i):
        if i < 3: return ((s.pc[i], [SC if t == i else 0 for t in range(3)], [0] * 6, 0), con(0))
        j = i - 3; o = s.o; return ((o[6 + j], o[50 + 3 * j:53 + 3 * j], [0] * 6, o[28 + j]), (o[17 + j], o[83 + 3 * j:86 + 3 * j], [0] * 6, o[39 + j]))
    def lin(s, a): return up(sum(abs(x) * h for x, h in zip(a[1], s.h)), SC)
    def quad(s, a): return up(sum(abs(q) * s.h[u] * s.h[v] for (u, v), q in zip(PAIRS, a[2])), SC * SC)
    def dev(s, a): return s.lin(a) + s.quad(a) + a[3]
    def mul(s, a, b):
        c = a[0] * b[0] // SC; l = [(a[0] * y + b[0] * x) // SC for x, y in zip(a[1], b[1])]
        q = [(a[0] * b[2][i] + b[0] * a[2][i] + a[1][u] * b[1][v] + (a[1][v] * b[1][u] if u != v else 0)) // SC for i, (u, v) in enumerate(PAIRS)]; la, lb = s.lin(a), s.lin(b)
        r = abs(a[0]) * b[3] + abs(b[0]) * a[3] + (la + s.quad(a) + a[3]) * (lb + s.quad(b) + b[3]) - la * lb; return (c, l, q, up(r, SC) + s.slack)
    def cmul(s, z, w): return (add(s.mul(z[0], w[0]), neg(s.mul(z[1], w[1]))), add(s.mul(z[0], w[1]), s.mul(z[1], w[0])))
    def size(s, z): return add(s.mul(z[0], z[0]), neg(s.mul(z[1], neg(z[1]))))          # |z|^2, the real part of z times its conjugate


cadd = lambda z, w: (add(z[0], w[0]), add(z[1], w[1])); csub = lambda z, w: (add(z[0], neg(w[0])), add(z[1], neg(w[1]))); cst = lambda a, b=0: (con(a), con(b))


def restrict(o, lo, hi):
    """the certificate o (116 numbers) on the box [lo, hi] inside its box: centre moved along the slopes, radii enlarged by the rounding"""
    pc, h = [], []
    for t in range(3):
        a, b, A = lo[t], hi[t], o[t] - o[3 + t]; B = o[t] + o[3 + t]; assert A <= a <= b <= B, 'box outside'; d = b - a
        if d % 2 == 0: c, k = a + d // 2, d // 2
        else:
            c, k = a + (d - 1) // 2, (d + 1) // 2
            if c - k < A: c, k = a + (d + 1) // 2, (d + 1) // 2
        assert A <= c - k and c + k <= B and c - k <= a and b <= c + k; pc.append(c); h.append(k)
    c_, r_ = [], []
    for i in range(22): n = o[6 + i] * SC + sum(o[50 + 3 * i + t] * (pc[t] - o[t]) for t in range(3)); c = (2 * n + SC) // (2 * SC); c_.append(c); r_.append(o[28 + i] + up(abs(c * SC - n), SC))
    return pc + h + c_ + r_ + o[50:116]


def root(a, b, T):
    """the square root (real part >= 0) of a + b i, a and b whole numbers, times 2^T"""
    a, b = a << 2 * T, b << 2 * T; r = math.isqrt(a * a + b * b); u = math.isqrt((r + abs(a)) // 2)
    if u == 0: return 0, 0
    v = abs(b) // (2 * u); x, y = (u, v) if a >= 0 else (v, u); return x, (-y if b < 0 else y)


def near(n, d):          # the nearest whole number of n / d
    if d < 0: n, d = -n, -d
    q, r = divmod(n, d); return q + (2 * r > d or 2 * r == d and q & 1)


def separate(o):
    """the way of separation of the restricted certificate: ('mergedA', r, c) or ('split', s0, a, c, l, e, L, d)"""
    X = Box2(o); S, P = X.var(4), X.var(5); D = csub(X.cmul(cst(SC // 4), X.cmul(S, S)), P)          # S^2 / 4 - P
    m = X.size(D); c = max(m[0] + X.dev(m) + 1, 1); n = c * SC ** 3; r = math.isqrt(math.isqrt(n)); r += r ** 4 < n; one = ('mergedA', r, c)
    sr, si, pr, pi = o[7], o[18], o[8], o[19]; T = 200; a, b = sr * sr - si * si - 4 * SC * pr, 2 * sr * si - 4 * SC * pi          # 4 SC^2 (S^2/4 - P) at the centre
    if a == b == 0: return one
    x, y = root(a, b, T); s0 = (near(x, 2 << T), near(y, 2 << T)); q = []          # s0 = root / (2 SC), at 2^-80
    for t in range(3):          # derivative of s: (S S' / 2 - P') / (2 s)
        vr, vi, wr, wi = o[53 + t], o[86 + t], o[56 + t], o[89 + t]; nr, ni = sr * vr - si * vi - 2 * SC * wr, sr * vi + si * vr - 2 * SC * wi; d = 2 * (x * x + y * y); q.append((near((nr * x + ni * y) << T, d), near((ni * x - nr * y) << T, d)))
    s = cst(*s0)
    for t in range(3): s = cadd(s, X.cmul(cst(*q[t]), csub(X.var(t), cst(o[t]))))
    m = X.size(csub(D, X.cmul(s, s))); c = max(m[0] + X.dev(m) + 1, 1); m = X.size(s); l = m[0] - X.dev(m) - 1
    if l <= 0: return one
    e = math.isqrt(c * SC); e += e * e < c * SC; L = math.isqrt(l * SC)
    if e * SC >= L * L: return one
    d = L - math.isqrt(L * L - e * SC)
    return ('split', s0, q, c, l, e, L, d) if 0 <= d <= L and e * SC <= d * (2 * L - d) and d < r else one


# linear forms with a rest: (c, [l0, l1, l2], e)
def discs(o, way):
    """the two boxes in the six unknowns: 66 numbers each"""
    h = o[3:6]; sl = sum(up(t, SC) + 1 for t in h); lin = lambda a: up(sum(abs(x) * k for x, k in zip(a[1], h)), SC) + a[2]; ad = lambda a, b: (a[0] + b[0], [x + y for x, y in zip(a[1], b[1])], a[2] + b[2]); ne = lambda a: (-a[0], [-x for x in a[1]], a[2])
    def mu(a, b): return (a[0] * b[0] // SC, [(a[0] * y + b[0] * x) // SC for x, y in zip(a[1], b[1])], up(abs(a[0]) * b[2] + abs(b[0]) * a[2] + lin(a) * lin(b), SC) + 1 + sl)
    cm = lambda z, w: (ad(mu(z[0], w[0]), ne(mu(z[1], w[1]))), ad(mu(z[0], w[1]), mu(z[1], w[0]))); ca = lambda z, w: (ad(z[0], w[0]), ad(z[1], w[1])); cs = lambda z, w: (ad(z[0], ne(w[0])), ad(z[1], ne(w[1]))); co = lambda a, b=0: ((a, [0, 0, 0], 0), (b, [0, 0, 0], 0))
    def va(i):
        if i < 3: return ((o[i], [SC if t == i else 0 for t in range(3)], 0), (0, [0, 0, 0], 0))
        j = i - 3; return ((o[6 + j], o[50 + 3 * j:53 + 3 * j], o[28 + j]), (o[17 + j], o[83 + 3 * j:86 + 3 * j], o[39 + j]))
    half = cm(co(SC // 2), va(4)); m = way[1] if way[0] == 'mergedA' else way[-1]; out = []
    if way[0] == 'split':
        s = co(*way[1])
        for t in range(3): s = ca(s, cm(co(*way[2][t]), cs(va(t), co(o[t]))))
    for side in (0, 1):
        if way[0] == 'mergedA' and side: out.append(out[0]); break
        z = half if way[0] == 'mergedA' else ca(half, s) if side == 0 else cs(half, s); E = ca(z, ((0, [0, 0, 0], m), (0, [0, 0, 0], m))); U = [va(3), E] + [ca(va(a), cm(va(a + 1), E)) for a in (6, 8, 10, 12)]
        out.append(o[:6] + [u[0][0] for u in U] + [u[1][0] for u in U] + [u[0][2] for u in U] + [u[1][2] for u in U] + [v for u in U for v in u[0][1]] + [v for u in U for v in u[1][1]])
    return out


def way_text(w, pc):
    if w[0] == 'mergedA': return '(.mergedA (%d) (%d))' % (w[1], w[2])
    s = '(.cst (%d) (%d))' % w[1]
    for t in range(3): s = '(.add %s (.mul (.cst (%d) (%d)) (.sub (.var %d) (.cst (%d) (0)))))' % (s, *w[2][t], t, pc[t])
    return '(.split %s (%d) (%d) (%d) (%d) (%d))' % (s, *w[3:])
