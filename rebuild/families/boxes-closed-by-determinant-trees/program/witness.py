"""The numbers of the trees: whole numbers in units of 2^-30 or 2^-24 (use).

A box has four real parameters x3, y3, x4, y4 (two of the four points stand at 0 and 1).  A linear form (c, g0, g1, g2, g3, r) stands for
c + g0 t0 + g1 t1 + g2 t2 + g3 t3 + e with |t| <= 1 and |e| <= r; tm* are the operations of these forms with outward rounding, the same as in the test
that the kernel evaluates; ctm* the same for complex numbers (two forms).  A witness is a form for a quotient, a power or a root, found in double precision
and rounded; its last number bounds the error and is computed exactly from the residue.  The order of the operations is part of the result."""
import math
from plain_numbers import csqrt, size



def use(bits):
    """the unit of all numbers: 2^-30, or 2^-24 with the sharper error bounds and other scales of the second family"""
    global S, S2, S3, S4, S6, HALF_S, THREE_HALF_S, THREE_Q_S2, I, ONE, CONE, SHARP
    S = 1 << bits
    S2, S3, S4, S6 = S ** 2, S ** 3, S ** 4, S ** 6
    HALF_S, THREE_HALF_S, THREE_Q_S2 = S // 2, 3 * (S // 2), 3 * (S2 // 4)
    I, SHARP = 1.0 / S, bits == 24
    ONE = (S, 0, 0, 0, 0, 0)
    CONE = (ONE, ZERO)


ZERO = (0, 0, 0, 0, 0, 0)
use(30)


def up(a, b=None):
    b = b or S
    return (a + b - 1) // b


def root_down(n):
    return math.isqrt(n) if n > 0 else 0


def root_up(n):
    if n <= 0:
        return 0
    x = math.isqrt(n)
    return x if x * x == n else x + 1


def cube_root_down(n):
    x = int(round(n ** (1.0 / 3.0)))
    while (x + 1) ** 3 <= n:
        x += 1
    while x > 0 and x ** 3 > n:
        x -= 1
    return x


def cube_root_up(n):
    x = cube_root_down(n)
    return x if x ** 3 == n else x + 1


# ---------------------------------------------------------------- linear forms
def var(iv, axis):
    mid = (iv[0] + iv[1]) // 2
    f = [mid, 0, 0, 0, 0, 0]
    f[axis + 1] = iv[1] - mid
    return tuple(f)


def gsum(a):
    return abs(a[1]) + abs(a[2]) + abs(a[3]) + abs(a[4])


def lo(a):
    return a[0] - gsum(a) - a[5]


def hi(a):
    return a[0] + gsum(a) + a[5]


def most(a):
    return abs(a[0]) + gsum(a) + a[5]


def add(a, b):
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3], a[4] + b[4], a[5] + b[5])


def sub(a, b):
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2], a[3] - b[3], a[4] - b[4], a[5] + b[5])


def neg(a):
    return (-a[0], -a[1], -a[2], -a[3], -a[4], a[5])


def times(k, a):
    return (k * a[0], k * a[1], k * a[2], k * a[3], k * a[4], abs(k) * a[5])


def scale(k, a):
    return (k * a[0] // S, k * a[1] // S, k * a[2] // S, k * a[3] // S, k * a[4] // S, up(abs(k) * a[5]) + 5)


def mul(a, b):
    ac, a0, a1, a2, a3, ar = a
    bc, b0, b1, b2, b3, br = b
    ga = abs(a0) + abs(a1) + abs(a2) + abs(a3)
    gb = abs(b0) + abs(b1) + abs(b2) + abs(b3)
    rem = ga * gb + (abs(ac) + ga) * br + (abs(bc) + gb) * ar + ar * br
    return (ac * bc // S, (ac * b0 + bc * a0) // S, (ac * b1 + bc * a1) // S, (ac * b2 + bc * a2) // S, (ac * b3 + bc * a3) // S, up(rem) + 5)


def sq(a):
    return mul(a, a)


CZERO = (ZERO, ZERO)


def cadd(a, b):
    return (add(a[0], b[0]), add(a[1], b[1]))


def csub(a, b):
    return (sub(a[0], b[0]), sub(a[1], b[1]))


def cneg(a):
    return (neg(a[0]), neg(a[1]))


def conj(a):
    return (a[0], neg(a[1]))


def cscale(k, a):
    return (scale(k, a[0]), scale(k, a[1]))


def cmul(a, b):
    return (sub(mul(a[0], b[0]), mul(a[1], b[1])), add(mul(a[0], b[1]), mul(a[1], b[0])))


def least(z):
    r = max(lo(z[0]), -hi(z[0]), 0)
    s = max(lo(z[1]), -hi(z[1]), 0)
    return max(r, s)


def cmost(z):
    return most(z[0]) + most(z[1])


def centre(z):
    return complex(z[0][0] * I, z[1][0] * I)


# ---------------------------------------------------------------- witnesses
def quotient(num, den):
    d = max(lo(den), -hi(den), 0)
    dc, nc = den[0] * I, num[0] * I
    wc = nc / dc
    w = [int(round(wc * S))] + [int(round(((num[k] * I - wc * (den[k] * I)) / dc) * S)) for k in (1, 2, 3, 4)] + [0]
    w[5] = up(most(sub(num, mul(den, tuple(w)))) * S, d)
    return tuple(w)


def bound(q, y, d):
    """the error of a root y from the residue q"""
    if not SHARP or q > y * y * d:
        return up(q, y * d)
    r = y - root_down(y * y - up(q, d))
    while r * (2 * y - r) * d < q:
        r += 1
    return r


def power(r2, five):
    """r^-3 or r^-5 from r^2"""
    c, d = r2[0] * I, lo(r2)
    y, dy = (c ** -2.5, -2.5 * (c ** -3.5)) if five else (c ** -1.5, -1.5 * (c ** -2.5))
    w = (int(round(y * S)), int(round(dy * r2[1])), int(round(dy * r2[2])), int(round(dy * r2[3])), int(round(dy * r2[4])), 0)
    v = mul(w, r2) if not five else mul(w, sq(r2)) if SHARP else mul(mul(w, r2), r2)
    q = most(sub(ONE, mul(sq(v), r2)))
    return w[:5] + (bound(q * (S6 if five else S4), lo(w), d ** (5 if five else 3)),)


def inverse_root(z):
    """z^(-1/2)"""
    zc = centre(z)
    y = 1.0 / csqrt(zc)
    d = -0.5 * y / zc
    g = [y] + [d * complex(z[0][k] * I, z[1][k] * I) for k in (1, 2, 3, 4)]
    w = tuple(tuple(int(round(x * S)) for x in p) + (0,) for p in ([v.real for v in g], [v.imag for v in g]))
    v = cmul(w, cmul(w, z)) if SHARP else cmul(cmul(w, w), z)
    r = bound(cmost(csub(CONE, v)) * S2, least(w), least(z))
    return (w[0][:5] + (r,), w[1][:5] + (r,))


def cquotient(num, den):
    dc, nc = centre(den), centre(num)
    wc = nc / dc
    g = [wc] + [(complex(num[0][k] * I, num[1][k] * I) - wc * complex(den[0][k] * I, den[1][k] * I)) / dc for k in (1, 2, 3, 4)]
    w = tuple(tuple(int(round(x * S)) for x in p) + (0,) for p in ([v.real for v in g], [v.imag for v in g]))
    r = up(cmost(csub(num, cmul(den, w))) * S, least(den))
    return (w[0][:5] + (r,), w[1][:5] + (r,))


# ---------------------------------------------------------------- the four points
PERMS = ((0, 1, 2, 3), (1, 0, 2, 3), (0, 2, 1, 3), (2, 3, 0, 1))
PAIR = {(0, 1): 0, (0, 2): 1, (0, 3): 2, (1, 2): 3, (1, 3): 4, (2, 3): 5}
PAIR.update({(b, a): p for (a, b), p in list(PAIR.items())})
MINUS = {0: (5,), 1: (1,), 2: (1, 5), 5: (1, 3), 13: (0,)}      # pairs with the other sign, by row


def clamp(row, b):
    x3, y3, x4, y4 = b
    return (x3, (max(0, y3[0]), y3[1]), x4, (max(0, y4[0]), y4[1]) if row in (1, 2, 5) else y4)


class Place:
    """a box, its coordinates, squares of the distances and areas"""
    def __init__(self, row, b):
        self.row, self.box = row, b
        x3, y3, x4, y4 = self.x = var(b[0], 0), var(b[1], 1), var(b[2], 2), var(b[3], 3)
        o3, o4 = sub(ONE, x3), sub(ONE, x4)
        self.r2 = (ONE, add(sq(x3), sq(y3)), add(sq(x4), sq(y4)), add(sq(o3), sq(y3)), add(sq(o4), sq(y4)), add(sq(sub(x3, x4)), sq(sub(y3, y4))))
        self.ds = (sub(mul(y3, o4), mul(o3, y4)), sub(mul(y3, x4), mul(x3, y4)), y4, neg(y3))
        self.r3 = tuple(power(r, 0) for r in self.r2)
        self.e = tuple(neg(w) if p in MINUS.get(row, ()) else w for p, w in enumerate(self.r3))

    def determinant(self):
        e = self.e
        a0, p0, a1, p1, a2, p2 = add(e[0], e[5]), mul(e[0], e[5]), add(e[1], e[4]), mul(e[1], e[4]), add(e[2], e[3]), mul(e[2], e[3])
        return sub(mul(sub(a0, a1), sub(p0, p2)), mul(sub(a0, a2), sub(p0, p1)))

    def lam(self, pick=None):
        """the multiplier: which of the three equations, and the quotient"""
        e = self.e
        a0, p0, a1, p1, a2, p2 = add(e[0], e[5]), mul(e[0], e[5]), add(e[1], e[4]), mul(e[1], e[4]), add(e[2], e[3]), mul(e[2], e[3])
        best, width = None, None
        for k, (n, d) in enumerate(((sub(p0, p1), sub(a0, a1)), (sub(p0, p2), sub(a0, a2)), (sub(p1, p2), sub(a1, a2)))):
            if pick is not None and k != pick:
                continue
            if max(lo(d), -hi(d), 0) <= 0 or abs(d[0] * I) < 1e-12:
                continue
            q = quotient(n, d)
            if pick is not None or hi(q) <= S:
                return k, q
            w = gsum(q) + q[5]
            if best is None or w < width:
                best, width = (k, q), w
        return best

    def masses(self, k, ix, lam):
        """ratios to the mass k, each from the point ix[l], and the masses"""
        s = [sub(self.e[p], lam) for p in range(6)]
        rs = tuple(ONE if m == k else quotient(mul(self.ds[m], s[PAIR[ix[m], k]]), mul(self.ds[k], s[PAIR[ix[m], m]])) for m in range(4))
        inv = quotient(ONE, add(add(rs[0], rs[1]), add(rs[2], rs[3])))
        self.m = tuple(mul(r, inv) for r in rs)
        return rs, inv

    def from_centre(self):
        x3, y3, x4, y4 = self.x
        m = self.m
        cx = add(add(m[1], mul(m[2], x3)), mul(m[3], x4))
        cy = add(mul(m[2], y3), mul(m[3], y4))
        return ((neg(cx), neg(cy)), (sub(ONE, cx), neg(cy)), (sub(x3, cx), sub(y3, cy)), (sub(x4, cx), sub(y4, cy)))


def shrink(old, f):
    """the part of the box old where the form f can be 0"""
    g, c, r, new = gsum(f), f[0], f[5], []
    for a in range(4):
        iv, ga = old[a], f[a + 1]
        bound = g - abs(ga) + r
        mid = (iv[0] + iv[1]) // 2
        half = iv[1] - mid
        x, y = iv
        if half > 0 and ga != 0:
            if ga > 0:
                p, q = mid + (-c - bound) * half // ga, mid + up((bound - c) * half, ga)
            else:
                p, q = mid + (c - bound) * half // -ga, mid + up((c + bound) * half, -ga)
            x, y = max(iv[0], p), min(iv[1], q)
        new.append((x, y))
    return tuple(new)


# ---------------------------------------------------------------- the 128 combinations of signs, the matrix
SIGNS = [((1, 1 if a & 1 else -1, 1 if a & 2 else -1, 1 if a & 4 else -1), (1 if b & 1 else -1, 1 if b & 2 else -1, 1 if b & 4 else -1, 1 if b & 8 else -1))
         for a in range(8) for b in range(16)]


def products(v):
    return (cmul(v[0], conj(v[0])), cmul(v[1], conj(v[1])), cmul(v[2], conj(v[2])), cmul(v[3], conj(v[3])), cmul(v[0], conj(v[1])), cmul(v[0], conj(v[2])),
            cmul(v[0], conj(v[3])), cmul(v[1], conj(v[2])), cmul(v[1], conj(v[3])), cmul(v[2], conj(v[3])))


def signed(ip, i):
    (a0, a1, a2, a3), (b0, b1, b2, b3) = SIGNS[i]

    def plus(s, t, acc):
        return acc if s == 0 else add(acc, times(s, t))
    r = add(add(times(b0 * a0, ip[0][0]), times(b1 * a1, ip[1][0])), add(times(b2 * a2, ip[2][0]), times(b3 * a3, ip[3][0])))
    pairs = ((9, a2, a3, b2, b3), (8, a1, a3, b1, b3), (7, a1, a2, b1, b2), (6, a0, a3, b0, b3), (5, a0, a2, b0, b2), (4, a0, a1, b0, b1))
    m = ZERO
    for j, p, q, u, v in pairs:
        r = plus(u * q + v * p, ip[j][0], r)
        m = plus(u * q - v * p, ip[j][1], m)
    return r, m


def length(ip, i):
    (a0, a1, a2, a3), _ = SIGNS[i]
    d = add(add(ip[0][0], ip[1][0]), add(ip[2][0], ip[3][0]))
    return add(d, times(2, add(add(add(times(a0 * a1, ip[4][0]), times(a0 * a2, ip[5][0])), add(times(a0 * a3, ip[6][0]), times(a1 * a2, ip[7][0]))),
                               add(times(a1 * a3, ip[8][0]), times(a2 * a3, ip[9][0])))))


def inverse8(m):
    n = 8
    a = [list(r) + [1.0 + 0j if i == j else 0.0 + 0j for j in range(n)] for i, r in enumerate(m)]
    for c in range(n):
        p = max(range(c, n), key=lambda r: size(a[r][c]))
        a[c], a[p] = a[p], a[c]
        v = 1.0 / a[c][c]
        a[c] = [x * v for x in a[c]]
        for r in range(n):
            if r != c and a[r][c] != 0j:
                f, x, y = a[r][c], a[r], a[c]
                for k in range(c, 2 * n):
                    x[k] -= f * y[k]
    return [r[n:] for r in a]


def matrix(perm, m, q, minus, ilam, r3, r5, w1, w2, bn, cb):
    """the 8 x 8 matrix of the linearised equations for one order of the points, in the centre of the box: complex whole numbers in units of 1/S,
    every product rounded down as in the operations above (the centre of a product of two forms needs only their centres)"""
    def M_(x, y):
        return (x[0] * y[0] // S - x[1] * y[1] // S, x[0] * y[1] // S + x[1] * y[0] // S)

    def P(x, y):
        return (x[0] + y[0], x[1] + y[1])

    def D_(x, y):
        return (x[0] - y[0], x[1] - y[1])

    def N(x):
        return (-x[0], -x[1])

    def K(k, x):
        return (k * x[0] // S, k * x[1] // S)
    a, b, c, d = PERMS[perm]
    A, B, C, D = [(m[k], 0) for k in (a, b, c, d)]
    M, E, Z = P(A, B), (S, 0), (0, 0)

    def pair(p, s):
        k = PAIR[p, s]
        sg = -1 if k in minus else 1
        f = (sg * THREE_HALF_S * (r5[k] * ilam // S) // S, 0)
        z = D_(q[p], q[s])
        z2 = M_(z, z)
        return (sg * HALF_S * (r3[k] * ilam // S) // S, 0), M_(f, z2), M_(f, (z2[0], -z2[1]))
    (cac, aac, gac), (cad, aad, gad), (cbc, abc, gbc), (cbd, abd, gbd), (ccd, acd, gcd), (k12, p12, q12) = [pair(*x) for x in ((a, c), (a, d), (b, c), (b, d), (c, d), (a, b))]
    cM, aM, gM = M_(M, k12), M_(M, p12), M_(M, q12)
    s1, s2 = P(M_(C, cac), M_(D, cad)), P(M_(C, cbc), M_(D, cbd))
    a1, a2 = P(M_(C, aac), M_(D, aad)), P(M_(C, abc), M_(D, abd))
    g1, g2 = P(M_(C, gac), M_(D, gad)), P(M_(C, gbc), M_(D, gbd))
    ds, da, dg = D_(s1, s2), D_(a1, a2), D_(g1, g2)
    w12, CM, DM, CD = M_(w1, w2), M_(C, M), M_(D, M), M_(C, D)

    def mix(x, y):
        return P(x, M_(w2, D_(y, x)))
    c12, c11, a11, a12, g12 = mix(cad, cbd), mix(cac, cbc), mix(aac, abc), mix(aad, abd), mix(gad, gbd)
    s, t, g = D_(s1, M_(w2, ds)), D_(a1, M_(w2, da)), D_(g1, M_(w2, dg))
    u4 = K(cb, P(M_(w1, bn[a]), M_(w2, bn[b])))
    u5 = K(cb, D_(bn[a], bn[b]))
    u6 = K(cb, M_(D, bn[d]))
    v1 = K(cb, M_(w12, D_(bn[a], bn[b])))
    R = [
        [P(E, s), M_(w12, ds), N(M_(DM, c12)), t, M_(w12, da), N(M_(C, a11)), N(M_(D, a12)), Z],
        [ds, P(E, P(cM, D_(s1, M_(w1, ds)))), N(M_(DM, D_(cad, cbd))), da, P(aM, D_(a1, M_(w1, da))), N(M_(C, D_(aac, abc))), N(M_(D, D_(aad, abd))), Z],
        [N(M_(CM, c11)), N(M_(CM, M_(w12, D_(cac, cbc)))), N(M_(M_(CD, M), ccd)), N(M_(CM, a11)), N(M_(CM, M_(w12, D_(aac, abc)))),
         P(M_(CM, a11), M_(CD, acd)), N(M_(CD, acd)), Z],
        [N(s), N(M_(w12, ds)), P(D, M_(DM, c12)), N(t), N(M_(w12, da)), M_(C, a11), M_(D, a12), Z],
        [g, M_(w12, dg), N(M_(DM, g12)), P(E, s), M_(w12, ds), N(M_(C, c11)), N(M_(D, c12)), u4],
        [dg, P(gM, D_(g1, M_(w1, dg))), N(M_(DM, D_(gad, gbd))), ds, P(E, P(cM, D_(s1, M_(w1, ds)))), N(M_(C, D_(cac, cbc))), N(M_(D, D_(cad, cbd))), u5],
        [N(M_(DM, g12)), N(M_(DM, M_(w12, D_(gad, gbd)))), M_(DM, P(M_(M, g12), M_(C, gcd))), N(M_(DM, c12)), N(M_(DM, M_(w12, D_(cad, cbd)))),
         N(M_(CD, ccd)), P(D, P(M_(DM, c12), M_(CD, ccd))), u6],
        [u4, v1, u6, Z, Z, Z, Z, Z]]
    return [[complex(x * I, y * I) for x, y in r] for r in R]
