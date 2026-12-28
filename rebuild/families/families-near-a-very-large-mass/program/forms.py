"""Linear forms with error bound over a small box: f = (c, g1, g2, g3, g4, e) stands for c + g1 x1 + g2 x2 + g3 x3 + g4 x4 + error,
|x_i| <= 1, |error| <= e; c and g_i are Gaussian whole numbers at the scale 2^64.  The operations give the results of the Lean library HDP1.KLF, bit for bit."""
import math
from series import monos

Z = (0, 0)
T64 = 1 << 64


def nU(a):               # upper bound of |a|
    x, y = abs(a[0]), abs(a[1])
    return y + (x + 1) // 2 if x <= y else x + (y + 1) // 2


def nL(a):               # lower bound of |a|
    x, y = abs(a[0]), abs(a[1])
    return max(x, y, (x + y) * 45 // 64)


def gadd(a, b): return a[0] + b[0], a[1] + b[1]
def gsub(a, b): return a[0] - b[0], a[1] - b[1]
def gneg(a): return -a[0], -a[1]
def gmul(a, b): return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]
def grd(a): return a[0] >> 64, a[1] >> 64
def width(f): return nU(f[1]) + nU(f[2]) + nU(f[3]) + nU(f[4])
def add(a, b): return gadd(a[0], b[0]), gadd(a[1], b[1]), gadd(a[2], b[2]), gadd(a[3], b[3]), gadd(a[4], b[4]), a[5] + b[5]
def sub(a, b): return gsub(a[0], b[0]), gsub(a[1], b[1]), gsub(a[2], b[2]), gsub(a[3], b[3]), gsub(a[4], b[4]), a[5] + b[5]
def neg(a): return gneg(a[0]), gneg(a[1]), gneg(a[2]), gneg(a[3]), gneg(a[4]), a[5]
def cst(n): return (n << 64, 0), Z, Z, Z, Z, 0


ZERO, ONE, TWO = cst(0), cst(1), cst(2)
HALF = ((1 << 63, 0), Z, Z, Z, Z, 0)


def mul(a, b):
    ac, bc = a[0], b[0]
    al, bl = width(a), width(b)
    f = lambda i: grd(gadd(gmul(ac, b[i]), gmul(bc, a[i])))
    return grd(gmul(ac, bc)), f(1), f(2), f(3), f(4), (((nU(ac) + al + a[5]) * b[5] + (nU(bc) + bl) * a[5] + al * bl) >> 64) + 11


def mag(f): return nU(f[0]) + width(f) + f[5]
def low(f): return nL(f[0]) - (width(f) + f[5])


class Fail(Exception):
    pass


def inv(z):
    cx, cy = z[0]
    n = cx * cx + cy * cy
    if n == 0:
        raise Fail('inverse of 0')
    k = (cx * (1 << 128) // n, -(cy * (1 << 128) // n))
    h = lambda g: gneg(grd(gmul(grd(gmul(g, k)), k)))
    w = (k, h(z[1]), h(z[2]), h(z[3]), h(z[4]), 0)
    e = mag(sub(mul(z, w), ONE))
    if e * 2 > T64:
        raise Fail('inverse')
    return w[:5] + (mag(w) * e // (T64 - e) + 1,)


def sre(f): return abs(f[1][0]) + abs(f[2][0]) + abs(f[3][0]) + nU(f[4]) + f[5]      # how far the real part can be from that of c
def sim(f): return abs(f[1][1]) + abs(f[2][1]) + abs(f[3][1]) + nU(f[4]) + f[5]      # the same for the imaginary part
def reF(f): return (f[0][0], 0), (f[1][0], 0), (f[2][0], 0), (f[3][0], 0), Z, f[5] + nU(f[4])
def imF(f): return (f[0][1], 0), (f[1][1], 0), (f[2][1], 0), (f[3][1], 0), Z, f[5] + nU(f[4])
def plus(f, d): return ((f[0][0] + d, f[0][1]),) + tuple(f[1:])


# monomials up to degree 4 over a box B = (centre and half width for r, t, v), each out of a smaller one
PLAN = [(0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 3), (4, 1), (4, 2), (4, 3), (5, 2), (5, 3), (6, 3), (7, 2), (7, 3), (8, 3), (9, 3), (10, 1), (10, 2), (10, 3), (11, 2), (11, 3), (12, 3), (13, 2), (13, 3),
        (14, 3), (15, 3), (16, 2), (16, 3), (17, 3), (18, 3), (19, 3)]
_e = [(0, 0, 0)]
for _p, _k in PLAN:
    _t = list(_e[_p])
    _t[_k - 1] += 1
    _e.append(tuple(_t))
assert _e == monos(4)


def monomials(B):
    F = [(T64, (0, 0, 0), 0)]
    for p, k in PLAN:
        c, g, r = F[p]
        A, W = B[2 * k - 2], B[2 * k - 1]
        G = [g[0] * A, g[1] * A, g[2] * A]
        G[k - 1] += c * W
        F.append((c * A >> 64, tuple(x >> 64 for x in G), ((abs(W) * (abs(g[0]) + abs(g[1]) + abs(g[2])) + r * (abs(A) + abs(W))) >> 64) + 5))
    return F


def _sum(F, cs):
    c = g1 = g2 = g3 = r = 0
    for m, a in zip(F, cs):
        c += a * m[0]
        g1 += a * m[1][0]
        g2 += a * m[1][1]
        g3 += a * m[1][2]
        r += abs(a) * m[2]
    return c, g1, g2, g3, r


def value(P, F):         # a printed polynomial over the box of F
    a, b = _sum(F, P[0]), _sum(F, P[1])
    return grd((a[0], b[0])), grd((a[1], b[1])), grd((a[2], b[2])), grd((a[3], b[3])), Z, (a[4] >> 64) + 1 + (b[4] >> 64) + 1 + P[2] + P[3] + 8


def parameter(k, p, h, A, W):
    w = ((h * W) >> 64, 0)
    return (p + ((h * A) >> 64), 0), w if k == 1 else Z, w if k == 2 else Z, w if k == 3 else Z, Z, 2


def forms(c, P, B):      # the three parameters and the unknowns over the box B
    F = monomials(B)
    return [parameter(k, c['pc'][k - 1], c['h'][k - 1], B[2 * k - 2], B[2 * k - 1]) for k in (1, 2, 3)], [value(p, F) for p in P]


def gdiv(g, t):
    n = t[0] * t[0] + t[1] * t[1]
    return (g[0] * t[0] + g[1] * t[1]) * (1 << 63) // n, (g[1] * t[0] - g[0] * t[1]) * (1 << 63) // n


def root(H, t): return t, gdiv(H[1], t), gdiv(H[2], t), gdiv(H[3], t), Z, 0           # a square root of H beside the number t
def disc(f, d): return f[:4] + ((d, 0), f[5])                                          # f and a disc of radius d


def csqrt(c):
    x, y = c[0] << 64, c[1] << 64
    m = math.isqrt(x * x + y * y)
    a, b = math.isqrt(max(0, (m + x) >> 1)), math.isqrt(max(0, (m - x) >> 1))
    return a, b if y >= 0 else -b


FULL = (0, T64 + (1 << 31), 0, T64 + 3 * (1 << 30), 0, T64 + 5 * (1 << 29))            # the whole box, a little widened


def halves(B, a):
    w = B[2 * a + 1]
    h = w >> 1
    assert h + h == w
    L, R = list(B), list(B)
    L[2 * a] -= h
    R[2 * a] += h
    L[2 * a + 1] = R[2 * a + 1] = h
    return tuple(L), tuple(R)
