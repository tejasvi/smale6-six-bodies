"""exact.py: the whole-number arithmetic of the checks. Unit 2^-80 (one = SC) for the cells and the limit certificates, 2^-36 for the strips.
Everything here is exact: products are rounded outward to the unit, as the Lean definitions of the same name do it."""
from math import isqrt

SC = 1 << 80


def up(a, b=SC):
    return -((-a) // b)


# ---- intervals (lo, hi) and complex boxes (re, im)
def imul(a, b):
    p = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return min(p) // SC, up(max(p))


def isq(a):
    if a[0] >= 0:
        return a[0] * a[0] // SC, up(a[1] * a[1])
    if a[1] <= 0:
        return a[1] * a[1] // SC, up(a[0] * a[0])
    return 0, up(max(a[0] * a[0], a[1] * a[1]))


def cadd(z, w):
    return (z[0][0] + w[0][0], z[0][1] + w[0][1]), (z[1][0] + w[1][0], z[1][1] + w[1][1])


def csub(z, w):
    return (z[0][0] - w[0][1], z[0][1] - w[0][0]), (z[1][0] - w[1][1], z[1][1] - w[1][0])


def cmul(z, w):
    a, b, c, d = imul(z[0], w[0]), imul(z[1], w[1]), imul(z[0], w[1]), imul(z[1], w[0])
    return (a[0] - b[1], a[1] - b[0]), (c[0] + d[0], c[1] + d[1])


def size(z):
    """bounds of the absolute value"""
    a, b = isq(z[0]), isq(z[1])
    lo, hi = (a[0] + b[0]) * SC, (a[1] + b[1]) * SC
    return isqrt(lo) if lo > 0 else 0, isqrt(hi) + 1 if hi > 0 else 1


def cube(z):
    return cmul(z, cmul(z, z))


def point(re, im):
    return (re, re), (im, im)


def disc(re, im, r):
    return (re - r, re + r), (im - r, im + r)


def real(lo, hi):
    return (lo, hi), (0, 0)


# ---- affine forms c + l0 e0 + l1 e1 +- e in the two parameters: tuples (c, l0, l1, e); the half widths of the parameters are h
class Affine:
    def __init__(self, h):
        self.h = h
        self.step = 1 + sum(up(t) + 1 for t in h)            # what a product adds for its own rounding

    def lin(self, a):
        return up(abs(a[1]) * self.h[0] + abs(a[2]) * self.h[1])

    def mul(self, a, b):
        return (a[0] * b[0] // SC, (a[0] * b[1] + b[0] * a[1]) // SC, (a[0] * b[2] + b[0] * a[2]) // SC,
                up(abs(a[0]) * b[3] + abs(b[0]) * a[3] + (self.lin(a) + a[3]) * (self.lin(b) + b[3])) + self.step)

    def cmul(self, z, w):
        a, b, c, d = self.mul(z[0], w[0]), self.mul(z[1], w[1]), self.mul(z[0], w[1]), self.mul(z[1], w[0])
        return (a[0] - b[0], a[1] - b[1], a[2] - b[2], a[3] + b[3]), (c[0] + d[0], c[1] + d[1], c[2] + d[2], c[3] + d[3])


def aadd(z, w):
    return tuple(tuple(x + y for x, y in zip(a, b)) for a, b in zip(z, w))


def aneg(a):
    return -a[0], -a[1], -a[2], a[3]


def asub(z, w):
    return tuple((a[0] - b[0], a[1] - b[1], a[2] - b[2], a[3] + b[3]) for a, b in zip(z, w))


# ---- complex intervals (reLo, reHi, imLo, imHi) with unit 2^-36
S36 = 1 << 36


def bmul(a, b):
    def m(p, q, r, s):
        x = (p * r, p * s, q * r, q * s)
        return min(x) // S36, (max(x) + S36 - 1) // S36
    rr, ii, ri, ir = m(a[0], a[1], b[0], b[1]), m(a[2], a[3], b[2], b[3]), m(a[0], a[1], b[2], b[3]), m(a[2], a[3], b[0], b[1])
    return rr[0] - ii[1], rr[1] - ii[0], ri[0] + ir[0], ri[1] + ir[1]


def badd(a, b):
    return a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3]


def bsub(a, b):
    return a[0] - b[1], a[1] - b[0], a[2] - b[3], a[3] - b[2]


def bhalf(a):
    return a[0] // 2, (a[1] + 1) // 2, a[2] // 2, (a[3] + 1) // 2


def run(steps, start):
    """a list of steps over boxes with unit 2^-36: + - * and h (half); start = the first entries"""
    v = list(start)
    for op, *a in steps:
        v.append(badd(v[a[0]], v[a[1]]) if op == '+' else bsub(v[a[0]], v[a[1]]) if op == '-' else bmul(v[a[0]], v[a[1]]) if op == '*' else
                 bhalf(v[a[0]]) if op == 'h' else (a[0] * S36, a[0] * S36, a[1] * S36, a[1] * S36))
    return v


def root_up(n):
    if n <= 0:
        return 0
    r = isqrt(n)
    return r if r * r == n else r + 1
