"""Balls with whole numbers at scale 2^80."""
import models as G
SC = G.SC
fl, ce = (G.fl, G.ce)


def norm1(c):
    return abs(c[0]) + abs(c[1])


class Ball:
    __slots__ = ('c', 'r')

    def __init__(self, c, r):
        self.c = c
        self.r = r


def b_add(x, y):
    return Ball((x.c[0] + y.c[0], x.c[1] + y.c[1]), x.r + y.r)


def b_scaleInt(k, x):
    return Ball((k * x.c[0], k * x.c[1]), abs(k) * x.r)


def b_mul(x, y):
    re = fl(x.c[0] * y.c[0] - x.c[1] * y.c[1], SC)
    im = fl(x.c[0] * y.c[1] + x.c[1] * y.c[0], SC)
    err = norm1(x.c) * y.r + norm1(y.c) * x.r + x.r * y.r
    return Ball((re, im), ce(err, SC) + 2)


def b_invOpt(b):
    m = max(abs(b.c[0]), abs(b.c[1]))
    n2 = b.c[0] * b.c[0] + b.c[1] * b.c[1]
    if not (0 <= b.r and b.r < m and (0 < n2)):
        return None
    lb = m - b.r
    q = (fl(b.c[0] * SC * SC, n2), fl(-b.c[1] * SC * SC, n2))
    rad = ce(b.r * SC * SC, lb * m) + 2
    return Ball(q, rad)


def q4ball(p):
    return Ball(p.c[0], p.rad1() + p.rad2() + p.e)
