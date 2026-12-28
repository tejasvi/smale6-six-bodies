"""Exact arithmetic with rectangles (re_low, re_high, im_low, im_high) in rational numbers, and the numbers of the six limit positions
("labels" 0 to 5) of two nearby bodies seen from the third: Y, C, omega and r z for the shape number r in [r0, r1].
lawLbl: which of the 32 combinations of signs are possible for given rectangles of three numbers and s in [sl, sh]."""
import math

import numpy as np

from rationals import Fr

F = Fr

q0 = Fr(8660254037, 10 ** 10)
q1 = Fr(8660254038, 10 ** 10)


def dy(x, n=14, up=False):
    if x == 0:
        return Fr(0)
    m, e = math.frexp(abs(x))
    s = m * 2 ** n
    k = (math.ceil if up == (x > 0) else math.floor)(s)
    r = Fr(int(k) << e - n) if e >= n else Fr(int(k), 1 << n - e)
    return r if x > 0 else -r


def iv(a, b, c, d):
    """[a, b] times [c, d]: the smallest and the largest of the four products of the ends; the signs say which ones"""
    u, v = c.numerator >= 0, d.numerator >= 0
    if a.numerator >= 0: return (a * c if u else b * c, b * d if v else a * d)
    if b.numerator <= 0: return (a * d if v else b * d, b * c if u else a * c)
    if u: return (a * d, b * d)
    if not v: return (b * c, a * c)
    return (min(a * d, b * c), max(a * c, b * d))


def mulB(a, b):
    p, q, s, t = (iv(a[0], a[1], b[0], b[1]), iv(a[2], a[3], b[2], b[3]), iv(a[0], a[1], b[2], b[3]), iv(a[2], a[3], b[0], b[1]))
    return (p[0] - q[1], p[1] - q[0], s[0] + t[0], s[1] + t[1])


def subB(a, b):
    return (a[0] - b[1], a[1] - b[0], a[2] - b[3], a[3] - b[2])


def reB(l, h):
    return (l, h, Fr(0), Fr(0))


def negB(a):
    return (-a[1], -a[0], -a[3], -a[2])


def cjB(a):
    return (a[0], a[1], -a[3], -a[2])


def rootsT(r0, r1):
    f0, f1 = (float(r0), float(r1))
    T = {}
    T['yl'] = dy((1 + f0) ** 3 / f1 ** 1.5 * (1 - 1e-07), 24)
    T['yh'] = dy((1 + f1) ** 3 / f0 ** 1.5 * (1 + 1e-07), 24, True)
    g1, g0 = (1 / f0 + 0.5 - f0 / 2, 1 / f1 + 0.5 - f1 / 2)
    Q = float(q1)
    T['xh'] = dy(math.sqrt((g1 + math.sqrt(g1 * g1 + ((1 + f1) * Q) ** 2)) / 2) * (1 + 1e-07), 24, True)
    T['xl'] = dy(math.sqrt((g0 + math.sqrt(g0 * g0 + ((1 + f0) * float(q0)) ** 2)) / 2) * (1 - 1e-07), 24)
    T['wh'] = dy((1 + f1) * Q / (2 * float(T['xl'])) * (1 + 1e-07), 24, True)
    T['wl'] = dy((1 + f0) * float(q0) / (2 * float(T['xh'])) * (1 - 1e-07), 24)
    return T


def rtOK(T, r0, r1):
    return 0 < r0 <= r1 and T['yl'] >= 0 and (T['yh'] >= 0) and (T['yl'] ** 2 * r1 ** 3 <= (1 + r0) ** 6) and ((1 + r1) ** 6 <= T['yh'] ** 2 * r0 ** 3) and (T['xl'] > 0) and (T['xh'] > 0) and (T['wl'] >= 0) and (T['wh'] >= 0) and (4 * (1 / r0 + Fr(1, 2) - r0 / 2) * T['xh'] ** 2 + ((1 + r1) * q1) ** 2 <= 4 * T['xh'] ** 4) and (4 * T['xl'] ** 4 <= 4 * (1 / r1 + Fr(1, 2) - r1 / 2) * T['xl'] ** 2 + ((1 + r0) * q0) ** 2) and ((1 + r1) * q1 <= 2 * T['xl'] * T['wh']) and (2 * T['xh'] * T['wl'] <= (1 + r0) * q0)


def YOf(T, r0, r1, n):
    g = (1 / r1 + Fr(1, 2) - r1 / 2, 1 / r0 + Fr(1, 2) - r0 / 2, (1 + r0) * q0, (1 + r1) * q1)
    a = (T['xl'], T['xh'], T['wl'], T['wh'])
    b = reB(T['yl'], T['yh']) if n // 2 == 0 else mulB(a, g) if n // 2 == 1 else cjB(mulB(a, g))
    return b if n % 2 == 0 else negB(b)


def COf(r0, r1, n):
    w = mulB(reB(r0 / (1 + r1 ** 3), r1 / (1 + r0 ** 3)), (1 - r1 ** 3 - r1 / 2 + r0 ** 2 / 2, 1 - r0 ** 3 - r0 / 2 + r1 ** 2 / 2, -(q1 * (r1 * (1 + r1))), -(q0 * (r0 * (1 + r0)))))
    return mulB(mulB(reB(r0, r1), reB(1 - r1, 1 - r0)), reB(1 / (1 + r1), 1 / (1 + r0))) if n // 2 == 0 else w if n // 2 == 1 else cjB(w)


def reLo(c, d, R):
    """the smallest value of c x - d y for x + i y in the rectangle R"""
    return (c * R[0] if c.numerator >= 0 else c * R[1]) + (-d * R[2] if d.numerator <= 0 else -d * R[3])

ND = 96
DIR = [(Fr(round(1024 * math.cos(2 * math.pi * k / ND)), 1024), Fr(round(1024 * math.sin(2 * math.pi * k / ND)), 1024)) for k in range(ND)]
DC = np.array([float(c) for c, _ in DIR])
DD = np.array([float(d) for _, d in DIR])


def omB(r0, r1, n):
    w = (1 + r0 ** 2 / 2, 1 + r1 ** 2 / 2, -(q1 * r1 ** 2), -(q0 * r0 ** 2))
    return reB(1 - r1 ** 2, 1 - r0 ** 2) if n // 2 == 0 else w if n // 2 == 1 else cjB(w)


def rzB(r0, r1, n):
    w = (-r1 / 2, -r0 / 2, q0 * r0, q1 * r1)
    return reB(r0, r1) if n // 2 == 0 else w if n // 2 == 1 else cjB(w)


def iadd(a, b):
    return (a[0] + b[0], a[1] + b[1])


def izmul(k, a):
    k = F(k)
    return (k * a[0], k * a[1]) if k >= 0 else (k * a[1], k * a[0])


def imul(a, b):
    p = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(min(p[0], p[1]), min(p[2], p[3])), max(max(p[0], p[1]), max(p[2], p[3])))


def iexcl(a):
    return 0 < a[0] or a[1] < 0


def tRe(a, b, z, K):
    return iadd(izmul(a, (z[0], z[1])), izmul(-b, imul(K, (z[2], z[3]))))


def tIm(a, b, z, K):
    return iadd(izmul(a, (z[2], z[3])), izmul(b, imul(K, (z[0], z[1]))))


def fRe(c, rX, rY, rU, K):
    a0, b0, aX, bX, aY, bY, aU, bU = c
    return iadd((F(a0), F(a0)), iadd(tRe(aX, bX, rX, K), iadd(tRe(aY, bY, rY, K), tRe(aU, bU, rU, K))))


def fIm(c, rX, rY, rU, K):
    a0, b0, aX, bX, aY, bY, aU, bU = c
    return iadd(izmul(b0, K), iadd(tIm(aX, bX, rX, K), iadd(tIm(aY, bY, rY, K), tIm(aU, bU, rU, K))))


def formExcl(c, rX, rY, rU, K):
    return iexcl(fRe(c, rX, rY, rU, K)) or iexcl(fIm(c, rX, rY, rU, K))


def sgnB(b):
    return -1 if b else 1


def bitN(ch, n):
    return ch // 2 ** n % 2 == 1


def kapI(sr, sl, sh):
    sl, sh = (F(sl), F(sh))
    return (sl ** 3, sh ** 3) if 0 <= sr else (-sh ** 3, -sl ** 3)


def co1(sb, e, sc, e3):
    return (1, 1, sb, e * sb, sc, e3 * sc, 0, 0)


def co2(sb, e, sc, e3):
    return (1 - sc, 1 - e3 * sc, sb - sc, e * sb - e3 * sc, 0, 0, sc, e3 * sc)


def co3(sb, e, sc, e3):
    return (1 - sb, 1 - e * sb, 0, 0, sc - sb, e3 * sc - e * sb, sb, e * sb)


def lawExcl(rX, rY, rU, sl, sh, ch):
    sb, e, sr, sc, e3 = (sgnB(bitN(ch, n)) for n in range(5))
    K = kapI(sr, sl, sh)
    return formExcl(co1(sb, e, sc, e3), rX, rY, rU, K) or formExcl(co2(sb, e, sc, e3), rX, rY, rU, K) or formExcl(co3(sb, e, sc, e3), rX, rY, rU, K)


def lawLbl(rX, rY, rU, sl, sh):
    return [ch for ch in range(32) if not lawExcl(rX, rY, rU, sl, sh, ch)]


def gq(t):
    return t / (1 + t ** 2)


def uMix1(sl, sh):
    sl, sh = (F(sl), F(sh))
    t1 = max(sl, F(0)) ** 3
    t2 = sh ** 3
    ghi = gq(t2) if t2 <= 1 else gq(t1) if 1 <= t1 else F(1, 2)
    glo = min(gq(t1), gq(t2))
    return (2 * t1 ** 2 / (1 + t1 ** 2), 2 * t2 ** 2 / (1 + t2 ** 2), -2 * ghi, -2 * glo)


def sqrt_lo(x, bits=30):
    if x <= 0:
        return Fr(0)
    n = math.isqrt(int(x * 4 ** bits))
    d = Fr(n, 2 ** bits)
    while d * d > x:
        d -= Fr(1, 2 ** bits)
    return max(d, Fr(0))


def sqrt_hi(x, bits=30):
    if x <= 0:
        return Fr(0)
    n = math.isqrt(int(x * 4 ** bits)) + 1
    d = Fr(n, 2 ** bits)
    while d - Fr(1, 2 ** bits) >= 0 and (d - Fr(1, 2 ** bits)) ** 2 >= x:
        d -= Fr(1, 2 ** bits)
    return d


def s_ok(b, sl, sh):
    return 0 <= sl and sl * sl + 1 <= b[0] and (b[1] <= sh * sh + 1) and (0 <= sh)


def ryof(rX, sl, sh):
    u = uMix1(sl, sh)
    return (u[0] - 1 - rX[1], u[1] - 1 - rX[0], u[2] - rX[3], u[3] - rX[2])

