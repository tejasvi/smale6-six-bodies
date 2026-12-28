""
from fractions import Fraction as F
import sys


def iadd(a, b):
    return (a[0] + b[0], a[1] + b[1])


def izmul(k, a):
    k = F(k)
    return (k * a[0], k * a[1]) if k >= 0 else (k * a[1], k * a[0])


def imul(a, b):
    p = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(min(p[0], p[1]), min(p[2], p[3])), max(max(p[0], p[1]), max(p[2], p[3])))


def iexcl(a):
    return (0 < a[0]) or (a[1] < 0)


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
    return (ch // 2 ** n) % 2 == 1


def kapI(sr, sl, sh):
    sl, sh = F(sl), F(sh)
    return (sl ** 3, sh ** 3) if 0 <= sr else (-(sh ** 3), -(sl ** 3))


def co1(sb, e, sc, e3):
    return (1, 1, sb, e * sb, sc, e3 * sc, 0, 0)


def co2(sb, e, sc, e3):
    return (1 - sc, 1 - e3 * sc, sb - sc, e * sb - e3 * sc, 0, 0, sc, e3 * sc)


def co3(sb, e, sc, e3):
    return (1 - sb, 1 - e * sb, 0, 0, sc - sb, e3 * sc - e * sb, sb, e * sb)


def lawExcl(rX, rY, rU, sl, sh, ch):
    sb, e, sr, sc, e3 = (sgnB(bitN(ch, n)) for n in range(5))
    K = kapI(sr, sl, sh)
    return (formExcl(co1(sb, e, sc, e3), rX, rY, rU, K) or formExcl(co2(sb, e, sc, e3), rX, rY, rU, K)
            or formExcl(co3(sb, e, sc, e3), rX, rY, rU, K))


def lawLbl(rX, rY, rU, sl, sh):
    return [ch for ch in range(32) if not lawExcl(rX, rY, rU, sl, sh, ch)]


def lowMask(L):
    return [r for r in range(8) if any(ch % 8 == r for ch in L)]


def classMask(L, n):
    return [c for c in range(n) if any(ch % 8 == c % 8 for ch in L)]


def uOf(rX, rY):
    return (1 + rX[0] + rY[0], 1 + rX[1] + rY[1], rX[2] + rY[2], rX[3] + rY[3])


def gq(t):
    return t / (1 + t ** 2)


def uMix1(sl, sh):
    sl, sh = F(sl), F(sh)
    t1 = max(sl, F(0)) ** 3
    t2 = sh ** 3
    ghi = gq(t2) if t2 <= 1 else (gq(t1) if 1 <= t1 else F(1, 2))
    glo = min(gq(t1), gq(t2))
    return (2 * t1 ** 2 / (1 + t1 ** 2), 2 * t2 ** 2 / (1 + t2 ** 2), -2 * ghi, -2 * glo)


def rect_around(z, r):
    """rectangle of half-width r (Fraction) around a complex float z (rounded to 2^-40)"""
    q = lambda x: F(round(x * 2 ** 40), 2 ** 40)
    return (q(z.real) - r, q(z.real) + r, q(z.imag) - r, q(z.imag) + r)


def _selftest(n=200, seed=1):
    import random, cmath
    random.seed(seed)
    bad = 0
    stats = {}
    for _ in range(n):
        s = random.uniform(0.05, 1.6)
        k0 = 1j * s ** 3
        X = complex(random.uniform(-3, 3), random.uniform(-3, 3))
        Y = -(1 + k0) / (1 - k0) - X          # census relation (true choice 18)
        for w in (F(1, 10 ** 3), F(1, 10 ** 5), F(1, 10 ** 8)):
            rX, rY = rect_around(X, w), rect_around(Y, w)
            ws = F(1, 10 ** 6) if w < F(1, 10 ** 4) else w
            sq = F(round(s * 2 ** 40), 2 ** 40)
            sl, sh = sq - ws, sq + ws
            rU = uMix1(sl, sh)
            L = lawLbl(rX, rY, rU, sl, sh)
            if 18 not in L:
                bad += 1
            stats.setdefault(w, []).append(len(L))
    for w, v in stats.items():
        print('half-width %s: choices left min %d median %d max %d' % (w, min(v), sorted(v)[len(v) // 2], max(v)))
    print('true choice missing (must be 0):', bad)
    return bad == 0


if __name__ == '__main__':
    ok = _selftest()
    sys.exit(0 if ok else 1)
