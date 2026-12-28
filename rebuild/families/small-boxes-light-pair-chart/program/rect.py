"""rect.py: the exact tests on rectangles (three terms with their hints) and the test that a cube lies outside of the region, in exact fractions.  Taken over as they ran."""
from fractions import Fraction as FR
from math import isqrt, sqrt
T64 = 2 ** 64
SL = 2 ** 34
SC = 2 ** 40
def sqrt_lo(x):
    return FR(isqrt(x.numerator * SC * SC // x.denominator), SC)
def sqrt_hi(x):
    return FR(isqrt(-(-x.numerator * SC * SC // x.denominator)) + 1, SC)
def dn(x):
    return FR(x.numerator * SC // x.denominator, SC)
def up(x):
    return FR(-(-x.numerator * SC // x.denominator), SC)
class Rec:

    def __init__(s, t):
        s.a, s.b, s.rr, s.ri = (FR(v, T64) for v in t)
        s.l2 = max(FR(0), abs(s.a) - s.rr) ** 2 + max(FR(0), abs(s.b) - s.ri) ** 2
        s.u2 = (abs(s.a) + s.rr) ** 2 + (abs(s.b) + s.ri) ** 2

    def lo(s, m):
        return 0 <= m and m ** 2 <= s.l2

    def up(s, m):
        return 0 <= m and s.u2 <= m ** 2

    def loh(s):
        return sqrt_lo(s.l2)

    def uph(s):
        return sqrt_hi(s.u2)
def rOKl(s, m, d0, d1, d2, k):
    L, B, H, r, W, e = k
    return d0.lo(L) and d1.up(B) and d2.up(H) and (0 <= r) and (0 <= e) and (0 <= W) and (B * r + m * H * r ** 2 < s * L) and (W ** 2 <= e ** 2 * r)
def hint(s, m, d0, d1, d2, W):
    L = d0.loh()
    if L <= 0 or s <= 0:
        return None
    B, H, W = (d1.uph(), d2.uph(), up(W))
    Lq, Hq = (s * L, m * H)
    rf = 2 * float(Lq) / (float(B) + sqrt(float(B) * float(B) + 4 * float(Hq) * float(Lq)))
    r = dn(FR(rf) * FR(999999, 1000000))
    while r > 0 and (not B * r + Hq * r ** 2 < Lq):
        r = dn(r * FR(9999, 10000))
    if r <= 0:
        return None
    k = (L, B, H, r, W, up(sqrt_hi(W ** 2 / r)))
    assert rOKl(s, m, d0, d1, d2, k)
    return k
def quad(d, A0, A1, B0, B1, t0, t1):
    best = None
    if A0 >= 0 and B0 >= 0 and (t0 > 0):
        ks = [hint(FR(1), t1 ** 2, d[0], d[4], d[2], A1 ** 2 / t0), hint(FR(1), t1 ** 2, d[1], d[5], d[2], B1 ** 2 / t0), hint(FR(1), FR(1), d[3], d[6], d[2], max(FR(0), 1 - (t0 ** 3 + (t0 ** 2 * A0 ** 2 + t0 ** 2 * B0 ** 2))) / t0 ** 3)]
        if all(ks):
            best = ('Q2', ks, sum((k[5] for k in ks)))
    mh = 1 - (t1 ** 3 + (t1 ** 2 * A1 ** 2 + t1 ** 2 * B1 ** 2))
    if A0 >= 0 and B0 >= 0 and (mh > 0):
        ks = [hint(A0 ** 2, t1 ** 2 * A1 ** 2, d[0], d[7], d[3], t1 ** 2 * A1 ** 2 / mh), hint(B0 ** 2, t1 ** 2 * B1 ** 2, d[1], d[8], d[3], t1 ** 2 * B1 ** 2 / mh), hint(FR(1), FR(1), d[2], d[6], d[3], t1 ** 3 / mh)]
        if all(ks):
            s = sum((k[5] for k in ks))
            if best is None or s < best[2]:
                best = ('Q3', ks, s)
    return best
def pr(a0, a1, E1, l, h):
    return ((FR(a0) + FR(a1) * FR(l + h, 2 ** (E1 + 1))) / 2 ** 64, FR(a1) * FR(h - l, 2 ** (E1 + 1)) / 2 ** 64)
def mhL(A, B, t):
    return 1 - (t ** 3 + (t ** 2 * A ** 2 + t ** 2 * B ** 2))
def zU(x0, x1, n):
    return x1 ** n if n >= 0 else x0 ** n
def zOK(x0, n):
    return n >= 0 or x0 > 0
def outR(Hs, A0, A1, B0, B1, t0, t1):
    if B1 < A0:
        return 0
    if B0 >= 0 and t1 < B0 ** 2:
        return 1
    if A0 >= 0 and B0 >= 0 and (t0 >= 0) and (mhL(A0, B0, t0) < t0 ** 3):
        return 2
    if A0 >= 0 and B0 >= 0 and (t0 >= 0):
        m0, m1 = (mhL(A1, B1, t1), mhL(A0, B0, t0))
        for i, (p, q, a, b, c) in enumerate(Hs):
            if zOK(B0, 2 * a) and zOK(A0, -2 * (a + b + c)) and zOK(t0, b - 2 * c) and zOK(m0, c) and (q * (zU(B0, B1, 2 * a) * zU(A0, A1, -2 * (a + b + c)) * zU(t0, t1, b - 2 * c) * zU(m0, m1, c)) < p):
                return 3 + i
    return None
def q_(x):
    return '%d' % x.numerator if x.denominator == 1 else '%d / %d' % (x.numerator, x.denominator)
