"""Exact twin of the Lean arithmetic of rectangles SWT1.RK.DefsV2."""
#!/usr/bin/env python3
import sys
import random
import cmath

ONE32 = 1 << 32
ONE = 1 << 40
HUGE = 1 << 128
P48 = 1 << 48


# ---------------- BallV1 / DefsV2 primitives on pairs ----------------
def val(x): return x[0] - x[1]
def rAdd(x, y): return (x[0] + y[0], x[1] + y[1])
def rSub(x, y): return (x[0] + y[1], x[1] + y[0])
def rNeg(x): return (x[1], x[0])
def rAbs(x): return max(x[0] - x[1], 0) + max(x[1] - x[0], 0)
def mulX(x, y): return (x[0] * y[0] + x[1] * y[1], x[0] * y[1] + x[1] * y[0])
def shlR(x, k): return (x[0] << k, x[1] << k)
def shrR(x, k): return (x[0] >> k, x[1] >> k)
def posP(x): return max(x[0] - x[1], 0)
def sqA(x): return rAbs(x) * rAbs(x)
def nmax(a, b): return a + max(b - a, 0)
def nmin(a, b): return a - max(a - b, 0)
def loR(c, h): return (c[0], c[1] + h)
def hiR(c, h): return (c[0] + h, c[1])
ONE32R = (ONE32, 0)
ZERO32R = (0, 0)


def isqIter(fuel, n, g):
    while fuel > 0:
        if g == 0:
            return 0
        nx = (g + n // g) >> 1
        if nx < g:
            g = nx
            fuel -= 1
        else:
            return g
    return g


def isqLo(n, start):
    r = isqIter(64, n, start)
    return r if r * r <= n else 0


def isqHi(n, start):
    r = isqIter(64, n, start)
    if n <= r * r:
        return r
    if n <= (r + 1) * (r + 1):
        return r + 1
    return n + 1


# ---------------- intervals / rectangles ----------------
def ivC(c, h): return (loR(c, h), hiR(c, h))
def ivK(x): return (x, x)
def ivNeg(a): return (rNeg(a[1]), rNeg(a[0]))
def ivAdd(a, b): return (rAdd(a[0], b[0]), rAdd(a[1], b[1]))
def ivSub(a, b): return (rSub(a[0], b[1]), rSub(a[1], b[0]))


def iX2(B): return ivC(B[0][0], B[1][0])
def iC1(B): return ivC(B[0][1], B[1][1])
def iU2(B): return ivC(B[0][2], B[1][2])
def iV2(B): return ivC(B[0][3], B[1][3])
def iU3(B): return ivC(B[0][4], B[1][4])
def iV3(B): return ivC(B[0][5], B[1][5])
def iX3(tc, B): return ivAdd(iX2(B), iC1(B)) if tc else iC1(B)
def iX23(tc, B): return ivNeg(iC1(B)) if tc else ivSub(iX2(B), iC1(B))
def iARe(tc, B):
    return ivAdd(ivSub(iU2(B), iU3(B)), iC1(B)) if tc else ivAdd(ivSub(ivSub(iU2(B), iU3(B)), iX2(B)), iC1(B))


def rcP2(B): return (ivNeg(iU2(B)), ivSub(ivK(ONE32R), iV2(B)))
def rcQ2(B): return (ivNeg(iU2(B)), ivSub(ivK(rNeg(ONE32R)), iV2(B)))
def rcP3(B): return (ivNeg(iU3(B)), ivSub(ivK(ONE32R), iV3(B)))
def rcQ3(B): return (ivNeg(iU3(B)), ivSub(ivK(rNeg(ONE32R)), iV3(B)))
def rcG(B): return (ivSub(iU2(B), iU3(B)), ivSub(iV2(B), iV3(B)))
def rcD3(B): return (ivSub(iX2(B), iU2(B)), ivNeg(iV2(B)))
def rcD2(tc, B): return (ivSub(iU3(B), iX3(tc, B)), iV3(B))
def rcA(tc, B): return (iARe(tc, B), ivSub(iV2(B), iV3(B)))
def rcXp2(B): return (ivNeg(iX2(B)), ivK(ONE32R))
def rcXq2(B): return (ivNeg(iX2(B)), ivK(rNeg(ONE32R)))
def rcXp3(tc, B): return (ivNeg(iX3(tc, B)), ivK(ONE32R))
def rcXq3(tc, B): return (ivNeg(iX3(tc, B)), ivK(rNeg(ONE32R)))
def rcX23(tc, B): return (iX23(tc, B), ivK(ZERO32R))


def ivMax(a): return nmax(rAbs(a[0]), rAbs(a[1]))
def ivDist(a): return posP(a[0]) + max(a[1][1] - a[1][0], 0)
def rcH(r): return ivMax(r[0]) ** 2 + ivMax(r[1]) ** 2
def rcL(r): return ivDist(r[0]) ** 2 + ivDist(r[1]) ** 2
def rcHi(r): return isqHi(rcH(r) << 16, ((ivMax(r[0]) + ivMax(r[1])) << 8) + 1)
def rcLo(r): return isqLo(rcL(r) << 16, ((ivDist(r[0]) + ivDist(r[1])) << 8) + 1)
def prHi(r1, r2): return isqHi((rcH(r1) * rcH(r2) + P48 - 1) >> 48, ((rcHi(r1) * rcHi(r2)) >> 40) + 2)
def prLo(r1, r2): return isqLo((rcL(r1) * rcL(r2)) >> 48, ((rcHi(r1) * rcHi(r2)) >> 40) + 2)


# ---------------- cones ----------------
def zRe(qr, qi, u): return rAdd(mulX(qr, u[0]), mulX(qi, u[1]))
def zIm(qr, qi, u): return rSub(mulX(qi, u[0]), mulX(qr, u[1]))


def slopeAt(zr, zi):
    pz = posP(zr)
    a = (rAbs(zi) << 40) + max(pz - 1, 0)
    d = a // pz if pz > 0 else 0
    return d + HUGE * max(1 - pz, 0)


def slopeQ(qr, qi, u): return slopeAt(zRe(qr, qi, u), zIm(qr, qi, u))
def rcU(r): return (shlR(rAdd(r[0][0], r[0][1]), 7), shlR(rAdd(r[1][0], r[1][1]), 7))


def rcT(r, u):
    return nmax(nmax(slopeQ(r[0][0], r[1][0], u), slopeQ(r[0][0], r[1][1], u)),
                nmax(slopeQ(r[0][1], r[1][0], u), slopeQ(r[0][1], r[1][1], u)))


def rcCone(r):
    u = rcU(r)
    t = rcT(r, u)
    return (u, t, t < HUGE)


# ---------------- bilinear ----------------
def x3c(tc, a0, a1): return rAdd(a0, a1) if tc else a1
def d0Pr(x2, x3, u2, v2): return rAdd(shlR(rAdd(rSub(x3, x2), u2), 32), mulX(x3, v2))
def d0Pi(x2, x3, u2, v2): return rSub(shlR(v2, 32), mulX(x3, u2))
def d0Qr(x2, u3, v3): return rAdd(shlR(u3, 32), mulX(x2, v3))
def d0Qi(x2, u3, v3): return rSub(shlR(v3, 32), mulX(x2, u3))
def d1Pr(x2, x3, u2, v2): return rSub(shlR(rAdd(rSub(x3, x2), u2), 32), mulX(x3, v2))
def d1Pi(x2, x3, u2, v2): return rAdd(shlR(v2, 32), mulX(x3, u2))
def d1Qr(x2, u3, v3): return rSub(shlR(u3, 32), mulX(x2, v3))
def d1Qi(x2, u3, v3): return rAdd(shlR(v3, 32), mulX(x2, u3))
def bPr(x2, x3, u2, v2): return mulX(x3, u2)
def bPi(x2, x3, u2, v2): return mulX(x3, v2)
def bQr(x2, u3, v3): return mulX(x2, u3)
def bQi(x2, u3, v3): return mulX(x2, v3)


KD0 = (d0Pr, d0Pi, d0Qr, d0Qi)
KD1 = (d1Pr, d1Pi, d1Qr, d1Qi)
KB = (bPr, bPi, bQr, bQi)


def vRe(K, tc, a): return rSub(K[0](a[0], x3c(tc, a[0], a[1]), a[2], a[3]), K[2](a[0], a[4], a[5]))
def vIm(K, tc, a): return rSub(K[1](a[0], x3c(tc, a[0], a[1]), a[2], a[3]), K[3](a[0], a[4], a[5]))


def zrV(K, tc, u, a):
    x3 = x3c(tc, a[0], a[1])
    return rSub(zRe(K[0](a[0], x3, a[2], a[3]), K[1](a[0], x3, a[2], a[3]), u),
                zRe(K[2](a[0], a[4], a[5]), K[3](a[0], a[4], a[5]), u))


def ziV(K, tc, u, a):
    x3 = x3c(tc, a[0], a[1])
    return rSub(zIm(K[0](a[0], x3, a[2], a[3]), K[1](a[0], x3, a[2], a[3]), u),
                zIm(K[2](a[0], a[4], a[5]), K[3](a[0], a[4], a[5]), u))


def corners(B):
    c, h = B
    for bits in range(64):
        yield tuple(hiR(c[k], h[k]) if (bits >> k) & 1 else loR(c[k], h[k]) for k in range(6))


def bilH(K, tc, B): return max(sqA(vRe(K, tc, a)) + sqA(vIm(K, tc, a)) for a in corners(B))
def bilU(K, tc, B):
    c = tuple(B[0])
    return (shrR(vRe(K, tc, c), 24), shrR(vIm(K, tc, c), 24))
def bilT(K, tc, B, u): return max(slopeAt(zrV(K, tc, u, a), ziV(K, tc, u, a)) for a in corners(B))
def bilM(K, tc, B, u): return min(posP(zrV(K, tc, u, a)) for a in corners(B))


def bilCone(K, tc, B):
    u = bilU(K, tc, B)
    t = bilT(K, tc, B, u)
    return (u, t, t < HUGE)


def stAM(n):
    return min((n >> 32) + (1 << 32) + 1, (n >> 48) + P48 + 1, (n >> 64) + (1 << 64) + 1)


def ceilShr(n, k): return (n + (1 << k) - 1) >> k
def bilHi(K, tc, B, k):
    n = ceilShr(bilH(K, tc, B), k)
    return isqHi(n, stAM(n))
def uHi(u): return isqHi(sqA(u[0]) + sqA(u[1]), rAbs(u[0]) + rAbs(u[1]) + 1)
def bilLo(K, tc, B, k):
    u = bilU(K, tc, B)
    d = uHi(u) << k
    return bilM(K, tc, B, u) // d if d > 0 else 0


def tlC(tc, B):
    c, h = B
    x = loR(c[1], h[1]) if tc else rSub(loR(c[1], h[1]), hiR(c[0], h[0]))
    return posP(x) << 8


def x2hC(B):
    c, h = B
    return posP(hiR(c[0], h[0])) << 8


FIELDS = ['p2h', 'p2l', 'q2h', 'q2l', 'p3h', 'p3l', 'q3h', 'q3l', 'gh', 'gl', 'd3h', 'd3l', 'd2h', 'd2l', 'Ah', 'Al',
          'xp2h', 'xp2l', 'xq2h', 'xq2l', 'xp3h', 'xp3l', 'xq3h', 'xq3l', 'x23h', 'x23l',
          'L02h', 'L02l', 'L12h', 'L12l', 'L03h', 'L03l', 'L13h', 'L13l', 'L23h', 'L23l',
          'd0h', 'd0l', 'd1h', 'd1l', 'Bh', 'Bl', 'tl', 'x2h']
CONES = ['cp2', 'cq2', 'cp3', 'cq3', 'cg', 'cd3', 'cd2', 'cxp2', 'cxq2', 'cxp3', 'cxq3', 'cx23', 'cdA', 'cdB', 'cB']


def rect_all(tc, B):
    r = {}
    rects = {'p2': rcP2(B), 'q2': rcQ2(B), 'p3': rcP3(B), 'q3': rcQ3(B), 'g': rcG(B), 'd3': rcD3(B), 'd2': rcD2(tc, B),
             'A': rcA(tc, B), 'xp2': rcXp2(B), 'xq2': rcXq2(B), 'xp3': rcXp3(tc, B), 'xq3': rcXq3(tc, B), 'x23': rcX23(tc, B)}
    for nm, rc in rects.items():
        r[nm + 'h'] = rcHi(rc)
        r[nm + 'l'] = rcLo(rc)
    for L, (f1, f2) in {'L02': ('xp2', 'p2'), 'L12': ('xq2', 'q2'), 'L03': ('xp3', 'p3'), 'L13': ('xq3', 'q3'),
                        'L23': ('x23', 'g')}.items():
        r[L + 'h'] = prHi(rects[f1], rects[f2])
        r[L + 'l'] = prLo(rects[f1], rects[f2])
    r['d0h'] = bilHi(KD0, tc, B, 50)
    r['d0l'] = bilLo(KD0, tc, B, 25)
    r['d1h'] = bilHi(KD1, tc, B, 50)
    r['d1l'] = bilLo(KD1, tc, B, 25)
    r['Bh'] = bilHi(KB, tc, B, 48)
    r['Bl'] = bilLo(KB, tc, B, 24)
    r['tl'] = tlC(tc, B)
    r['x2h'] = x2hC(B)
    for nm in ['p2', 'q2', 'p3', 'q3', 'g', 'd3', 'd2', 'xp2', 'xq2', 'xp3', 'xq3', 'x23']:
        r['c' + nm] = rcCone(rects[nm])
    r['cdA'] = bilCone(KD0, tc, B)
    r['cdB'] = bilCone(KD1, tc, B)
    r['cB'] = bilCone(KB, tc, B)
    return r


# ---------------- self test (floats) ----------------
def model(x2, x3, w2, w3):
    A = w2 - w3 - x2 + x3
    Bq = x3 * w2 - x2 * w3
    return {'p2': 1j - w2, 'q2': -1j - w2, 'p3': 1j - w3, 'q3': -1j - w3, 'g': w2 - w3, 'd3': x2 - w2, 'd2': w3 - x3,
            'A': A, 'xp2': 1j - x2, 'xq2': -1j - x2, 'xp3': 1j - x3, 'xq3': -1j - x3, 'x23': complex(x2 - x3),
            'L02': (1j - x2) * (1j - w2), 'L12': (-1j - x2) * (-1j - w2), 'L03': (1j - x3) * (1j - w3),
            'L13': (-1j - x3) * (-1j - w3), 'L23': (x2 - x3) * (w2 - w3),
            'd0': (A - 1j * Bq) / 2, 'd1': (A + 1j * Bq) / 2, 'B': Bq}


def pr(v):
    return (v, 0) if v >= 0 else (0, -v)


def selftest(n=150, seed=7):
    rnd = random.Random(seed)
    bad = 0
    okc = 0
    for it in range(n):
        tc = (it % 2 == 1)
        cv = [rnd.uniform(0.05, 0.9), rnd.uniform(0.05, 3.0), rnd.uniform(-3, 3), rnd.uniform(-3, 3),
              rnd.uniform(-3, 3), rnd.uniform(-3, 3)]
        if not tc:
            cv[1] = cv[0] + cv[1]
        c = [pr(int(round(v * ONE32))) for v in cv]
        h = [rnd.randint(1, ONE32 >> rnd.randint(4, 12)) for _ in range(6)]
        B = (c, h)
        r = rect_all(tc, B)
        for _k in range(30):
            t = [(val(c[k]) + rnd.uniform(-1, 1) * h[k]) / ONE32 for k in range(6)]
            x2 = t[0]
            x3 = t[0] + t[1] if tc else t[1]
            w2 = complex(t[2], t[3])
            w3 = complex(t[4], t[5])
            m = model(x2, x3, w2, w3)
            tol = 1e-9
            for nm in ['p2', 'q2', 'p3', 'q3', 'g', 'd3', 'd2', 'A', 'xp2', 'xq2', 'xp3', 'xq3', 'x23',
                       'L02', 'L12', 'L03', 'L13', 'L23', 'd0', 'd1', 'B']:
                a = abs(m[nm])
                if not (r[nm + 'l'] / ONE <= a * (1 + tol) + tol and a <= r[nm + 'h'] / ONE * (1 + tol) + tol):
                    bad += 1
                    print('MOD', nm, tc, r[nm + 'l'] / ONE, a, r[nm + 'h'] / ONE)
            if not (r['tl'] / ONE <= x3 - x2 + 1e-9 and x2 <= r['x2h'] / ONE + 1e-9):
                bad += 1
                print('TL/X2H')
            for nm in ['p2', 'q2', 'p3', 'q3', 'g', 'd3', 'd2', 'xp2', 'xq2', 'xp3', 'xq3', 'x23', 'd0', 'd1', 'B']:
                u, tt, ok = r['c' + nm]
                if not ok:
                    continue
                okc += 1
                uu = complex(val(u[0]), val(u[1])) / ONE
                z = m[nm] * uu.conjugate()
                if not (z.real >= -1e-9 * abs(z) and abs(z.imag) <= tt / ONE * z.real + 1e-9 * abs(z)):
                    bad += 1
                    print('CONE', nm, tc, z, tt / ONE)
    print('selftest boxes', n, 'violations', bad, 'ok cones checked', okc)
    return bad


if __name__ == '__main__':
    if len(sys.argv) > 1 and sys.argv[1] == 'selftest':
        sys.exit(1 if selftest() else 0)
    print(__doc__)
