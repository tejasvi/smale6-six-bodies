#!/usr/bin/env python3
"""m9mixr_twin_v1.py:
reciprocal `crecip` / `recipOK` and principal square root `csqrt` / `sqrtOK` on MixTM5 TMs, over lean6eng8a's ops twin
Lean Nat semantics: truncating subtraction (nsub), Nat.div by 0 = 0, Int.toNat of a negative = 0."""
import sys

import mixtm4_twin_v1 as T  # noqa: E402

PM = T.PM


# ---- MixTMKillOpsV1 pieces used here (c0, posT, pcstD, ccstD)
def c0(K, x):
    return (T.tonat(x.v + T.oin(K)) % (2 ** K.L.w)) - 2 ** T.nsub(K.L.w, 1)


def posT(K, x):
    return T.n1(K, x) + x.e < 2 * c0(K, x)


def pcstD(K, k, e):
    if e <= K.S:
        return T.pconst(K, k * 2 ** (K.S - e))
    raise ValueError('pcstD with e > S is not mirrored here')


def ccstD(K, kr, ki, e):
    return (pcstD(K, kr, e), pcstD(K, ki, e))


czero = (T.pzero, T.pzero)


# ---- integer helpers
def isNeg(a):
    return a < 0


def sgnApply(neg, m):
    return -m if neg else m


def nbits(n):
    return n.bit_length()


def isqrt(n):
    if n == 0:
        return 0
    x = 1 << ((nbits(n) + 1) >> 1)
    for _ in range(128):
        y = (x + n // x) >> 1
        if x <= y:
            return x
        x = y
    return x


def ndiv(n, d):
    return n // d if d > 0 else 0


def ceilDiv(n, d):
    return ndiv(n + T.nsub(d, 1), d)


def magC(K, x):
    return T.mag1(K, x[0]) + T.mag1(K, x[1])


def nSteps(K):
    D = K.L.D
    return 2 if D <= 1 else 3 if D <= 3 else 4 if D <= 7 else 5 if D <= 15 else 6


def twoS(K):
    return 2 ** K.S


# ---- reciprocal
def recipSeed(K, z):
    a, b = c0(K, z[0]), c0(K, z[1])
    den = abs(a) * abs(a) + abs(b) * abs(b)
    if den == 0:
        return czero
    return (T.pconst(K, sgnApply(isNeg(a), ndiv(abs(a) << (2 * K.S), den))),
            T.pconst(K, sgnApply(not isNeg(b), ndiv(abs(b) << (2 * K.S), den))))


def recipIter(K, z, n, y):
    for _ in range(n):
        y = T.cmulS(K, y, T.csub(K, T.ccst(K, 2, 0), T.cmulS(K, z, y)))
    return y


def pow2I(k):
    return 2 ** k


def cbits(K, z):
    a, b = abs(c0(K, z[0])), abs(c0(K, z[1]))
    return nbits(b if a <= b else a)


def recipShift(K, z):
    return T.nsub(T.nsub(K.S, 1), cbits(K, z))


def sqrtShift(K, z):
    return T.nsub(T.nsub(K.S, 2), cbits(K, z)) >> 1


def recipY(K, z):
    k = recipShift(K, z)
    if k == 0:
        return recipIter(K, z, nSteps(K), recipSeed(K, z))
    zp = T.ckmul(K, z, pow2I(k), 0)
    return T.ckmul(K, recipIter(K, zp, nSteps(K), recipSeed(K, zp)), pow2I(k), 0)


def recipD(K, z, y):
    return T.csub(K, T.ccst(K, 1, 0), T.cmulC(K, z, y))


def recipOKOf(K, z, y):
    return magC(K, recipD(K, z, y)) < twoS(K)


def recipEOf(K, z, y):
    dl = magC(K, recipD(K, z, y))
    return ceilDiv(magC(K, y) * dl, T.nsub(twoS(K), dl))


def crecipOf(K, z, y):
    E = recipEOf(K, z, y)
    return T.caddErr(y, E, E)


def recipOK(K, z):
    return recipOKOf(K, z, recipY(K, z))


def crecip(K, z):
    return crecipOf(K, z, recipY(K, z))


# ---- principal square root
def sqrtSeed(K, z):
    a, b = c0(K, z[0]), c0(K, z[1])
    A = abs(a) << K.S
    B = abs(b) << K.S
    N = isqrt(A * A + B * B)
    re_arg = T.nsub(N, A) if isNeg(a) else N + A
    im_arg = N + A if isNeg(a) else T.nsub(N, A)
    return (T.pconst(K, isqrt(re_arg >> 1)), T.pconst(K, sgnApply(isNeg(b), isqrt(im_arg >> 1))))


def rsqrtIter(K, zh, n, r):
    for _ in range(n):
        r = T.cmulS(K, r, T.csub(K, ccstD(K, 3, 0, 1), T.cmulS(K, zh, T.cmulS(K, r, r))))
    return r


def sqrtY0(K, z):
    return T.cmulS(K, z, rsqrtIter(K, T.cmulS(K, z, ccstD(K, 1, 0, 1)), nSteps(K), recipSeed(K, sqrtSeed(K, z))))


def sqrtY(K, z):
    k = sqrtShift(K, z)
    if k == 0:
        return sqrtY0(K, z)
    return T.cmulS(K, sqrtY0(K, T.ckmul(K, z, pow2I(2 * k), 0)), ccstD(K, 1, 0, k))


def sqrtD(K, z, y):
    return T.csub(K, z, T.cmulC(K, y, y))


def sqrtM(K, y):
    return 2 * c0(K, y[0]) - (T.n1(K, y[0]) + y[0].e)


def sqrtOKOf(K, y):
    return posT(K, y[0])


def sqrtEOf(K, z, y):
    return ceilDiv(magC(K, sqrtD(K, z, y)) << K.S, T.tonat(sqrtM(K, y)))


def csqrtOf(K, z, y):
    E = sqrtEOf(K, z, y)
    return T.caddErr(y, E, E)


def sqrtOK(K, z):
    return sqrtOKOf(K, sqrtY(K, z))


def csqrt(K, z):
    return csqrtOf(K, z, sqrtY(K, z))
