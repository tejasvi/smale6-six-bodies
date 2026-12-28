"""The reciprocal of a complex Taylor model: a start value at the centre, Newton steps y (2 - z y) on the series, and the error of 1 - z y at the end."""
import taylor as T


def c0(K, x):
    return T.tonat(x.v + T.oin(K)) % 2 ** K.L.w - 2 ** T.nsub(K.L.w, 1)

czero = (T.pzero, T.pzero)


def isNeg(a):
    return a < 0


def sgnApply(neg, m):
    return -m if neg else m


def nbits(n):
    return n.bit_length()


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


def recipSeed(K, z):
    a, b = (c0(K, z[0]), c0(K, z[1]))
    den = abs(a) * abs(a) + abs(b) * abs(b)
    if den == 0:
        return czero
    return (T.pconst(K, sgnApply(isNeg(a), ndiv(abs(a) << 2 * K.S, den))), T.pconst(K, sgnApply(not isNeg(b), ndiv(abs(b) << 2 * K.S, den))))


def recipIter(K, z, n, y):
    for _ in range(n):
        y = T.cmulS(K, y, T.csub(K, T.ccst(K, 2, 0), T.cmulS(K, z, y)))
    return y


def pow2I(k):
    return 2 ** k


def cbits(K, z):
    a, b = (abs(c0(K, z[0])), abs(c0(K, z[1])))
    return nbits(b if a <= b else a)


def recipShift(K, z):
    return T.nsub(T.nsub(K.S, 1), cbits(K, z))


def recipY(K, z):
    k = recipShift(K, z)
    if k == 0:
        return recipIter(K, z, nSteps(K), recipSeed(K, z))
    zp = T.ckmul(K, z, pow2I(k), 0)
    return T.ckmul(K, recipIter(K, zp, nSteps(K), recipSeed(K, zp)), pow2I(k), 0)


def recipD(K, z, y):
    return T.csub(K, T.ccst(K, 1, 0), T.cmulC(K, z, y))


def recip(K, z):
    """-> (is the error of 1 - z y below 1 ?, the reciprocal)"""
    y = recipY(K, z)
    dl = magC(K, recipD(K, z, y))
    E = ceilDiv(magC(K, y) * dl, T.nsub(twoS(K), dl))
    return dl < twoS(K), T.caddErr(y, E, E)

