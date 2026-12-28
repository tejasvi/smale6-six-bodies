"""Polynomials of low degree in three variables (r, t, v), packed into one large whole number, with an error bound.

A kit K stands for a degree D, a slot of w bits and the scale 2^64; the coefficient of r^a t^b v^c stands in slot a + w2 b + w3 c.
A series is PM(v, e, bd): the packed number v, an error bound e, and a bound bd for the size of the coefficients.
The operations have the names and the results of the Lean library MixTM5, bit for bit; only those that are needed to read a certificate are here."""
import sys
from collections import namedtuple

sys.set_int_max_str_digits(0)
PL = namedtuple('PL', 'D w w2 w3')
PK = namedtuple('PK', 'L S OL')
PM = namedtuple('PM', 'v e bd')
WEIGHTS = {0: (2, 3), 1: (3, 5), 2: (9, 13), 3: (19, 25), 4: (22, 36), 5: (41, 57), 6: (51, 71), 7: (78, 100),
           8: (92, 118), 9: (114, 162), 10: (166, 196), 11: (221, 255), 12: (221, 261)}
_store = {}


def memo(key, f):
    r = _store.get(key)
    if r is None:
        r = _store[key] = f()
    return r


def nsub(a, b):          # subtraction of natural numbers, cut off at 0
    return a - b if a >= b else 0


def tonat(v):
    return v if v > 0 else 0


def monos(D):            # exponents (a, b, c) up to degree D, in the order of the library
    return memo(('monos', D), lambda: [(d - i, i - j, j) for d in range(D + 1) for i in range(d + 1) for j in range(i + 1)])


def pexp(L, t):
    return t[0] + L.w2 * t[1] + L.w3 * t[2]


def digit1(L):
    return 2 ** L.w - 1


def guard(L, b):
    return b < 2 ** nsub(L.w, 1)


def mk_kit(D, S, W):
    w2, w3 = WEIGHTS[D]
    L = PL(D, W, w2, w3)
    return PK(L, S, tuple(sum(1 << (W * pexp(L, t)) for t in monos(d)) for d in range(D + 1)))


def kits(W):             # the kits of degree 0 to 12 with slots of W bits
    return memo(('kits', W), lambda: [mk_kit(g, 64, W) for g in range(13)])


def nin(K):
    return K.L.D * K.L.w3 + 1


def low1(K, n):
    return memo(('low1', K.L, n), lambda: nsub(2 ** (K.L.w * n), 1) // digit1(K.L))


def oin(K):
    return low1(K, nin(K)) << nsub(K.L.w, 1)


def onesD(K, d):
    i = min(d, K.L.D)
    return K.OL[i] if i < len(K.OL) else 0


def ones(K):
    return onesD(K, K.L.D)


def maskD(K, d):
    return onesD(K, d) * digit1(K.L)


def absdV(K, v):
    z = tonat(v + oin(K)) ^ oin(K)
    sg = (z >> nsub(K.L.w, 1)) & low1(K, nin(K))
    return (z ^ nsub(sg << K.L.w, sg)) + sg


def n1(K, x):            # sum of the absolute values of the coefficients
    return absdV(K, x.v) % digit1(K.L)


def mag1(K, x):
    return n1(K, x) + x.e


def pfail(e):
    return PM(0, e, 0)


pzero = PM(0, 0, 0)
czero = (pzero, pzero)


def pconst(K, v):
    return PM(v, 0, abs(v)) if guard(K.L, abs(v)) else pfail(abs(v))


def plin(K, c, h, i):    # c + h x_i
    if K.L.D == 0:
        return PM(c, abs(h), abs(c)) if guard(K.L, abs(c)) else pfail(abs(c) + abs(h))
    if guard(K.L, abs(c) + abs(h)):
        return PM(c + h * 2 ** (K.L.w * pexp(K.L, ((1, 0, 0), (0, 1, 0), (0, 0, 1))[i])), 0, abs(c) + abs(h))
    return pfail(abs(c) + abs(h))


def padd(K, x, y):
    if guard(K.L, x.bd + y.bd):
        return PM(x.v + y.v, x.e + y.e, x.bd + y.bd)
    return pfail(mag1(K, x) + mag1(K, y))


def psub(K, x, y):
    return padd(K, x, PM(-y.v, y.e, y.bd))


def mkTM(K, v, e):
    return PM(v, e, absdV(K, v) % digit1(K.L))


def caddErr(x, er, ei):
    return PM(x[0].v, x[0].e + er, x[0].bd), PM(x[1].v, x[1].e + ei, x[1].bd)


def psan(K, x):
    W = K.L.w
    u = tonat(x.v + low1(K, nin(K)) * 2 ** nsub(W, 11)) & (ones(K) * nsub(2 ** nsub(W, 10), 1))
    return mkTM(K, u - ones(K) * 2 ** nsub(W, 11), 0)


def rows(Ls, Ld, D):     # where the rows (b, c) of exponents of r stand in two kits, in bytes
    n = Ls.w // 8
    return memo(('rows', Ls, Ld, D), lambda: [(n * (Ls.w2 * b + Ls.w3 * c), n * (Ld.w2 * b + Ld.w3 * c), n * (D - b - c + 1)) for c in range(D + 1) for b in range(D - c + 1)])


def pcast(Ks, Kd, x):    # from one kit to another; what does not fit goes into the error bound
    if Ks.L.w == Kd.L.w and Ks.S == Kd.S and guard(Kd.L, x.bd):
        D = min(Ks.L.D, Kd.L.D)
        z = tonat(x.v + oin(Ks)).to_bytes(Ks.L.w // 8 * (2 * nin(Ks) + 2), 'little')
        acc = bytearray(Kd.L.w // 8 * (nin(Kd) + 1))
        for i, j, k in rows(Ks.L, Kd.L, D):
            acc[j:j + k] = z[i:i + k]
        v = int.from_bytes(acc, 'little') - (onesD(Kd, D) << nsub(Kd.L.w, 1))
        return PM(v, x.e + nsub(n1(Ks, x), (absdV(Ks, x.v) & maskD(Ks, Kd.L.D)) % digit1(Ks.L)), x.bd)
    return pfail(mag1(Ks, x))


def ccast(Ks, Kd, x):
    return pcast(Ks, Kd, x[0]), pcast(Ks, Kd, x[1])


def csan(K, x):
    return psan(K, x[0]), psan(K, x[1])


def digits(K, x):        # the coefficients, by exponent
    n = K.L.w // 8
    z = tonat(x.v + oin(K)).to_bytes(n * (2 * nin(K) + 2), 'little')
    off = 2 ** (K.L.w - 1)
    return {t: int.from_bytes(z[n * p:n * p + n], 'little') - off for t, p in memo(('slots', K.L), lambda: [(t, pexp(K.L, t)) for t in monos(K.L.D)])}


def pack(K, cs, d):      # the packed number of the coefficients cs of all exponents up to degree d
    n = K.L.w // 8
    off = 2 ** (K.L.w - 1)
    z = bytearray(n * (nin(K) + 1))
    for a, t in zip(cs, monos(d)):
        p = n * pexp(K.L, t)
        z[p:p + n] = (a + off).to_bytes(n, 'little')
    return int.from_bytes(z, 'little') - (onesD(K, d) << nsub(K.L.w, 1))
