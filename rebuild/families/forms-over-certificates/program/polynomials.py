#!/usr/bin/env python3
"""bit-exact Python twin of MixTMOpsV4.lean (namespace MixTM4:
fixed-scale signed-digit packed TMs, offsets, Gauss kept + 4-multiply errors, total ops).  Same names / same Int and Nat operations
(Lean Nat subtraction truncates: nsub; Int.toNat of a negative = 0: tonat)."""
import sys
from collections import namedtuple

getattr(sys, 'set_int_max_str_digits', int)(0)

PL = namedtuple('PL', 'D w w2 w3')
PK = namedtuple('PK', 'L S OL')
PM = namedtuple('PM', 'v e bd')

WEIGHTS = {0: (2, 3), 1: (3, 5), 2: (9, 13), 3: (19, 25), 4: (22, 36), 5: (41, 57), 6: (51, 71), 7: (78, 100),
           8: (92, 118), 9: (114, 162), 10: (166, 196), 11: (221, 255), 12: (221, 261)}


def nsub(a, b):
    return a - b if a >= b else 0


def tonat(v):
    return v if v > 0 else 0


_monos = {}


def monos(D):
    r = _monos.get(D)
    if r is None:
        r = [(d - i, i - j, j) for d in range(D + 1) for i in range(d + 1) for j in range(i + 1)]
        _monos[D] = r
    return r


def nmon(D):
    return (D + 1) * (D + 2) * (D + 3) // 6


def pexp(L, t):
    return t[0] + L.w2 * t[1] + L.w3 * t[2]


def digit1(L):
    return 2 ** L.w - 1


def guard(L, b):
    return b < 2 ** nsub(L.w, 1)


_slots = {}


def slots(L, D, v):
    key = (L, D, v)
    r = _slots.get(key)
    if r is None:
        r = 0
        for t in monos(D):
            r = r + (v << (L.w * pexp(L, t)))
        _slots[key] = r
    return r


def mk_kit(D, S, W=160):
    w2, w3 = WEIGHTS[D]
    L = PL(D, W, w2, w3)
    return PK(L, S, tuple(slots(L, d, 1) for d in range(D + 1)))


def kitOK(K):
    return len(K.OL) == K.L.D + 1 and all(K.OL[d] == slots(K.L, d, 1) for d in range(K.L.D + 1))


_c = {}


def _memo(key, f):
    r = _c.get(key)
    if r is None:
        r = f()
        _c[key] = r
    return r


def nin(K):
    return K.L.D * K.L.w3 + 1


def low1(K, n):
    return _memo(('low1', K.L, n), lambda: nsub(2 ** (K.L.w * n), 1) // digit1(K.L))


def oin(K):
    return low1(K, nin(K)) << nsub(K.L.w, 1)


def oall(K):
    return low1(K, nsub(2 * nin(K), 1)) << nsub(K.L.w, 1)


def onesD(K, d):
    i = min(d, K.L.D)
    return K.OL[i] if i < len(K.OL) else 0


def ones(K):
    return onesD(K, K.L.D)


def maskD(K, d):
    return onesD(K, d) * digit1(K.L)


def tailMask(K, m):
    return nsub(ones(K), 0 if m == 0 else onesD(K, m - 1)) * digit1(K.L)


def degMask(K, d):
    return nsub(onesD(K, d), 0 if d == 0 else onesD(K, d - 1)) * digit1(K.L)


def keepMask(K, sh):
    return ones(K) * nsub(2 ** nsub(K.L.w, sh), 1)


def keepOff(K, sh):
    return ones(K) * 2 ** nsub(nsub(K.L.w, 1), sh)


pzero = PM(0, 0, 0)


def pfail(e):
    return PM(0, e, 0)


def absdV(K, v):
    z = tonat(v + oin(K)) ^ oin(K)
    sg = (z >> nsub(K.L.w, 1)) & low1(K, nin(K))
    return (z ^ nsub(sg << K.L.w, sg)) + sg


def absd(K, x):
    return absdV(K, x.v)


def n1(K, x):
    return absd(K, x) % digit1(K.L)


def nDeg(K, x, d):
    return (absd(K, x) & degMask(K, d)) % digit1(K.L)


def nTail(K, x, m):
    return (absd(K, x) & tailMask(K, m)) % digit1(K.L)


def hiB(K, x, y):
    acc = 0
    for i in range(K.L.D):
        acc = acc + nDeg(K, x, i + 1) * nTail(K, y, nsub(K.L.D, i))
    return acc


def mag1(K, x):
    return n1(K, x) + x.e


def pconst(K, v):
    return PM(v, 0, abs(v)) if guard(K.L, abs(v)) else pfail(abs(v))


def axisT(i):
    return (1, 0, 0) if i == 0 else ((0, 1, 0) if i == 1 else (0, 0, 1))


def plin(K, c, h, i):
    if K.L.D == 0:
        return PM(c, abs(h), abs(c)) if guard(K.L, abs(c)) else pfail(abs(c) + abs(h))
    if guard(K.L, abs(c) + abs(h)):
        return PM(c + h * 2 ** (K.L.w * pexp(K.L, axisT(i))), 0, abs(c) + abs(h))
    return pfail(abs(c) + abs(h))


def padd(K, x, y):
    if guard(K.L, x.bd + y.bd):
        return PM(x.v + y.v, x.e + y.e, x.bd + y.bd)
    return pfail(mag1(K, x) + mag1(K, y))


def pneg(x):
    return PM(-x.v, x.e, x.bd)


def psub(K, x, y):
    return padd(K, x, pneg(y))


def pscale(K, v, x):
    if guard(K.L, x.bd * abs(v)):
        return PM(x.v * v, x.e * abs(v), x.bd * abs(v))
    return pfail(mag1(K, x) * abs(v))


def keep(K, V):
    return ((tonat(V + oall(K)) >> K.S) & keepMask(K, K.S)) - keepOff(K, K.S)


def ceilS(K, z):
    return (z + nsub(2 ** K.S, 1)) >> K.S


def mkTM(K, v, e):
    return PM(v, e, absdV(K, v) % digit1(K.L))


czero = (pzero, pzero)


def cadd(K, x, y):
    return (padd(K, x[0], y[0]), padd(K, x[1], y[1]))


def csub(K, x, y):
    return (psub(K, x[0], y[0]), psub(K, x[1], y[1]))


def cneg(x):
    return (pneg(x[0]), pneg(x[1]))


def cmulC(K, x, y):
    a, b, c, d = x[0], x[1], y[0], y[1]
    if guard(K.L, 2 * ((a.bd + b.bd) * (c.bd + d.bd))):
        k1 = keep(K, c.v * (a.v + b.v))
        na, nb, nc, nd = n1(K, a), n1(K, b), n1(K, c), n1(K, d)
        ere = ceilS(K, na * c.e + nc * a.e + nb * d.e + nd * b.e + a.e * c.e + b.e * d.e + hiB(K, a, c) + hiB(K, b, d)) + 2 * nmon(K.L.D)
        eim = ceilS(K, na * d.e + nd * a.e + nb * c.e + nc * b.e + a.e * d.e + b.e * c.e + hiB(K, a, d) + hiB(K, b, c)) + 2 * nmon(K.L.D)
        return (mkTM(K, k1 - keep(K, b.v * (c.v + d.v)), ere), mkTM(K, k1 + keep(K, a.v * (d.v - c.v)), eim))
    E = ceilS(K, (mag1(K, a) + mag1(K, b)) * (mag1(K, c) + mag1(K, d)))
    return (pfail(E), pfail(E))


def cmulS(K, x, y):
    a, b, c, d = x[0], x[1], y[0], y[1]
    if guard(K.L, 2 * ((a.bd + b.bd) * (c.bd + d.bd))):
        k1 = keep(K, c.v * (a.v + b.v))
        return (mkTM(K, k1 - keep(K, b.v * (c.v + d.v)), 0), mkTM(K, k1 + keep(K, a.v * (d.v - c.v)), 0))
    return (pfail(0), pfail(0))


def ckmul(K, x, kr, ki):
    if ki == 0:
        return (pscale(K, kr, x[0]), pscale(K, kr, x[1]))
    if kr == 0:
        return (pneg(pscale(K, ki, x[1])), pscale(K, ki, x[0]))
    return (psub(K, pscale(K, kr, x[0]), pscale(K, ki, x[1])), padd(K, pscale(K, kr, x[1]), pscale(K, ki, x[0])))


def ccst(K, kr, ki):
    return (pconst(K, kr * 2 ** K.S), pconst(K, ki * 2 ** K.S))


def caddErr(x, er, ei):
    return (PM(x[0].v, x[0].e + er, x[0].bd), PM(x[1].v, x[1].e + ei, x[1].bd))


def psan(K, x):
    a, m, b = _memo(('san', K.L), lambda: (low1(K, nin(K)) * 2 ** nsub(K.L.w, 11), ones(K) * nsub(2 ** nsub(K.L.w, 10), 1), ones(K) * 2 ** nsub(K.L.w, 11)))
    return mkTM(K, (tonat(x.v + a) & m) - b, 0)


def laid(places, widths, n, w):
    """the polynomial whose signed digits stand one behind the other in n, digit i with widths[i] bits, moved by half: digit i at the bit place places[i] (all multiples of w, w a multiple of 8, widths at most w)"""
    key = ('laid', places, widths, w); r = _c.get(key)
    if r is None:
        assert w % 8 == 0 and all(p % w == 0 for p in places) and len(set(places)) == len(places) and max(widths) <= w; r = _c[key] = (sum(1 << (b - 1 + p) for p, b in zip(places, widths)), (max(places) + w) // 8, tuple(((1 << b) - 1, b, p // 8, p // 8 + (b + 7) // 8, (b + 7) // 8) for p, b in zip(places, widths)))
    off, size, D = r; a = bytearray(size)
    for m, b, i, j, k in D: a[i:j] = (n & m).to_bytes(k, 'little'); n >>= b
    return int.from_bytes(a, 'little') - off
def rowsOf(D):
    return [(b, c) for c in range(D + 1) for b in range(D - c + 1)]


def rowMask(w, ln):
    return nsub(2 ** (w * ln), 1)


def _castrows(Ks, Kd):
    """the rows that pcast moves, in bytes: (from, to, new place); no two rows meet in the new layout, so that laying them down is the same as adding them"""
    D = min(Ks.L.D, Kd.L.D); B = Ks.L.w // 8; assert Ks.L.w % 8 == 0; R = []; used = set()
    for (b, c) in rowsOf(D):
        n = nsub(nsub(D, b), c) + 1; s = Ks.L.w2 * b + Ks.L.w3 * c; d = Kd.L.w2 * b + Kd.L.w3 * c; R.append((B * s, B * (s + n), B * d)); q = set(range(d, d + n)); assert not q & used; used |= q
    return tuple(R), max(r[1] for r in R), max(r[2] + r[1] - r[0] for r in R), onesD(Kd, D) << nsub(Kd.L.w, 1), maskD(Ks, Kd.L.D), digit1(Ks.L)
def pcast(Ks, Kd, x):
    if Ks.L.w == Kd.L.w and Ks.S == Kd.S and guard(Kd.L, x.bd):
        rows, need, size, off, mask, one = _memo(('cast', Ks.L, Kd.L), lambda: _castrows(Ks, Kd))
        z = tonat(x.v + oin(Ks)); s = z.to_bytes(max(need, (z.bit_length() + 7) // 8), 'little'); a = bytearray(size)
        for i, j, k in rows: a[k:k + j - i] = s[i:j]
        A = absd(Ks, x)
        return PM(int.from_bytes(a, 'little') - off, x.e + nsub(A % one, (A & mask) % one), x.bd)
    return pfail(mag1(Ks, x))


def ccast(Ks, Kd, x):
    return (pcast(Ks, Kd, x[0]), pcast(Ks, Kd, x[1]))


def csan(K, x):
    return (psan(K, x[0]), psan(K, x[1]))


# ---------------- extras (not in Lean) ----------------

def layout_ok(L):
    kept = monos(L.D)
    pos = [pexp(L, t) for t in kept]
    if len(set(pos)) != len(pos):
        return False
    ps = set(pos)
    for u in monos(2 * L.D):
        if sum(u) > L.D and pexp(L, u) in ps:
            return False
    return L.w >= 2


def digits(K, x):
    z = tonat(x.v + oin(K))
    base = 2 ** K.L.w
    off = 2 ** (K.L.w - 1)
    return {t: ((z >> (K.L.w * pexp(K.L, t))) % base) - off for t in monos(K.L.D)}


def encode(K, cs):
    v = 0
    l1 = 0
    drop = 0
    ms = monos(K.L.D)
    for i, c in enumerate(cs):
        if i < len(ms):
            v += c << (K.L.w * pexp(K.L, ms[i]))
            l1 += abs(c)
        else:
            drop += abs(c)
    return PM(v, drop, l1)
