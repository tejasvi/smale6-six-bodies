#!/usr/bin/env python3
"""The three long products of mixtm4_twin_v1 with the whole numbers of python-flint: the same results, some twenty times faster.
install(T) puts them in place; without python-flint nothing is put in and the programs give the same texts, only slower."""
import json
import sys

try:
    import flint
except ImportError:
    flint = None

BIG = 4000   # bits; below this, plain Python multiplication


def install(T):
    if flint is None or getattr(T, '_fast_on', False):
        return T
    orig = dict(cmulC=T.cmulC, cmulS=T.cmulS, tailMask=T.tailMask, degMask=T.degMask)
    T._slow = orig
    mt, md = {}, {}

    def tailMask(K, m):
        key = (id(K), m)
        r = mt.get(key)
        if r is None:
            r = orig['tailMask'](K, m)
            mt[key] = r
        return r

    def degMask(K, d):
        key = (id(K), d)
        r = md.get(key)
        if r is None:
            r = orig['degMask'](K, d)
            md[key] = r
        return r

    fm = {}

    def fmasks(K):
        key = id(K)
        r = fm.get(key)
        if r is None:
            D = K.L.D
            r = ([flint.fmpz(degMask(K, i + 1)) for i in range(D)], [flint.fmpz(tailMask(K, T.nsub(D, i))) for i in range(D)],
                 flint.fmpz(T.digit1(K.L)))
            fm[key] = r
        return r

    def fmul(x, y):
        if x.bit_length() < BIG or y.bit_length() < BIG:
            return x * y
        return int(flint.fmpz(x) * flint.fmpz(y))

    def cmulC(K, x, y):
        a, b, c, d = x[0], x[1], y[0], y[1]
        if T.guard(K.L, 2 * ((a.bd + b.bd) * (c.bd + d.bd))):
            k1 = T.keep(K, fmul(c.v, a.v + b.v))
            d1 = T.digit1(K.L)
            Aa, Ab, Ac, Ad = T.absd(K, a), T.absd(K, b), T.absd(K, c), T.absd(K, d)
            na, nb, nc, nd = Aa % d1, Ab % d1, Ac % d1, Ad % d1
            D = K.L.D
            dm, tm, d1F = fmasks(K)
            AF = {}

            def F(v):
                r = AF.get(id(v))
                if r is None:
                    r = (v, flint.fmpz(v))
                    AF[id(v)] = r
                return r[1]

            def hib(ax, ay):
                fx, fy = F(ax), F(ay)
                acc = flint.fmpz(0)
                for i in range(D):
                    acc += ((fx & dm[i]) % d1F) * ((fy & tm[i]) % d1F)
                return int(acc)
            ere = T.ceilS(K, na * c.e + nc * a.e + nb * d.e + nd * b.e + a.e * c.e + b.e * d.e + hib(Aa, Ac) + hib(Ab, Ad)) + 2 * T.nmon(D)
            eim = T.ceilS(K, na * d.e + nd * a.e + nb * c.e + nc * b.e + a.e * d.e + b.e * c.e + hib(Aa, Ad) + hib(Ab, Ac)) + 2 * T.nmon(D)
            return (T.mkTM(K, k1 - T.keep(K, fmul(b.v, c.v + d.v)), ere), T.mkTM(K, k1 + T.keep(K, fmul(a.v, d.v - c.v)), eim))
        E = T.ceilS(K, (T.mag1(K, a) + T.mag1(K, b)) * (T.mag1(K, c) + T.mag1(K, d)))
        return (T.pfail(E), T.pfail(E))

    def cmulS(K, x, y):
        a, b, c, d = x[0], x[1], y[0], y[1]
        if T.guard(K.L, 2 * ((a.bd + b.bd) * (c.bd + d.bd))):
            k1 = T.keep(K, fmul(c.v, a.v + b.v))
            return (T.mkTM(K, k1 - T.keep(K, fmul(b.v, c.v + d.v)), 0), T.mkTM(K, k1 + T.keep(K, fmul(a.v, d.v - c.v)), 0))
        return (T.pfail(0), T.pfail(0))

    T.cmulC, T.cmulS, T.tailMask, T.degMask = cmulC, cmulS, tailMask, degMask
    T._fast_on = True
    return T


def uninstall(T):
    if getattr(T, '_fast_on', False):
        o = T._slow
        T.cmulC, T.cmulS, T.tailMask, T.degMask = o['cmulC'], o['cmulS'], o['tailMask'], o['degMask']
        T._fast_on = False


def run_cert(T, C, d):
    cd, yd, gR, gM = d['cert']['cdeg'], d['cert']['ydeg'], d['cert']['gR'], d['cert']['gM']
    Ks = [T.mk_kit(g, 64, 160) for g in range(max(cd, yd, gR, gM) + 1)]
    prg = [tuple(x) for x in d['rows']]
    out = d['rows_out']
    s = d['seed']
    k = len(s['pc'])
    x0 = [tuple(v) for v in s['x0']]
    y0 = [[tuple(v) for v in row] for row in s['Y0']]
    X, Y = C.newton(Ks, k, 6, cd, yd, s['pc'], s['h'], x0, y0, prg, out)
    r1 = C.checkCore(Ks[gR], Ks[gM], Ks[cd], Ks[yd], k, 6, prg, out, s['pc'], s['h'], [1] * 6, [1] * 6, X, Y, detail=True)
    A = r1[2]
    rR = [max(1, 3 * A[i]) for i in range(6)]
    rI = [max(1, 3 * A[6 + i]) for i in range(6)]
    r2 = C.checkCore(Ks[gR], Ks[gM], Ks[cd], Ks[yd], k, 6, prg, out, s['pc'], s['h'], rR, rI, X, Y, detail=True)
    return X, Y, r1, r2
