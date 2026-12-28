#!/usr/bin/env python3
"""maker08 twin_fast_v2 (= v1 + hiB sums on fmpz: masked slot sums mod 2^w - 1 in GMP, masks cached as fmpz per kit): SPEED patch of lean6eng8a's bit-exact twin (frozen mixtm4_twin_v1 7bbccd70a73bd240), same integers out:
  * the three Gauss products of cmulC / cmulS run on python-flint fmpz (GMP) and come back as Python ints (20x faster at 500 kbit);
  * cmulC computes absd of each operand once and reuses it for n1 and the hiB sums (the original recomputes absd per term);
  * tailMask / degMask memoized per kit.
Every function returns exactly what the original returns (pure integer arithmetic, same formulas).  install(T) patches the module
in place; selftest compares newton + checkCore of a certificate JSON with and without the patch (all registers, A, B, verdict).
usage: twin_fast_v2.py selftest CERT.json"""
import json
import sys

import flint

BIG = 4000   # bits; below this, plain Python multiplication


def install(T):
    if getattr(T, '_hoprod1_fast', False):
        return T
    orig = dict(cmulC=T.cmulC, cmulS=T.cmulS, tailMask=T.tailMask, degMask=T.degMask)
    T._hoprod1_orig = orig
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
    T._hoprod1_fast = True
    return T


def uninstall(T):
    if getattr(T, '_hoprod1_fast', False):
        o = T._hoprod1_orig
        T.cmulC, T.cmulS, T.tailMask, T.degMask = o['cmulC'], o['cmulS'], o['tailMask'], o['degMask']
        T._hoprod1_fast = False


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


def selftest(fn):
    import time
    sys.path.insert(0, 'old/maker08/py/frozen')
    import mixtm4_twin_v1 as T
    import mixcore_twin_v3 as C
    d = json.load(open(fn))
    t0 = time.time()
    X0, Y0, a1, a2 = run_cert(T, C, d)
    t1 = time.time()
    install(T)
    X1, Y1, b1, b2 = run_cert(T, C, d)
    t2 = time.time()
    same = (X0 == X1 and Y0 == Y1 and a1[0] == b1[0] and a1[2] == b1[2] and a1[3] == b1[3] and a2[0] == b2[0] and a2[2] == b2[2]
            and a2[3] == b2[3])
    print(f'SELFTEST {fn.split("/")[-1]}: identical={same} verdict={a2[0]} orig {t1 - t0:.2f}s fast {t2 - t1:.2f}s', flush=True)
    return same


if __name__ == '__main__':
    if sys.argv[1] == 'selftest':
        ok = all(selftest(f) for f in sys.argv[2:])
        print('ALL_IDENTICAL' if ok else 'MISMATCH')
