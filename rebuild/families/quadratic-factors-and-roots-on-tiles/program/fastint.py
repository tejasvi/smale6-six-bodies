"""fastint.py: the two products of tm.py with the large integers of the package python-flint (GMP). The same formulas, so the same numbers; only faster. Without python-flint the plain products of tm.py are used."""
import flint

BIG = 4000   # bits; below this, plain Python multiplication


def install(T):
    if getattr(T, '_with_gmp', False):
        return T
    orig = dict(cmulC=T.cmulC, cmulS=T.cmulS, tailMask=T.tailMask, degMask=T.degMask)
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
    T._with_gmp = True
    return T
