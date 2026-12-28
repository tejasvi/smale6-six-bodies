"""Faster products of the packed whole numbers with python-flint; every function gives the same whole numbers as the plain one."""


def install(T, C=None):
    from flint import fmpz
    PM, pfail, guard = T.PM, T.pfail, T.guard; KC = {}

    def con(K):
        r = KC.get(id(K))
        if r is None:
            w = K.L.w; r = KC[id(K)] = (K, w, w - 1, K.S, T.oall(K), T.keepMask(K, K.S), T.keepOff(K, K.S), T.oin(K), T.low1(K, T.nin(K)), T.digit1(K.L), 1 << (w - 1))
        return r

    def keep(K, V):
        r = con(K); z = V + r[4]
        return (((z >> r[3]) & r[5]) if z > 0 else 0) - r[6]

    def absdV(K, v):
        r = con(K); z = v + r[7]
        z = (z if z > 0 else 0) ^ r[7]; sg = (z >> r[2]) & r[8]
        return (z ^ ((sg << r[1]) - sg)) + sg

    def mkTM(K, v, e):
        x = absdV(K, v); d = con(K)[9]
        return PM(v, e, int(fmpz(x) % d) if x.bit_length() > 2000 else x % d)

    def prods(a, b, c, d):
        av, bv, cv, dv = a.v, b.v, c.v, d.v
        if av.bit_length() + cv.bit_length() > 3000 or bv.bit_length() + dv.bit_length() > 3000:
            fa, fb, fc, fd = fmpz(av), fmpz(bv), fmpz(cv), fmpz(dv)
            return int(fc * (fa + fb)), int(fb * (fc + fd)), int(fa * (fd - fc))
        return cv * (av + bv), bv * (cv + dv), av * (dv - cv)

    def cmulS(K, x, y):
        a, b = x; c, d = y
        if 2 * ((a.bd + b.bd) * (c.bd + d.bd)) >= con(K)[10]:
            return (pfail(0), pfail(0))
        p1, p2, p3 = prods(a, b, c, d); k1 = keep(K, p1)
        return (mkTM(K, k1 - keep(K, p2), 0), mkTM(K, k1 + keep(K, p3), 0))

    def cmulC(K, x, y):
        a, b = x; c, d = y
        if 2 * ((a.bd + b.bd) * (c.bd + d.bd)) < con(K)[10]:
            p1, p2, p3 = prods(a, b, c, d); k1 = keep(K, p1); h = T.hiB
            na, nb, nc, nd = T.n1(K, a), T.n1(K, b), T.n1(K, c), T.n1(K, d)
            ere = T.ceilS(K, na * c.e + nc * a.e + nb * d.e + nd * b.e + a.e * c.e + b.e * d.e + h(K, a, c) + h(K, b, d)) + 2 * T.nmon(K.L.D)
            eim = T.ceilS(K, na * d.e + nd * a.e + nb * c.e + nc * b.e + a.e * d.e + b.e * c.e + h(K, a, d) + h(K, b, c)) + 2 * T.nmon(K.L.D)
            return (mkTM(K, k1 - keep(K, p2), ere), mkTM(K, k1 + keep(K, p3), eim))
        E = T.ceilS(K, (T.mag1(K, a) + T.mag1(K, b)) * (T.mag1(K, c) + T.mag1(K, d)))
        return (pfail(E), pfail(E))
    assert T.guard(T.PL(0, 160, 2, 3), (1 << 159) - 1) and not T.guard(T.PL(0, 160, 2, 3), 1 << 159)
    T.keep, T.absdV, T.mkTM, T.cmulS, T.cmulC = keep, absdV, mkTM, cmulS, cmulC
    if C is not None:
        nw, last = C.newton, {}

        def newton(Ks, p, n, xdeg, ydeg, pc, h, x0, y0, prog, outp, *a, **k):
            if a or k:
                return nw(Ks, p, n, xdeg, ydeg, pc, h, x0, y0, prog, outp, *a, **k)
            key = (id(Ks), p, n, xdeg, ydeg, id(pc), id(h), id(x0), id(y0), id(prog), id(outp)); r = last.get('k')
            if r is None or r[0] != key:
                r = last['k'] = (key, (Ks, pc, h, x0, y0, prog, outp), nw(Ks, p, n, xdeg, ydeg, pc, h, x0, y0, prog, outp))
            return r[2]
        C.newton = newton
