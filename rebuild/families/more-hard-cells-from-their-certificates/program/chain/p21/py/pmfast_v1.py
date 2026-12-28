import ctypes
import os

_L = ctypes.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'bin', 'libpm_fast_v1.so'))
_CP = ctypes.c_char_p
_L.pm_cmul.argtypes = [ctypes.c_int] * 5 + [_CP] * 4 + [ctypes.c_void_p] * 4
_L.pm_halve.argtypes = [ctypes.c_int] * 6 + [_CP, ctypes.c_void_p, ctypes.c_void_p]
_L.pm_norm.argtypes = [ctypes.c_int] * 4 + [_CP, ctypes.c_void_p]
STAT = {'checked': 0}


def install(T, R, E, check=False):
    old = dict(cmulC=T.cmulC, cmulS=T.cmulS, n1=T.n1, mkTM=T.mkTM, digits=T.digits, presT=R.presT, c0R=R.c0, c0E=E.c0)
    PM, ceilS, nmon, guard, pfail = T.PM, T.ceilS, T.nmon, T.guard, T.pfail
    info = {}
    fb = int.from_bytes

    def kp(K):
        r = info.get(K.L)
        if r is None:
            L = K.L.w // 64
            assert K.L.w == 64 * L and L in (3, 8), K.L
            nin = K.L.D * K.L.w3 + 1
            nb = nin * L * 8
            r = info[K.L] = (nb, T.oin(K), L, K.L.D, K.L.w2, K.L.w3, ctypes.create_string_buffer(nb), ctypes.create_string_buffer(nb), ctypes.create_string_buffer(4 * (K.L.D + 1) * L * 8),
                             ctypes.create_string_buffer(2 * L * 8), T.digit1(K.L), [T.pexp(K.L, t) for t in T.monos(K.L.D)], T.monos(K.L.D))
        return r

    def norms(K, v):
        nb, off, L, D, w2, w3, o1, o2, no = kp(K)[:9]
        _L.pm_norm(D, w2, w3, L, (v + off).to_bytes(nb, 'little'), no)
        q, b = L * 8, no.raw
        return [fb(b[i * q:(i + 1) * q], 'little') for i in range(D + 1)]

    def total(K, v):
        return sum(norms(K, v)) % T.digit1(K.L)

    def core(K, a, b, c, d):
        nb, off, L, D, w2, w3, o1, o2, no, bd = kp(K)[:10]
        r = _L.pm_cmul(D, w2, w3, L, K.S, (a.v + off).to_bytes(nb, 'little'), (b.v + off).to_bytes(nb, 'little'), (c.v + off).to_bytes(nb, 'little'), (d.v + off).to_bytes(nb, 'little'), o1, o2, no, bd)
        assert r == 0
        q = L * 8
        return fb(o1.raw, 'little') - off, fb(o2.raw, 'little') - off, fb(bd.raw[:q], 'little'), fb(bd.raw[q:], 'little'), no.raw, q, D

    def cmulC(K, x, y):
        a, b, c, d = x[0], x[1], y[0], y[1]
        if guard(K.L, 2 * ((a.bd + b.bd) * (c.bd + d.bd))):
            re, im, br, bi, no, q, D = core(K, a, b, c, d)
            N = [[fb(no[(k * (D + 1) + i) * q:(k * (D + 1) + i + 1) * q], 'little') for i in range(D + 1)] for k in range(4)]
            TL = []
            for n in N:
                t, s = [0] * (D + 2), 0
                for m in range(D, -1, -1):
                    s += n[m]
                    t[m] = s
                TL.append(t)
            na, nb_, nc, nd = TL[0][0], TL[1][0], TL[2][0], TL[3][0]

            def hi(p, r):
                n, t = N[p], TL[r]
                return sum(n[i + 1] * t[D - i] for i in range(D))
            ere = ceilS(K, na * c.e + nc * a.e + nb_ * d.e + nd * b.e + a.e * c.e + b.e * d.e + hi(0, 2) + hi(1, 3)) + 2 * nmon(D)
            eim = ceilS(K, na * d.e + nd * a.e + nb_ * c.e + nc * b.e + a.e * d.e + b.e * c.e + hi(0, 3) + hi(1, 2)) + 2 * nmon(D)
            return (PM(re, ere, br), PM(im, eim, bi))
        E_ = ceilS(K, (T.mag1(K, a) + T.mag1(K, b)) * (T.mag1(K, c) + T.mag1(K, d)))
        return (pfail(E_), pfail(E_))

    def cmulS(K, x, y):
        a, b, c, d = x[0], x[1], y[0], y[1]
        if guard(K.L, 2 * ((a.bd + b.bd) * (c.bd + d.bd))):
            re, im, br, bi = core(K, a, b, c, d)[:4]
            return (PM(re, 0, br), PM(im, 0, bi))
        return (pfail(0), pfail(0))

    def n1(K, x):
        return total(K, x.v)

    def mkTM(K, v, e):
        return PM(v, e, total(K, v))

    def digits(K, x):
        r = kp(K)
        b, q, h = (x.v + r[1]).to_bytes(r[0], 'little'), r[2] * 8, 1 << (K.L.w - 1)
        return {t: fb(b[s * q:(s + 1) * q], 'little') - h for t, s in zip(r[12], r[11])}

    def presT(K, a, hi, x):
        D = K.L.D
        if x.v == 0:
            return x
        if guard(K.L, 2 * (x.bd + D * nmon(D))):
            nb, off, L, D, w2, w3, o1, o2, no, bd = kp(K)[:10]
            _L.pm_halve(D, w2, w3, L, a, 1 if hi else 0, (x.v + off).to_bytes(nb, 'little'), o1, bd)
            return PM(fb(o1.raw, 'little') - off, x.e + D * nmon(D), fb(bd.raw[:L * 8], 'little'))
        return pfail(T.mag1(K, x))

    def c0(K, x):
        h = 1 << (K.L.w - 1)
        return ((x.v + h) & ((1 << K.L.w) - 1)) - h

    new = dict(cmulC=cmulC, cmulS=cmulS, n1=n1, mkTM=mkTM, digits=digits, presT=presT, c0R=c0, c0E=c0)
    if check:
        def both(k):
            f, g = new[k], old[k]

            def h(*a):
                u, v = f(*a), g(*a)
                if tuple(u) != tuple(v) if not isinstance(u, (int, dict)) else u != v:
                    raise SystemExit('DIFFERENCE in ' + k)
                STAT['checked'] += 1
                STAT[k] = STAT.get(k, 0) + 1
                return u
            return h
        new = {k: both(k) for k in new}
    T.cmulC, T.cmulS, T.n1, T.mkTM, T.digits, R.presT, R.c0, E.c0 = (new[k] for k in ('cmulC', 'cmulS', 'n1', 'mkTM', 'digits', 'presT', 'c0R', 'c0E'))
    return STAT
