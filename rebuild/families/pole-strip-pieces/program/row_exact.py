"""Exact integer polynomials with error terms: the operations of the test that Lean carries out."""
import sys
sys.set_int_max_str_digits(0)

def monos(D):
    out = []
    for g in range(D + 1):
        for a in range(g + 1):
            for b in range(g - a + 1):
                out.append((a, b, g - a - b))
    return out

def nmon(D):
    return (D + 1) * (D + 2) * (D + 3) // 6

class PL:

    def __init__(self, D, w):
        self.D = D
        self.w = w
        self.B = 2 * D + 1
        self._mon = monos(D)
        self._mask = None

    def pexp(self, t):
        return t[0] + self.B * t[1] + self.B * self.B * t[2]

def digit1(L):
    return 2 ** L.w - 1

class PM:
    __slots__ = ('p', 'm', 's', 'e', 'bd', 'ok')

    def __init__(self, p, m, s, e, bd, ok):
        self.p = p
        self.m = m
        self.s = s
        self.e = e
        self.bd = bd
        self.ok = ok

def pzero():
    return PM(0, 0, 0, 0, 0, True)

def dsum(L, x):
    return x % digit1(L)

def guard(L, b):
    return b < 2 ** (L.w - 16)

def shiftTo(L, sig, x):
    k = sig - x.s if sig >= x.s else 0
    return PM(x.p << k, x.m << k, sig, x.e << k, x.bd << k, x.ok and guard(L, x.bd << k))

def padd(L, x, y):
    sig = max(x.s, y.s)
    a = shiftTo(L, sig, x)
    b = shiftTo(L, sig, y)
    return PM(a.p + b.p, a.m + b.m, sig, a.e + b.e, a.bd + b.bd, a.ok and b.ok and guard(L, a.bd + b.bd))

def pneg(x):
    return PM(x.m, x.p, x.s, x.e, x.bd, x.ok)

def psub(L, x, y):
    return padd(L, x, pneg(y))

def pmul(L, MASK, x, y):
    xp = x.p * y.p + x.m * y.m
    xm = x.p * y.m + x.m * y.p
    kp = xp & MASK
    km = xm & MASK
    dropped = dsum(L, xp - kp + (xm - km))
    ax = dsum(L, x.p + x.m)
    ay = dsum(L, y.p + y.m)
    bd = 2 * nmon(L.D) * x.bd * y.bd
    return PM(kp, km, x.s + y.s, ax * y.e + ay * x.e + x.e * y.e + dropped, bd, x.ok and y.ok and guard(L, bd))

def czero():
    return (pzero(), pzero())

def cadd(L, x, y):
    return (padd(L, x[0], y[0]), padd(L, x[1], y[1]))

def csub(L, x, y):
    return (psub(L, x[0], y[0]), psub(L, x[1], y[1]))

def cneg(x):
    return (pneg(x[0]), pneg(x[1]))

def cmul(L, MASK, x, y):
    return (psub(L, pmul(L, MASK, x[0], y[0]), pmul(L, MASK, x[1], y[1])), padd(L, pmul(L, MASK, x[0], y[1]), pmul(L, MASK, x[1], y[0])))

def pconstS(L, S, v):
    if v < 0:
        av = -v
        return PM(0, av, S, 0, av, guard(L, av))
    return PM(v, 0, S, 0, v, guard(L, v))

def knormTo(L, St, x):
    if x.s <= St:
        return shiftTo(L, St, x)
    sh = x.s - St
    base = 2 ** L.w
    maskSh = 2 ** sh - 1
    np_ = 0
    nm = 0
    addE = 0
    nbd = 0
    for t in L._mon:
        k = L.w * L.pexp(t)
        a = (x.p >> k) % base
        b = (x.m >> k) % base
        if b <= a:
            v = a - b
            q = v >> sh
            rem = 0 if v & maskSh == 0 else 1
            np_ += q << k
            addE += rem
            nbd = q if nbd < q else nbd
        else:
            v = b - a
            q = v >> sh
            rem = 0 if v & maskSh == 0 else 1
            nm += q << k
            addE += rem
            nbd = q if nbd < q else nbd
    ne = (x.e + maskSh >> sh) + addE
    return PM(np_, nm, St, ne, nbd, x.ok and guard(L, nbd))

def cknormTo(L, St, x):
    return (knormTo(L, St, x[0]), knormTo(L, St, x[1]))

def kmul(L, M, S, x, y):
    return cknormTo(L, S, cmul(L, M, x, y))

def cstM(L, S, n):
    if 0 <= n:
        return (pconstS(L, S, n), pzero())
    return cneg((pconstS(L, S, -n), pzero()))

class XT:
    __slots__ = ('cs', 'er')

    def __init__(self, cs, er):
        self.cs = cs
        self.er = er

def ceilS(S, z):
    return z + (2 ** S - 1) >> S

def rconst(K, n):
    return cstM(K.L, K.S, n)[0]

def ccst(K, nr, ni):
    return (rconst(K, nr), rconst(K, ni))
