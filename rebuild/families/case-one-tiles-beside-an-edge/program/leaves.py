# The length of a complex number is formed after C. F. Borges, An Improved Algorithm for hypot(a,b), arXiv:1904.09481 (2019), as the GNU C Library does it.
"""leaves.py: one leaf of a tree out of its chart, its sign and its box. Nothing else goes in.

A box holds three (chart MS: four) real or complex coordinates, each with its half width, as whole numbers in units of 2^-48. All
quantities of the leaf are polynomials of degree 4 in the three variables that run over the box, with a bound for the rest; the
coefficients of a polynomial stand in one long whole number, 128 or 192 bits for each (SLOT). For every one of the twelve sign classes one test
after the other is tried until one excludes the class; the numbers that this test needs are roots and inverses at the middle of
the box, rounded to 2^-26. These numbers and the name of the test are what the Lean text of the leaf says.

The polynomials are computed exactly. Ordinary floating-point numbers only give the values that are rounded to 2^-26.
If the package gmpy2 is there, its long whole numbers are used: the same results, several times faster."""
import cmath
import itertools
import math
try:
    from gmpy2 import mpz as big
except ImportError:
    big = int

SC, SEED = 48, 26
SL = globals().get('SLOT', 128)


def monos(n, d):
    out = [a for k in range(d + 1) for a in itertools.product(range(k + 1), repeat=n) if sum(a) == k]
    out.sort(key=lambda a: (sum(a), tuple((-x for x in a))))
    return out


def cdiv(z, k):
    return z + (1 << k) - 1 >> k


class Lay:

    def __init__(self, n, d, SC, s, badbits=10):
        """n variables, degree d, scale 2^SC, s bits for a coefficient"""
        self.n, self.d, self.SC, self.s = (n, d, SC, s)
        self.D = 2 * d + 1
        self.K = monos(n, d)
        self.NK = len(self.K)
        self.kept = sorted((self.idx(a) for a in self.K))
        self.NKpos = max(self.kept) + 1
        self.NFpos = self.D ** n
        ms = (1 << s) - 1
        self.MS = ms
        self.HALF = 1 << s - 1
        self.ONE = 1 << SC
        self.ONESF = sum((1 << s * j for j in range(self.NFpos)))
        self.BIASF = self.ONESF << s - 1
        self.ONESK = sum((1 << s * j for j in range(self.NKpos)))
        self.BIASKF = self.ONESK << s - 1
        kset = set(self.kept)
        self.KEEPF = sum(((1 << s - SC) - 1 << s * j for j in self.kept))
        self.BIASK = sum((1 << s - 1 - SC + s * j for j in self.kept))
        self.KEEPALL = sum((ms << s * j for j in self.kept))
        self.HIGH = self.ONESF * ms - self.KEEPALL
        top = ms ^ (1 << s - badbits) - 1
        self.BAD = sum(((top if j in kset else ms) << s * j for j in range(self.NKpos)))
        self.TOPK = s * self.NKpos
        for k in ('ONESF', 'BIASF', 'ONESK', 'BIASKF', 'KEEPF', 'BIASK', 'KEEPALL', 'HIGH', 'BAD'):
            setattr(self, k, big(getattr(self, k)))

    def idx(self, a):
        return sum((x * self.D ** i for i, x in enumerate(a)))

    def unpack(self, P):
        out = {}
        for a in self.K:
            j = self.idx(a)
            dgt = P + self.BIASKF >> self.s * j & self.MS
            out[a] = int(dgt) - self.HALF
        return out


def absdig(q, s1, ones, bias):
    f = q >> s1 & ones
    nn = ones - f
    return (q ^ bias - nn) + nn


def cm_cst(ly, a, b):
    return (a, b, abs(a) + abs(b), 0)


def cm_add(x, y):
    return (x[0] + y[0], x[1] + y[1], x[2] + y[2], x[3] + y[3])


def cm_sub(x, y):
    return (x[0] - y[0], x[1] - y[1], x[2] + y[2], x[3] + y[3])


def cm_neg(x):
    return (-x[0], -x[1], x[2], x[3])


def cm_smul(k, x):
    return (k * x[0], k * x[1], abs(k) * x[2], abs(k) * x[3])


def part(ly, x):
    q = x + ly.BIASF
    if q < 0:
        q = 0
    A = absdig(q, ly.s - 1, ly.ONESF, ly.BIASF)
    drop = (A & ly.HIGH) % ly.MS
    ks = (A & ly.KEEPALL) % ly.MS
    P = (q >> ly.SC & ly.KEEPF) - ly.BIASK
    return (P, ks, drop)


def cm_mul(ly, a, b):
    ar, ai, La, ea = a
    br, bi, Lb, eb = b
    ok = (La + 1) * (Lb + 1) < ly.HALF
    k1 = br * (ar + ai)
    k2 = ar * (bi - br)
    k3 = ai * (br + bi)
    Pr, ksr, dr = part(ly, k1 - k3)
    Pi, ksi, di = part(ly, k1 + k2)
    T = ea * (Lb + eb) + eb * La
    L = cdiv(ksr + ksi, ly.SC) + 2 * ly.NK
    e = cdiv(dr + di + T, ly.SC) + 2 * ly.NK
    return ((Pr, Pi, int(L), int(e)), ok)


def cm_norm(ly, x):
    ok = x[2] < ly.HALF
    Ls = 0
    for P in (x[0], x[1]):
        q = P + ly.BIASKF
        if q < 0:
            q = 0
        Ls += absdig(q, ly.s - 1, ly.ONESK, ly.BIASKF) % ly.MS
    return ((x[0], x[1], int(Ls), x[3]), ok)


def cm_mk(ly, re, im):
    ok = True
    Ls = 0
    for P in (re, im):
        q = P + ly.BIASKF
        ok = ok and q >= 0 and (q >> ly.TOPK == 0)
        if q < 0:
            q = 0
        A = absdig(q, ly.s - 1, ly.ONESK, ly.BIASKF)
        ok = ok and A & ly.BAD == 0
        Ls += A % ly.MS
    return ((re, im, int(Ls), 0), bool(ok))


def cm_rcp(ly, a, r):
    pr, okm = cm_mul(ly, a, r)
    sres, okn = cm_norm(ly, cm_sub(cm_cst(ly, ly.ONE, 0), pr))
    sig = (sres[2] + sres[3])
    ok = okm and okn and (sig < ly.ONE) and (r[3] == 0)
    den = ly.ONE - sig if sig < ly.ONE else 0
    e = (r[2] * sig + den - 1) // den if den > 0 else 0
    return ((r[0], r[1], r[2], e), ok)


LY = Lay(3, 4, SC, SL)
ONE = 1 << SC


class G:
    __slots__ = ('m', 'ok')

    def __init__(s, m, ok=True):
        s.m, s.ok = (m, ok)

    def __add__(a, b):
        return G(cm_add(a.m, b.m), a.ok and b.ok)

    def __sub__(a, b):
        return G(cm_sub(a.m, b.m), a.ok and b.ok)

    def __neg__(a):
        return G(cm_neg(a.m), a.ok)

    def __mul__(a, b):
        if b is None:
            return a
        m, o = cm_mul(LY, a.m, b.m)
        return G(m, o and a.ok and b.ok)

    def __rmul__(a, b):
        return a if b is None else NotImplemented


class Fail(Exception):
    pass


def cst(a, b=0):
    return G(cm_cst(LY, a, b))


def smul(k, a):
    return G(cm_smul(k, a.m), a.ok)


def lin(i, h):
    return G((h << LY.s * LY.D ** i, 0, h, 0))


def norm(a):
    m, o = cm_norm(LY, a.m)
    return G(m, o and a.ok)


def strip(a):
    return G((a.m[0], a.m[1], a.m[2], 0), a.ok)


def hi(a):
    return a.m[2] + a.m[3]


C1 = cst(ONE)


def one(a):
    return C1 if a is None else a


def dig0(P):
    return int((P + LY.HALF) % (1 << LY.s) - LY.HALF)


def c0(a):
    return complex(dig0(a.m[0]), dig0(a.m[1])) / ONE


def l1N(P):
    q = max(P + LY.BIASKF, 0)
    return int(absdig(q, LY.s - 1, LY.ONESK, LY.BIASKF) % LY.MS)


def lo_ok(a):
    r0, i0 = (abs(dig0(a.m[0])), abs(dig0(a.m[1])))
    RR = l1N(a.m[0]) + l1N(a.m[1]) - r0 - i0 + a.m[3]
    return a.ok and a.m[2] < LY.HALF and ((1 + RR) ** 2 <= r0 * r0 + i0 * i0)


def lo_max(a):
    r0, i0 = (abs(dig0(a.m[0])), abs(dig0(a.m[1])))
    RR = l1N(a.m[0]) + l1N(a.m[1]) - r0 - i0 + a.m[3]
    return math.isqrt(r0 * r0 + i0 * i0) - RR if a.ok and a.m[2] < LY.HALF else -1


def seed(z):
    return (round(z.real * 2 ** SEED), round(z.imag * 2 ** SEED))


def sd(p):
    return cst(p[0] << SC - SEED, p[1] << SC - SEED)


def rq(z, k):
    """z^(-1/k), principal value, rounded to 2^-26; the last step in whole numbers, so that the C library's last digit does not matter"""
    w = cmath.exp(-cmath.log(z) / k)
    s = 100
    x, y, a, b = [int(math.ldexp(v, s)) for v in (w.real, w.imag, z.real, z.imag)]
    for _ in range(k):
        a, b = (a * x - b * y) >> s, (a * y + b * x) >> s
    a, b = (1 << s) - a, -b
    x, y = x + ((x * a - y * b) >> s) // k, y + ((x * b + y * a) >> s) // k
    h = 1 << (s - SEED - 1)
    return (x + h) >> (s - SEED), (y + h) >> (s - SEED)


def cdivn(a, b):
    return (a + b - 1) // b


def widen(z, sig):
    L = hi(z)
    return G((z.m[0], z.m[1], z.m[2], z.m[3] + cdivn(L * sig, ONE - sig)), z.ok)


def sd7(p):
    return cst(p[0] << SC - SEED - 7, p[1] << SC - SEED - 7)


def root2(T, n0):
    n = sd(n0)
    u = C1 - n * (n * T)
    h = cst(40 << SC) + smul(35, u)
    for k in (48, 64, 128):
        h = cst(k << SC) + u * h
    w = strip(sd7(n0) * h)
    a = T * w
    res = norm(C1 - a * w)
    sig = hi(res)
    if sig >= ONE or not res.ok:
        return None
    s2 = cdivn(sig * ONE, 2 * ONE - sig)
    return (widen(T * a, s2), widen(w, s2), a)


def ballrad(X, num, den):
    Y = int(X) ** num
    Y = Y << SC * (den - num) if den >= num else -(-Y >> SC * (num - den))
    r = int(round(Y ** (1.0 / den))) if Y < 2 ** 900 else 0
    while r ** den < Y:
        r += max(1, r >> 40)
    return r


def ball(r, ok=True):
    return G((0, 0, 0, r), ok)


def cube(NU, n0):
    n = sd(n0)
    u = C1 - n * (n * (n * NU))
    h = cst(42 << SC) + smul(35, u)
    for k in (54, 81, 243):
        h = cst(k << SC) + u * h
    w = strip(cst(round(n0[0] * 2 ** (SC - SEED) / 243), round(n0[1] * 2 ** (SC - SEED) / 243)) * h)
    a = NU * w
    aw = a * w
    res = norm(C1 - aw * w)
    sig = hi(res)
    sig = (9 * sig + 15) // 16 if 4 * sig <= ONE else (5 * sig + 3) // 4
    if 4 * sig > ONE or not res.ok:
        return None
    return (widen(aw, 3 * sig), widen(a, sig))


S3I = round(math.sqrt(3) / 2 * 2 ** SC)
OM = [None, G((-(ONE >> 1), S3I, (ONE >> 1) + S3I, 1)), G((-(ONE >> 1), -S3I, (ONE >> 1) + S3I, 1))]


def ginv(T, n0):
    n = sd(n0)
    u = C1 - n * T
    h = C1 + u
    for _ in range(3):
        h = C1 + u * h
    N = strip(n * h)
    m, o = cm_rcp(LY, T.m, N.m)
    return G(m, o and T.ok and N.ok)


def sinv(T, sds, key):
    z = c0(T)
    if abs(z) < 1e-07:
        raise Fail(key)
    sds[key] = seed(1 / z)
    if max((abs(v) for v in sds[key])) >= 1 << 60:
        raise Fail(key)
    r = ginv(T, sds[key])
    if not r.ok:
        raise Fail(key)
    return r


class B0:
    pass


def base(eps, t, sds):
    b = B0()
    x = eps - C1
    b.eps, b.t, b.x = (eps, t, x)
    b.x2 = x * x
    b.x3 = b.x2 * x
    b.x4 = b.x2 * b.x2
    b.t2 = t * t
    b.t3 = b.t2 * t
    D = C1 - b.x3 * b.t3
    b.iD = sinv(D, sds, 'D')
    b.q = (C1 - x + b.x2) * b.iD
    b.m3h = eps * b.q
    b.opx = C1 + b.x2
    b.opt = C1 + b.t2
    b.omxt = C1 - b.x2 * b.t2
    b.xt3 = x * b.t3
    b.mu2 = -(x * (C1 + b.t3) * b.iD)
    b.S0 = C1 + b.mu2 + b.t2 * b.m3h
    b.x2opt = b.x2 * b.opt
    b.xomxt = x * b.omxt
    b.xopx = x * b.opx
    return b


def nonzero(E):
    if lo_ok(E):
        return (0, None)
    z = c0(E)
    if abs(z) < 1e-09:
        return None
    n0 = seed(1 / z)
    n = sd(n0)
    u = C1 - n * E
    h = C1 + u
    for _ in range(3):
        h = C1 + u * h
    N = strip(h)
    r = norm(C1 - N * (C1 - u))
    return (1, n0) if r.ok and hi(r) < ONE else None


def rootz(T, sds, key):
    z = c0(T)
    if not T.ok:
        raise Fail(key)
    if abs(z) > 1e-09:
        sds[key] = rq(z, 2)
        r = root2(T, sds[key])
        if r is not None:
            return r
    h = norm(T)
    sds.pop(key, None)
    r = ballrad(hi(h), 3, 2)
    sds[key + ('b',)] = r
    return (ball(r, h.ok), None, None)


MON = LY.K
LOW = [i for i, m in enumerate(MON) if sum(m) <= LY.d - 1]
EQ = [i for i, m in enumerate(MON) if m[2] >= 1]
POS = {m: i for i, m in enumerate(MON)}
PAIR = [(EQ.index(POS[q]), a, k) for a, i in enumerate(LOW) for k in range(len(MON)) for q in [tuple(x + y for x, y in zip(MON[i], MON[k]))] if sum(q) <= LY.d and q[2] >= 1]


def coefs(a):
    re, im = LY.unpack(a.m[0]), LY.unpack(a.m[1])
    return [complex(re[m], im[m]) / ONE for m in MON]


def solve(A, k):
    """linear equations with k right sides (behind the matrix in the rows of A), by elimination with the largest pivot; None if singular"""
    n = len(A)
    for c in range(n):
        p = max(range(c, n), key=lambda i: abs(A[i][c].real) + abs(A[i][c].imag))
        if A[p][c] == 0:
            return None
        A[c], A[p] = A[p], A[c]
        top = A[c][c + 1:]
        for i in range(c + 1, n):
            f = A[i][c] / A[c][c]
            if f != 0:
                A[i][c + 1:] = [x - f * y for x, y in zip(A[i][c + 1:], top)]
    X = [None] * n
    for i in range(n - 1, -1, -1):
        r = A[i]
        X[i] = [(r[n + j] - sum([r[c] * X[c][j] for c in range(i + 1, n)])) / r[i] for j in range(k)]
    return X


def elimA(fs, g):
    """polynomials a of degree 3 or less for which f + a g has no term with the third variable up to degree 4"""
    A = [[0j] * len(LOW) + [-f[i] for f in fs] for i in EQ]
    for r, a, k in PAIR:
        A[r][a] = g[k]
    X = solve(A, len(fs))
    if X is None or not all([cmath.isfinite(z) for x in X for z in x]) or max([abs(z) for x in X for z in x]) > 2 ** 10:
        return None
    return [[seed(x[j]) for x in X] for j in range(len(fs))]


def poly(A):
    re = sum((p[0] << SC - SEED << LY.s * LY.idx(MON[i]) for p, i in zip(A, LOW)))
    im = sum((p[1] << SC - SEED << LY.s * LY.idx(MON[i]) for p, i in zip(A, LOW)))
    m, o = cm_mk(LY, re, im)
    return G(m, o)


def krtest(C, K, N, s0):
    z = c0(N)
    if abs(z) < 1e-09 or not (C.ok and K.ok and N.ok):
        return None
    n0 = seed(1 / z)
    n = sd(n0)
    u = C1 - n * N
    h = C1 + u
    for _ in range(3):
        h = C1 + u * h
    Ni = strip(n * h)
    r = norm(C1 - N * Ni)
    sig = hi(r)
    if not r.ok or sig >= ONE:
        return None
    c, k = (hi(norm(C)), hi(norm(K * Ni)))
    return n0 if c ** 3 * k ** 2 < 120 * s0 ** 3 * (ONE - sig) ** 2 else None


def katest(X, M, S0):
    z = c0(M)
    if abs(z) < 1e-09 or not (X.ok and M.ok):
        return None
    n0 = seed(1 / z)
    n = sd(n0)
    u = C1 - n * M
    h = C1 + u
    for _ in range(3):
        h = C1 + u * h
    Ni = strip(n * h)
    r = norm(C1 - M * Ni)
    sig = hi(r)
    if not r.ok or sig >= ONE:
        return None
    k = hi(norm(S0 * X * Ni))
    return n0 if k < 99 * (ONE - sig) else None


SB = 40
B0V, B1V = lin(0, ONE), lin(1, ONE)
RT = True
SH = SC - SEED


class Leaf:

    def __init__(L, b, J, sds, kap=None, first=True, ka=True, only=None, real=False, dd=None):
        L.b, L.sds, L.codes, L.E, L.diag, L.xmc, L.s0 = (b, sds, {}, {}, [], {}, lo_max(b.S0))
        s0 = lo_max(b.S0)
        T23 = b.omxt * (b.x2 * J[0][9] * J[0][4] - one(J[0][7])) if J[0][4] is None or all((I[4] is J[0][4] for I in J)) else None
        R23 = rootz(T23, sds, ('T23', 0)) if T23 is not None else None
        for j, I in enumerate(J):
            if only and j != only[0]:
                L.diag.append(None)
                continue
            W, W2, W3, S, S2, S3, g, g2, g3, ff, al, be = I
            fW = ff * W2
            T12 = b.opx * (b.x2 * S2 + W2)
            T13 = b.opt * (one(g2) + fW)
            if R23 is None:
                T23_ = b.omxt * (b.x2 * ff * S2 - one(g2))
                r23 = rootz(T23_, sds, ('T23', j))
            else:
                r23, T23_ = (R23, T23)
            r12, r13 = (rootz(T12, sds, ('T12', j)), rootz(T13, sds, ('T13', j)))
            Z12, Z13, Z23 = (r12[0], r13[0], r23[0])
            L.diag.append((T12, T13, T23_, W3 if j == 0 else W2))
            Wz = W * Z23
            P = S * (b.x4 * S2 - W2) * Z13
            Rr = b.xt3 * g * (one(g2) - b.t2 * fW) * Z12
            tz = b.t3 * Z12
            E1 = Wz * P
            E2 = Wz * Rr
            E3 = tz * Z13 * ((one(g2) - b.x4 * b.t2 * (ff * S2)) * S * g)
            nk = None
            for s13 in (1, -1):
                for s23 in (1, -1):
                    if only and (j, s13, s23) != only:
                        continue
                    E = {(1, 1): lambda: E1 - E2 + E3, (1, -1): lambda: E1 - E2 - E3, (-1, 1): lambda: -E1 - E2 - E3, (-1, -1): lambda: -E1 - E2 + E3}[s13, s23]()
                    c = nonzero(E)
                    L.E[j, s13, s23] = E
                    if c is None and s0 > 0:
                        if nk is None:
                            zz = Z13 * Z23
                            x3S = b.x3 * S3
                            Wz3 = W3 * Z23
                            NA = b.opx * zz * (x3S * W3)
                            tg = tz * g3
                            NB = tg * (b.x2opt * Wz3)
                            NC = tg * (b.omxt * (x3S * Z13))
                            KA = b.xopx * zz * b.x2 * be
                            KB = tz * (b.opt * Z23) * b.x2 * al
                            KC = tz * (b.xomxt * Z13) * b.x2 * al
                            C = (S2 * g2 if S2 is not None else g2 if g2 is not None else C1) + b.mu2 * W2 * g2 + b.m3h * fW * S2
                            nk = 1
                            if al is not None:
                                NA, NB, NC = (NA * al, NB * al, NC * al)
                        N = {(1, 1): lambda: NA - NB - NC, (1, -1): lambda: NA - NB + NC, (-1, 1): lambda: -NA - NB + NC, (-1, -1): lambda: -NA - NB - NC}[s13, s23]()
                        K = {(1, 1): lambda: KB + KC - KA, (1, -1): lambda: KB - KC - KA, (-1, 1): lambda: KB - KC + KA, (-1, -1): lambda: KB + KC + KA}[s13, s23]()
                        r = krtest(C, K, N, s0)
                        gE = None
                        if r:
                            c = (2, r)
                        else:
                            gE = coefs(E)
                            A = elimA([coefs(f) for f in (C, K, N)], gE)
                            if A is not None:
                                C_, K_, N_ = [f + poly(a) * E for f, a in zip((C, K, N), A)]
                                r = krtest(C_, K_, N_, s0)
                                c = (3, r, A) if r else None
                        if c is None and ka and (kap is not None) and (r12[1] is not None) and (r13[1] is not None) and (r23[1] is not None):
                            try:
                                X, M = L.xm(I, j, r12, r13, r23, s13, s23, kap)
                            except Fail:
                                X = None
                            if X is not None:
                                r = katest(X, M, b.S0)
                                if r:
                                    c = (4, r)
                                else:
                                    A = elimA([coefs(X), coefs(M)], gE)
                                    if A is not None:
                                        X_, M_ = (X + poly(A[0]) * E, M + poly(A[1]) * E)
                                        r = katest(X_, M_, b.S0)
                                        c = (5, r, A) if r else None
                    if c is None and real and RT:
                        c = realtest(b, I, r12, r13, r23, s13, s23, sds, j, dd, E, coefs(E))
                    L.codes[j, s13, s23] = c
                    if c is None and first:
                        L.fail = (j, s13, s23)
                        return
        L.fail = None if all((v is not None for v in L.codes.values())) else [k for k, v in L.codes.items() if v is None][0]

    def ka_base(L):
        b, sds = (L.b, L.sds)
        if not hasattr(b, 'p1'):
            b.a = -((C1 + b.xt3 * (C1 - b.x)) * b.iD)
            two = smul(2, C1)
            y1 = (b.a + b.t2 * b.q) * sinv(b.S0, sds, 'S0')
            y2 = y1 * (two - b.eps * y1)
            y4 = y2 * (two - b.eps * y2)
            y5 = y4 + y1 - b.eps * y4 * y1
            r = (C1 - b.x) * sinv(b.opx, sds, 'opx')
            b.p1 = -(r + y5 - b.eps * r * y5)
            b.ixopx = sinv(b.xopx, sds, 'xopx')
        return b

    def xm(L, I, j, r12, r13, r23, s13, s23, kap):
        b = L.ka_base()
        W, W2, W3, S, S2, S3, g, g2, g3, ff, al, be = I
        three = smul(3, C1)
        if j not in L.xmc:
            fW = ff * W2
            y12, y13, y23 = [r[1] * r[1] * r[1] for r in (r12, r13, r23)]
            tz = b.t3 * r12[0]
            Gg = ((C1 - b.x) * S2 + b.a * W2 + b.q * fW * S2) * sinv(b.x2 * S2 + W2, L.sds, ('A0', j)) * kap
            fG = Gg * al
            tzx = tz * b.ixopx
            aS = one(al) * S3
            A = cmb(al, b.p1 * kap, smul(3, Gg) + fG * Gg * (three + fG))
            tail = smul(2, one(S3)) - aS * S3
            L.xmc[j] = (A, tail, tzx * (b.opt * y13), tzx * (b.xomxt * y23), b.xopx * (W3 * y12) * S3, b.t3 * (b.opt * (W3 * y13)), b.t3 * b.xomxt * y23 * S3, C1 - aS)
        A, tail, d1, d2, M1, M2, M3, omf = L.xmc[j]
        d = {(1, 1): lambda: d1 + d2, (1, -1): lambda: d1 - d2, (-1, 1): lambda: d2 - d1, (-1, -1): lambda: -d1 - d2}[s13, s23]()
        M_ = {(1, 1): lambda: M1 - M2 - M3, (1, -1): lambda: M1 - M2 + M3, (-1, 1): lambda: M1 + M2 - M3, (-1, -1): lambda: M1 + M2 + M3}[s13, s23]()
        return (cmb(al, A, d * al * d - smul(2, d)) + tail, omf * M_)


def cmb(F, a, b):
    return a + b + a * F * b


def cubes(NU, sds):
    z = c0(NU)
    r = None
    if not NU.ok:
        raise Fail('NU')
    if abs(z) > 1e-09:
        sds['Y'] = rq(z, 3)
        r = cube(NU, sds['Y'])
    if r is None:
        sds.pop('Y', None)
        h = norm(NU)
        r1 = ballrad(hi(h), 1, 3)
        r2 = ballrad(r1, 2, 1)
        sds['Yb'] = (r1, r2)
        W = (ball(r1, h.ok), ball(r2, h.ok))
        return [W, W, W]
    return [r, (OM[1] * r[0], OM[2] * r[1]), (OM[2] * r[0], OM[1] * r[1])]


def sig(c):

    def hn(l, B):
        r = l[-1]
        for a in reversed(l[:-1]):
            r = a + B * r
        return r
    k = lambda p: cst(p[0] << SC - SB, p[1] << SC - SB)
    return hn([hn([k(p) for p in row], B0V) for row in c], B1V)


def cj(a):
    return G((a.m[0], -a.m[1], a.m[2], a.m[3]), a.ok)


def imgt(a):
    i0 = abs(dig0(a.m[1]))
    return a.ok and a.m[2] < LY.HALF and (l1N(a.m[1]) - i0 + a.m[3] < i0)


def ratios(b, I, r12, r13, r23, a, c, sds, j):
    W, W2, W3, S, S2, S3, g, g2, g3, ff, al, be = I
    ix = sinv(b.x, sds, 'x')
    iW = sinv(W, sds, ('iW', j))
    T12 = b.opx * (b.x2 * S2 + W2)
    r = T12 * r12[1] * ix
    A = r if S is None else r * sinv(S, sds, ('iS', j))
    B = r * iW
    P = b.t * g * r13[1] * A
    R_ = b.t * b.x * g * r23[1] * B
    return (A, B, P if a > 0 else -P, R_ if c > 0 else -R_)


def reduce(Qs, E, gE):
    al = elimA([coefs(q) for q in Qs], gE)
    if al is None:
        return None
    o = []
    for q, a in zip(Qs, al):
        M2 = q + poly(a) * E
        if not M2.ok:
            return None
        z = coefs(M2)
        c = [[(lambda v: (round(v.real * 2 ** SB), round(v.imag * 2 ** SB)))(z[POS[i, k, 0]]) for i in range(4 - k)] for k in range(4)]
        sm = sig(c)
        rho = hi(norm(M2 - sm)) + 1
        o.append((a, c, rho, G((sm.m[0], sm.m[1], sm.m[2], sm.m[3] + rho), sm.ok)))
    return o


def parts(Z):
    Zc = cj(Z)
    n = Z * Zc
    rr = Z + Zc
    n2 = n * n
    return (n2, rr, n2 * (rr * rr - n))


def realq(b, A, B, P, R_, D):
    (n2P, rP, gP), (n2R, rR, gR), (n2A, rA, gA), (n2B, rB, gB) = [parts(Z) for Z in (P, R_, A, B)]
    o2 = b.omxt * b.omxt
    u1 = o2 * (gR * rP)
    Fh = b.opx * (b.x2 * (b.opt * b.opt) * (gP * rR) + u1)
    Gh = u1 + b.opx * (b.x2 * (b.t2 * b.t2)) * (n2P * rR - n2R * rP)
    B3 = B * B * B
    Dt = A * A * A - B3 if D is None else B3 * D
    Ac = cj(A)
    ti = Dt * (Gh * n2A - Ac * Ac * Fh)
    gBrA = b.x2 * (gB * rA)
    th = b.opx * Gh * (gA * rB + gBrA) - Fh * (b.opx * (n2A * rB) + gBrA - b.opx * (n2B * rA))
    return (rP, rR, rA, rB, Fh, Gh, ti, th)


def realtest(b, I, r12, r13, r23, a, c, sds, j, dd, E, gE):
    if r12[1] is None or r13[1] is None or r23[1] is None:
        return None
    try:
        Q = ratios(b, I, r12, r13, r23, a, c, sds, j)
    except Fail:
        return None
    o = reduce(Q if dd is None else Q + (dd,), E, gE)
    if o is None:
        return None
    q = realq(b, *[v[3] for v in o[:4]], o[4][3] if dd is not None else None)
    rP, rR, rA, rB, Fh, Gh, ti, th = q
    dat = [v[:3] for v in o]
    if not (lo_ok(rP) and lo_ok(rR)):
        return None
    if imgt(ti):
        return (6, dat)
    if lo_ok(rA) and lo_ok(rB) and lo_ok(th):
        if lo_ok(Fh):
            return (7, dat, 0)
        if lo_ok(Gh):
            return (7, dat, 1)
    return None


def kaneg(al, S3, X):
    if al is None:
        return False
    aS = al * S3 if S3 is not None else al
    omf = C1 - aS
    dl = omf * omf - C1
    n8 = norm(cst(8 << SC) + X)
    nx = norm(X)
    nd = norm(dl)
    nf = norm(al)
    if not (n8.ok and nx.ok and nd.ok and nf.ok) or 8 * hi(nf) > ONE:
        return False
    l = hi(n8) ** 2 + 16 * hi(nx) * hi(nd)
    r = 64 * ONE * ONE
    return l < r


def disc(q, sU):
    if not q.ok:
        return None
    cq = c0(q)
    if abs(cq.imag) <= 1e-12:
        return None
    a, r = (round(cq.real * (1 << SEED)), round(cq.imag * (1 << SEED)))
    if r == 0:
        return None
    nd = norm(q - cst(a << SH, r << SH))
    if not nd.ok:
        return None
    rhs = abs(r) << SH
    return (sU, (a, r)) if hi(nd) < rhs else None


def imm(omf, M_, E, gE):
    u0 = c0(omf)
    if abs(u0) < 1e-12:
        return None
    z = 1.0 / u0
    sU = (round(z.real * (1 << SEED)), round(z.imag * (1 << SEED)))
    iU = ginv(omf, sU)
    if not iU.ok:
        return None
    d = disc(M_ * iU, sU)
    if d:
        return (10, d)
    A = elimA([coefs(M_)], gE)
    if A is not None:
        d = disc((M_ + poly(A[0]) * E) * iU, sU)
        if d:
            return (11, d, A[0])
    return None


class Leaf6(Leaf):

    def __init__(L, b, J, sds, kap=None, first=True, ka=True, only=None, real=False, dd=None):
        if not (real and kap is not None):
            return Leaf.__init__(L, b, J, sds, kap, first, ka, only, real, dd)
        L.b, L.sds, L.codes, L.E, L.diag, L.xmc, L.s0 = (b, sds, {}, {}, [], {}, lo_max(b.S0))
        s0 = L.s0
        T23 = b.omxt * (b.x2 * J[0][9] * J[0][4] - one(J[0][7])) if J[0][4] is None or all((I[4] is J[0][4] for I in J)) else None
        R23 = rootz(T23, sds, ('T23', 0)) if T23 is not None else None
        for j, I in enumerate(J):
            if only and j != only[0]:
                L.diag.append(None)
                continue
            W, W2, W3, S, S2, S3, g, g2, g3, ff, al, be = I
            fW = ff * W2
            T12 = b.opx * (b.x2 * S2 + W2)
            T13 = b.opt * (one(g2) + fW)
            if R23 is None:
                T23_ = b.omxt * (b.x2 * ff * S2 - one(g2))
                r23 = rootz(T23_, sds, ('T23', j))
            else:
                r23, T23_ = (R23, T23)
            r12, r13 = (rootz(T12, sds, ('T12', j)), rootz(T13, sds, ('T13', j)))
            Z12, Z13, Z23 = (r12[0], r13[0], r23[0])
            L.diag.append((T12, T13, T23_, W3 if j == 0 else W2))
            Wz = W * Z23
            P_ = S * (b.x4 * S2 - W2) * Z13
            Rr = b.xt3 * g * (one(g2) - b.t2 * fW) * Z12
            tz = b.t3 * Z12
            E1 = Wz * P_
            E2 = Wz * Rr
            E3 = tz * Z13 * ((one(g2) - b.x4 * b.t2 * (ff * S2)) * S * g)
            nk = None
            for s13 in (1, -1):
                for s23 in (1, -1):
                    if only and (j, s13, s23) != only:
                        continue
                    E = {(1, 1): lambda: E1 - E2 + E3, (1, -1): lambda: E1 - E2 - E3, (-1, 1): lambda: -E1 - E2 - E3, (-1, -1): lambda: -E1 - E2 + E3}[s13, s23]()
                    c = nonzero(E)
                    L.E[j, s13, s23] = E
                    if c is None and s0 > 0:
                        if nk is None:
                            zz = Z13 * Z23
                            x3S = b.x3 * S3
                            Wz3 = W3 * Z23
                            NA = b.opx * zz * (x3S * W3)
                            tg = tz * g3
                            NB = tg * (b.x2opt * Wz3)
                            NC = tg * (b.omxt * (x3S * Z13))
                            KA = b.xopx * zz * b.x2 * be
                            KB = tz * (b.opt * Z23) * b.x2 * al
                            KC = tz * (b.xomxt * Z13) * b.x2 * al
                            C_ = (S2 * g2 if S2 is not None else g2 if g2 is not None else C1) + b.mu2 * W2 * g2 + b.m3h * fW * S2
                            nk = 1
                            if al is not None:
                                NA, NB, NC = (NA * al, NB * al, NC * al)
                        N = {(1, 1): lambda: NA - NB - NC, (1, -1): lambda: NA - NB + NC, (-1, 1): lambda: -NA - NB + NC, (-1, -1): lambda: -NA - NB - NC}[s13, s23]()
                        K = {(1, 1): lambda: KB + KC - KA, (1, -1): lambda: KB - KC - KA, (-1, 1): lambda: KB - KC + KA, (-1, -1): lambda: KB + KC + KA}[s13, s23]()
                        r = krtest(C_, K, N, s0)
                        gE = None
                        if r:
                            c = (2, r)
                        else:
                            gE = coefs(E)
                            A = elimA([coefs(f) for f in (C_, K, N)], gE)
                            if A is not None:
                                C2, K2, N2 = [f + poly(a) * E for f, a in zip((C_, K, N), A)]
                                r = krtest(C2, K2, N2, s0)
                                c = (3, r, A) if r else None
                        if c is None and ka and (r12[1] is not None) and (r13[1] is not None) and (r23[1] is not None):
                            try:
                                X, M = L.xm(I, j, r12, r13, r23, s13, s23, kap)
                            except Fail:
                                X = None
                            if X is not None:
                                _, _, _, _, M1, M2, M3, omf = L.xmc[j]
                                r = katest(X, M, b.S0)
                                if r:
                                    c = (4, r)
                                elif kaneg(al, S3, X):
                                    c = (8, None)
                                else:
                                    M_ = {(1, 1): lambda: M1 - M2 - M3, (1, -1): lambda: M1 - M2 + M3, (-1, 1): lambda: M1 + M2 - M3, (-1, -1): lambda: M1 + M2 + M3}[s13, s23]()
                                    c = imm(omf, M_, E, gE)
                                    if c is None:
                                        A = elimA([coefs(X), coefs(M)], gE)
                                        if A is not None:
                                            X_, Me = (X + poly(A[0]) * E, M + poly(A[1]) * E)
                                            r = katest(X_, Me, b.S0)
                                            if r:
                                                c = (5, r, A)
                                            elif kaneg(al, S3, X_):
                                                c = (9, A[0])
                    if c is None and RT:
                        c = realtest(b, I, r12, r13, r23, s13, s23, sds, j, dd, E, coefs(E))
                    L.codes[j, s13, s23] = c
                    if c is None and first:
                        L.fail = (j, s13, s23)
                        return
        L.fail = None if all((v is not None for v in L.codes.values())) else [k for k, v in L.codes.items() if v is None][0]


def certificate(ch, sg, bx, six, first=True, ka=True, only=None):
    sds = {}
    try:
        if ch == 'MS':
            kr_, ki, hk, t0, ht, cr, ci, h = bx
            V0 = cst(kr_, ki) + lin(0, math.isqrt(2 * hk * hk) + 1)
        else:
            a0, h0, t0, ht, cr, ci, h = bx
            V0 = cst(a0) + lin(0, h0)
        t = cst(t0) + lin(1, ht)
        r = math.isqrt(2 * h * h) + 1
        Z = cst(cr, ci) + lin(2, r)
        kap = None
        dd = None
        if ch == 'M':
            b = base(V0, t, sds)
            h2 = Z * Z
            iS = sinv(Z, sds, 'S')
            g = t * iS
            i3 = g * g * g
            V3 = C1 + b.m3h * (i3 - C1)
            dd = i3 - C1
            J = [(W, W2, V3, None, None, None, None, None, None, h2, None, i3) for W, W2 in cubes(V3, sds)]
        elif ch == 'F':
            b = base(V0, t, sds)
            g2 = Z * Z
            g3 = g2 * Z
            V3 = C1 + b.m3h * (g3 - C1)
            dd = g3 - C1
            J = [(W, W2, V3, None, None, None, Z, g2, g3, b.t2, None, None) for W, W2 in cubes(V3, sds)]
        elif ch == 'MS':
            s2 = Z * Z
            s3 = s2 * Z
            eps = V0 * s3
            b = base(eps, t, sds)
            V3 = C1 + b.q * (V0 - eps)
            ff = b.t2 * s2
            kap = V0
            J = [(W, W2, V3, None, None, None, None, None, None, ff, s3, None) for W, W2 in cubes(V3, sds)]
        else:
            ta2 = V0 * V0
            e = ta2 * V0
            b = base(e if sg > 0 else -e, t, sds)
            ff = b.t2 * ta2
            Z2 = Z * Z
            Z3 = Z2 * Z
            qs = b.q if sg > 0 else -b.q
            kap = C1 if sg > 0 else -C1
            if ch == 'S':
                V3 = Z3 + qs * (C1 - e * Z3)
                J = [(W, W2, V3, Z, Z2, Z3, None, None, None, ff, e, None) for W, W2 in cubes(V3, sds)]
            else:
                V3 = (Z3 - qs) * sinv(C1 - e * qs, sds, 'eq')
                J = [(Z, Z2, Z3, S, S2, V3, None, None, None, ff, e, None) for S, S2 in cubes(V3, sds)]
        L = (Leaf6 if six else Leaf)(b, J, sds, kap, first, ka, only, ch != 'MS', dd)
        L.NU = V3
        return L
    except Fail as e:
        return e


AT = {i: LY.s * LY.idx(m) + SC - SEED for i, m in enumerate(MON)}
Z = (0, 0)


def t_int(v):
    return '(.ofNat (nat_lit %d))' % v if v >= 0 else '(.negSucc (nat_lit %d))' % (-v - 1)


def t_nat(v):
    return '(nat_lit %d)' % v


def t_pair(p):
    return '(%s, %s)' % (t_int(p[0]), t_int(p[1]))


def t_start(n0):
    return (round(n0[0] * 2 ** (SC - SEED) / 243), round(n0[1] * 2 ** (SC - SEED) / 243))


def t_poly(A):
    return '[' + ', '.join(('(%s, %s, %s)' % (t_nat(AT[i]), t_int(p[0]), t_int(p[1])) for p, i in zip(A, LOW) if p != (0, 0))) + ']'


def t_code(c):
    k = c[0]
    if k == 0:
        return '.nz'
    if k in (1, 2, 4):
        return '(.%s %s)' % ({1: 'nzs', 2: 'kr', 4: 'ka'}[k], t_pair(c[1]))
    return '(.%s %s %s)' % ({3: 'kre', 5: 'kae'}[k], t_pair(c[1]), ' '.join((t_poly(a) for a in c[2])))


def t_elim(v):
    return '⟨%s, [%s], %s⟩' % (t_poly(v[0]), ', '.join(('[%s]' % ', '.join((t_pair(p) for p in row)) for row in v[1])), t_nat(v[2]))


def t_code4(c):
    if c[0] < 6:
        return '(.b %s)' % t_code(c)
    e = [t_elim(v) for v in c[1]]
    if c[0] == 6:
        return '(.ti %s %s)' % (' '.join(e[:4]), '(some %s)' % e[4] if len(e) > 4 else 'none')
    return '(.th %s %s)' % (' '.join(e[:4]), 'true' if c[2] else 'false')


def t_code6(c):
    if c[0] == 8:
        return '.kaneg'
    if c[0] == 9:
        return '(.kaneg_e %s)' % t_poly(c[1])
    if c[0] == 10:
        return '(.imm %s %s)' % (t_pair(c[1][0]), t_pair(c[1][1]))
    if c[0] == 11:
        return '(.imm_e %s %s %s)' % (t_pair(c[1][0]), t_pair(c[1][1]), t_poly(c[2]))
    return '(.b4 %s)' % t_code4(c)


def t_leaf(ch, bx, o, s, six):
    h = bx[-1]
    r = math.isqrt(2 * h * h) + 1

    def rd(nm, j):
        if (nm, j) in s:
            return '(.ser %s)' % t_pair(s[nm, j])
        if (nm, j, 'b') in s:
            return '(.ball %s)' % t_nat(s[nm, j, 'b'])
        return '(.ball (nat_lit 0))'
    cub = '(.ser %s %s)' % (t_pair(s['Y']), t_pair(t_start(s['Y']))) if 'Y' in s else '(.ball %s %s)' % (t_nat(s['Yb'][0]), t_nat(s['Yb'][1]))
    pp = ((1, 1), (1, -1), (-1, 1), (-1, -1))
    c3 = lambda j: (rd('T12', j), rd('T13', j), rd('T23', j) if ch == 'W' else '(.ball (nat_lit 0))', t_pair(s.get(('A0', j), Z)))
    if ch == 'MS':
        cl = ['⟨%s, %s, %s, %s, %s, %s, %s, %s⟩' % (*c3(j), *(t_code(o[j, a, c]) for a, c in pp)) for j in range(3)]
    else:
        cfn = t_code6 if six and ch in ('S', 'W') else t_code4
        cl = ['⟨⟨%s, %s, %s, %s, .nz, .nz, .nz, .nz⟩, %s, %s, %s, %s, %s, %s⟩' % (*c3(j), t_pair(s.get(('iW', j), Z)), t_pair(s.get(('iS', j), Z)), *(cfn(o[j, a, c]) for a, c in pp)) for j in range(3)]
    iS = s.get('S' if ch == 'M' else 'eq', Z)
    d = '⟨%s, %s, %s, %s, %s, %s, %s, %s,\n  %s,\n  %s,\n  %s⟩' % (t_pair(s['D']), t_pair(iS), cub, rd('T23', 0) if ch != 'W' else '(.ball (nat_lit 0))', t_nat(s['s0']), t_pair(s.get('opx', Z)), t_pair(s.get('xopx', Z)), t_pair(s.get('S0', Z)) + ('' if ch == 'MS' else ', ' + t_pair(s.get('x', Z))), *cl)
    if ch == 'MS':
        hk = bx[2]
        return '(.lf4 %s %s %s)' % (t_nat(math.isqrt(2 * hk * hk) + 1), t_nat(r), d)
    return '(.lf %s %s)' % (t_nat(r), d)


def text(ch, sign, box, six):
    """the Lean text of the leaf; six: the later form, with more tests on the charts S and W"""
    c = certificate(ch, sign, box, six)
    if isinstance(c, Fail) or c.fail is not None:
        raise ValueError('no certificate on this box')
    c.sds['s0'] = c.s0
    return t_leaf(ch, box, c.codes, c.sds, six)
