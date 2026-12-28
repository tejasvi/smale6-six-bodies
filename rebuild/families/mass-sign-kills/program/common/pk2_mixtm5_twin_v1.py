"""Polynomials with integer coefficients and a remainder (Taylor models), as in the Lean kit."""
import sys
from collections import namedtuple
from math import sumprod
from operator import itemgetter

sys.set_int_max_str_digits(0)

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
    return _memo(('oin', K.L), lambda: low1(K, nin(K)) << nsub(K.L.w, 1))

def oall(K):
    return _memo(('oall', K.L), lambda: low1(K, nsub(2 * nin(K), 1)) << nsub(K.L.w, 1))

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

class Slots:
    """The quick form of the products: a number v = sum of c_t * 2 ^ (w * pexp t) is taken apart into its coefficients c_t, two of them are multiplied
    coefficient by coefficient up to the degree D. The integers are the ones of the long products, which are kept for numbers of another shape."""

    def __init__(self, K):
        L = K.L
        ms = monos(L.D)
        self.OL = K.OL
        self.ok = L.w % 8 == 0 and K.S < L.w and layout_ok(L) and tuple(K.OL) == tuple(slots(L, d, 1) for d in range(L.D + 1))
        self.nb, self.off, self.one = L.w // 8, 1 << (L.w - 1), digit1(L)
        self.n = nin(K) * self.nb
        self.at = [(pexp(L, t) * self.nb, (pexp(L, t) + 1) * self.nb) for t in ms]
        self.zero = slots(L, L.D, 1) << (L.w - 1)
        self.deg = [0] * (L.D + 2)                              # first index of every degree: monos lists them by degree
        for i, t in enumerate(ms):
            self.deg[sum(t) + 1] = i + 1
        ix, pairs = {t: i for i, t in enumerate(ms)}, [([], []) for _ in ms]
        for i, t in enumerate(ms):
            for j, u in enumerate(ms):
                k = ix.get((t[0] + u[0], t[1] + u[1], t[2] + u[2]))
                if k is not None:
                    pairs[k][0].append(i)
                    pairs[k][1].append(j)
        self.pairs = [(itemgetter(*i), itemgetter(*j)) for i, j in pairs[1:]]
        self.list, self.few, self.some, self.met = pairs, {}, {}, set()
        o = sorted(range(len(ms)), key=lambda i: self.at[i])
        gap, w, p = [], [], 0                                    # empty slots between the coefficients, in the order of the places
        for i in o:
            if self.at[i][0] > p:
                w.append(len(ms) + len(gap))
                gap.append(bytes(self.at[i][0] - p))
            w.append(i)
            p = self.at[i][1]
        self.gap, self.order = gap + [bytes(self.n - p), b''], itemgetter(*w, len(ms) + len(gap), len(ms) + len(gap) + 1)
        self.seen = {}

    def join(self, c):
        """the number with the coefficients c"""
        n, f = self.nb, self.off
        return int.from_bytes(b''.join(self.order([(v + f).to_bytes(n, 'little') for v in c] + self.gap)), 'little') - self.zero

    def note(self, v, c):
        m = [abs(z) for z in c]
        N = [sum(m[i:j]) for i, j in zip(self.deg, self.deg[1:])]
        T = [sum(N[i:]) for i in range(len(N) + 1)]
        if len(self.seen) > 6000:
            self.seen.clear()
        r = self.seen[v] = (c, N, T, T[0]) if T[0] < self.off else None
        return r

    def parts(self, K, v):
        """coefficients, their absolute sums in one degree and from a degree on, and the whole sum; None if v has another shape"""
        r = self.seen.get(v, 0)
        if r == 0:
            r = None
            z = v + oin(K)
            if self.ok and z >= 0 and z.bit_length() <= 8 * self.n:
                b = z.to_bytes(self.n, 'little')
                c = [int.from_bytes(b[p:q], 'little') - self.off for p, q in self.at]
                r = self.note(v, c) if self.join(c) == v else None
            self.seen[v] = r
        return r

    def moved(self, i):
        """where the coefficients of the other factor go when it is multiplied by the monomial i: for every place of the product the index, or the 0 at the end"""
        r = self.few.get(i)
        if r is None:
            w = [len(self.list)] * len(self.list)
            for k, (a, b) in enumerate(self.list):
                for u, v in zip(a, b):
                    if u == i:
                        w[k] = v
            r = self.few[i] = itemgetter(*w)
        return r

    def times(self, x, y):
        """coefficients of the product up to the degree D; pairs with a zero are left out where this is cheap"""
        n = len(x)
        s, u = [i for i, v in enumerate(x) if v], [i for i, v in enumerate(y) if v]
        if len(u) < len(s):
            x, y, s = y, x, u
        if not s:
            return [0] * n
        if n > 1 and len(s) <= 12:
            z = y + [0]
            f = [self.moved(i)(z) for i in s]
            c = [x[i] for i in s]
            if len(s) == 1:
                return [c[0] * v for v in f[0]]
            if len(s) == 2:
                return [c[0] * v + c[1] * w for v, w in zip(*f)]
            return [sumprod(c, v) for v in zip(*f)]
        if n > 1 and 4 * len(s) <= 3 * n:
            k = tuple(s)
            p = self.some.get(k)
            if p is None and k in self.met:                      # the second time this set of terms comes: a list of its own
                if len(self.some) > 400:
                    self.some.clear()
                h = set(s)
                q = [[(i, j) for i, j in zip(a, b) if i in h] for a, b in self.list]
                p = self.some[k] = ([(m, *v[0]) for m, v in enumerate(q) if len(v) == 1],
                                    [(m, itemgetter(*[i for i, j in v]), itemgetter(*[j for i, j in v])) for m, v in enumerate(q) if len(v) > 1])
            if p is not None:
                r = [0] * n
                for m, i, j in p[0]:
                    r[m] = x[i] * y[j]
                for m, i, j in p[1]:
                    r[m] = sumprod(i(x), j(y))
                return r
            if len(self.met) > 100000:
                self.met.clear()
            self.met.add(k)
        return [x[0] * y[0]] + [sumprod(i(x), j(y)) for i, j in self.pairs]

_quick = {}

def quick(K):
    r = _quick.get((K.L, K.S))
    if r is None or (r.OL is not K.OL and r.OL != K.OL):
        r = _quick[(K.L, K.S)] = Slots(K)
    return r

def n1(K, x):
    p = quick(K).parts(K, x.v)
    return p[3] if p else absd(K, x) % digit1(K.L)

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
        q = quick(K)
        A, B, C, D = q.parts(K, a.v), q.parts(K, b.v), q.parts(K, c.v), q.parts(K, d.v)
        if A and B and C and D and (A[3] + B[3]) * (C[3] + D[3]) < q.off:
            return cmulQ(K, q, x, y, A, B, C, D)
        k1 = keep(K, c.v * (a.v + b.v))
        na, nb, nc, nd = n1(K, a), n1(K, b), n1(K, c), n1(K, d)
        ere = ceilS(K, na * c.e + nc * a.e + nb * d.e + nd * b.e + a.e * c.e + b.e * d.e + hiB(K, a, c) + hiB(K, b, d)) + 2 * nmon(K.L.D)
        eim = ceilS(K, na * d.e + nd * a.e + nb * c.e + nc * b.e + a.e * d.e + b.e * c.e + hiB(K, a, d) + hiB(K, b, c)) + 2 * nmon(K.L.D)
        return (mkTM(K, k1 - keep(K, b.v * (c.v + d.v)), ere), mkTM(K, k1 + keep(K, a.v * (d.v - c.v)), eim))
    E = ceilS(K, (mag1(K, a) + mag1(K, b)) * (mag1(K, c) + mag1(K, d)))
    return (pfail(E), pfail(E))

def hiQ(D, x, y):
    return sumprod(x[1][1:], y[2][D:0:-1]) if D else 0

def cmulQ(K, q, x, y, A, B, C, D):
    """cmulC coefficient by coefficient"""
    a, b, c, d = x[0], x[1], y[0], y[1]
    n, S = K.L.D, K.S
    k1 = [z >> S for z in q.times(C[0], [u + v for u, v in zip(A[0], B[0])])]
    k2 = [z >> S for z in q.times(B[0], [u + v for u, v in zip(C[0], D[0])])]
    k3 = [z >> S for z in q.times(A[0], [v - u for u, v in zip(C[0], D[0])])]
    na, nb, nc, nd = A[3], B[3], C[3], D[3]
    ere = ceilS(K, na * c.e + nc * a.e + nb * d.e + nd * b.e + a.e * c.e + b.e * d.e + hiQ(n, A, C) + hiQ(n, B, D)) + 2 * nmon(n)
    eim = ceilS(K, na * d.e + nd * a.e + nb * c.e + nc * b.e + a.e * d.e + b.e * c.e + hiQ(n, A, D) + hiQ(n, B, C)) + 2 * nmon(n)
    out = []
    for r, e in (([u - v for u, v in zip(k1, k2)], ere), ([u + v for u, v in zip(k1, k3)], eim)):
        v = q.join(r)
        p = q.note(v, r)
        out.append(PM(v, e, p[3]) if p else mkTM(K, v, e))
    return tuple(out)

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
    W = K.L.w
    u = tonat(x.v + low1(K, nin(K)) * 2 ** nsub(W, 11)) & (ones(K) * nsub(2 ** nsub(W, 10), 1))
    return mkTM(K, u - ones(K) * 2 ** nsub(W, 11), 0)

def rowsOf(D):
    return [(b, c) for c in range(D + 1) for b in range(D - c + 1)]

def rowMask(w, ln):
    return nsub(2 ** (w * ln), 1)

def pcast(Ks, Kd, x):
    if Ks.L.w == Kd.L.w and Ks.S == Kd.S and guard(Kd.L, x.bd):
        D = min(Ks.L.D, Kd.L.D)
        z = tonat(x.v + oin(Ks))
        acc = 0
        for (b, c) in rowsOf(D):
            acc = acc + (((z >> (Ks.L.w * (Ks.L.w2 * b + Ks.L.w3 * c))) & rowMask(Ks.L.w, nsub(nsub(D, b), c) + 1))
                         << (Kd.L.w * (Kd.L.w2 * b + Kd.L.w3 * c)))
        v = acc - (onesD(Kd, D) << nsub(Kd.L.w, 1))
        e = x.e + nsub(n1(Ks, x), (absd(Ks, x) & maskD(Ks, Kd.L.D)) % digit1(Ks.L))
        return PM(v, e, x.bd)
    return pfail(mag1(Ks, x))

def ccast(Ks, Kd, x):
    return (pcast(Ks, Kd, x[0]), pcast(Ks, Kd, x[1]))

def csan(K, x):
    return (psan(K, x[0]), psan(K, x[1]))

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
    p = quick(K).parts(K, x.v)
    if p:
        return dict(zip(monos(K.L.D), p[0]))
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

def c0(K, x):
    return (tonat(x.v + oin(K)) % (2 ** K.L.w)) - 2 ** nsub(K.L.w, 1)

def posT(K, x):
    return (n1(K, x) + x.e) < 2 * c0(K, x)

def negT(K, x):
    return (n1(K, x) + x.e) < -2 * c0(K, x)

def rePos(K, z):
    return posT(K, z[0])

def reNeg(K, z):
    return negT(K, z[0])

def imPos(K, z):
    return posT(K, z[1])

def imNeg(K, z):
    return negT(K, z[1])

def pcstD(K, k, e):
    if e <= K.S:
        return pconst(K, k * 2 ** (K.S - e))

    q_ = int(k * 2 ** K.S / 2 ** e)
    r = pconst(K, q_)
    return PM(r.v, r.e + 1, r.bd)

def ccstD(K, kr, ki, e):
    return (pcstD(K, kr, e), pcstD(K, ki, e))

def cnj(x):
    return (x[0], pneg(x[1]))
