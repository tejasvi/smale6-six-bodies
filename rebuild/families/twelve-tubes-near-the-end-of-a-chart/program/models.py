"""models.py: polynomials with whole-number coefficients and a rest, computed exactly as the Lean checker does it.

A model (re, im, L, e) stands for a function on |t0|, |t1|, |t2| <= 1: a polynomial of total degree d with complex coefficients at the
scale 2^SC, and a rest of size at most e / 2^SC. re and im hold the coefficients packed into one whole number, s bits apart (slot
sum a_i D^i for the monomial t^a, D = 2 d + 1). L is at least the sum of the sizes of the coefficients. A product is computed on the packed
numbers; what lies above the degree d and every rounding goes into the rest. gmpy2 is used if it is there; it only makes the products faster."""
import itertools
from math import isqrt

try:
    from gmpy2 import mpz as big
except ImportError:
    big = int


def monos(n, d):
    out = [a for k in range(d + 1) for a in itertools.product(range(k + 1), repeat=n) if sum(a) == k]
    out.sort(key=lambda a: (sum(a), tuple(-x for x in a)))
    return out


def cdiv(z, k):
    """z / 2^k rounded up, z >= 0"""
    return (z + (1 << k) - 1) >> k


class Lay:
    """the layout: n variables, degree d, scale 2^SC, s bits a slot"""

    def __init__(self, n, d, SC, s, badbits=10):
        self.n, self.d, self.SC, self.s = n, d, SC, s
        self.D = 2 * d + 1
        self.K = monos(n, d)
        self.NK = len(self.K)
        self.kept = sorted(self.idx(a) for a in self.K)
        self.NKpos = max(self.kept) + 1
        self.NFpos = self.D ** n
        ms = (1 << s) - 1
        self.MS = ms
        self.HALF = 1 << (s - 1)
        self.ONE = 1 << SC
        self.ONESF = big(sum(1 << (s * j) for j in range(self.NFpos)))
        self.BIASF = self.ONESF << (s - 1)
        self.ONESK = big(sum(1 << (s * j) for j in range(self.NKpos)))
        self.BIASKF = self.ONESK << (s - 1)
        kset = set(self.kept)
        self.KEEPF = big(sum(((1 << (s - SC)) - 1) << (s * j) for j in self.kept))
        self.BIASK = big(sum(1 << (s - 1 - SC + s * j) for j in self.kept))
        self.KEEPALL = big(sum(ms << (s * j) for j in self.kept))
        self.HIGH = self.ONESF * ms - self.KEEPALL
        top = ms ^ ((1 << (s - badbits)) - 1)
        self.BAD = big(sum((top if j in kset else ms) << (s * j) for j in range(self.NKpos)))
        self.TOPK = s * self.NKpos
        self.memo = {}

    def idx(self, a):
        return sum(x * self.D ** i for i, x in enumerate(a))

    def pack(self, coefs):
        return big(sum(c << (self.s * self.idx(a)) for a, c in coefs.items()))

    def unpack(self, P):
        out = {}
        for a in self.K:
            out[a] = int((((P + self.BIASKF) >> (self.s * self.idx(a))) & self.MS) - self.HALF)
        return out


def absdig(q, s1, ones, bias):
    f = (q >> s1) & ones
    nn = ones - f
    return (q ^ (bias - nn)) + nn


def cst(a, b):
    return (big(a), big(b), abs(a) + abs(b), 0)


def add(x, y):
    return (x[0] + y[0], x[1] + y[1], x[2] + y[2], x[3] + y[3])


def sub(x, y):
    return (x[0] - y[0], x[1] - y[1], x[2] + y[2], x[3] + y[3])


def neg(x):
    return (-x[0], -x[1], x[2], x[3])


def smul(k, x):
    return (k * x[0], k * x[1], abs(k) * x[2], abs(k) * x[3])


def widen(x, r):
    return (x[0], x[1], x[2], x[3] + r)


def _part(ly, x):
    q = x + ly.BIASF
    if q < 0:
        q = big(0)
    A = absdig(q, ly.s - 1, ly.ONESF, ly.BIASF)
    drop = int((A & ly.HIGH) % ly.MS)
    ks = int((A & ly.KEEPALL) % ly.MS)
    return ((q >> ly.SC) & ly.KEEPF) - ly.BIASK, ks, drop


def mul(ly, a, b):
    """(product, does the size guard hold)"""
    ar, ai, La, ea = a
    br, bi, Lb, eb = b
    key = (ar, ai, br, bi)
    hit = ly.memo.get(key)          # the same two polynomials with other rests: only the rest is new
    if hit is None:
        k1 = br * (ar + ai)
        k2 = ar * (bi - br)
        k3 = ai * (br + bi)
        Pr, ksr, dr = _part(ly, k1 - k3)
        Pi, ksi, di = _part(ly, k1 + k2)
        hit = ly.memo[key] = (Pr, Pi, cdiv(ksr + ksi, ly.SC) + 2 * ly.NK, dr + di)
    T = ea * (Lb + eb) + eb * La
    return (hit[0], hit[1], hit[2], cdiv(hit[3] + T, ly.SC) + 2 * ly.NK), (La + 1) * (Lb + 1) < ly.HALF


def norm(ly, x):
    """L computed anew from the coefficients"""
    Ls = 0
    for P in (x[0], x[1]):
        q = P + ly.BIASKF
        if q < 0:
            q = big(0)
        Ls += int(absdig(q, ly.s - 1, ly.ONESK, ly.BIASKF) % ly.MS)
    return (x[0], x[1], Ls, x[3]), x[2] < ly.HALF


def data(ly, re, im):
    """a polynomial given by its packed coefficients: checks the slots and computes L"""
    ok = True
    Ls = 0
    for P in (re, im):
        q = P + ly.BIASKF
        ok = ok and q >= 0 and (q >> ly.TOPK) == 0
        if q < 0:
            q = big(0)
        A = absdig(q, ly.s - 1, ly.ONESK, ly.BIASKF)
        ok = ok and (A & ly.BAD) == 0
        Ls += int(A % ly.MS)
    return (re, im, Ls, 0), ok


def run(ly, prog, unknowns, pins):
    """the list of all nodes of a program (rows.py), and whether every size guard holds"""
    res, ok = [], True
    for t in prog:
        op = t[0]
        if op == 'fv':
            v = unknowns[t[1]]
        elif op == 'pv':
            v = pins[t[1]]
        elif op == 'cst':
            v = cst(t[1], t[2])
        elif op == 'add':
            v = add(res[-t[1]], res[-t[2]])
        elif op == 'sub':
            v = sub(res[-t[1]], res[-t[2]])
        elif op == 'neg':
            v = neg(res[-t[1]])
        elif op == 'mul':
            v, o = mul(ly, res[-t[1]], res[-t[2]])
            ok = ok and o
        elif op == 'smul':
            v = smul(t[1], res[-t[2]])
        else:
            raise ValueError(op)
        res.append(v)
    return res, ok


# ---------------- bounds of a model over the box
def mid(ly, P):
    """the constant coefficient"""
    return int(((P + ly.HALF) % (1 << ly.s)) - ly.HALF)


def l1(ly, P):
    q = P + ly.BIASKF
    if q < 0:
        q = big(0)
    return int(absdig(q, ly.s - 1, ly.ONESK, ly.BIASKF) % ly.MS)


def high(ly, x):
    return l1(ly, x[0]) + l1(ly, x[1]) + x[3]


def _rest(ly, x):
    r0, i0 = abs(mid(ly, x[0])), abs(mid(ly, x[1]))
    return r0, i0, max(l1(ly, x[0]) + l1(ly, x[1]) - (r0 + i0), 0) + x[3]


def low_ok(ly, x, l):
    r0, i0, R = _rest(ly, x)
    t = l + R
    return x[2] < ly.HALF and t * t <= r0 * r0 + i0 * i0


def low(ly, x):
    """the largest certified lower bound of the size, 0 if there is none"""
    r0, i0, R = _rest(ly, x)
    if not x[2] < ly.HALF:
        return 0
    return max(isqrt(r0 * r0 + i0 * i0) - R, 0)
