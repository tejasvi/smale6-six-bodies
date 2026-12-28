import itertools
from gmpy2 import mpz

def monos(n, d):
    out = [a for k in range(d + 1) for a in itertools.product(range(k + 1), repeat=n) if sum(a) == k]
    out.sort(key=lambda a: (sum(a), tuple((-x for x in a))))
    return out

def cdiv(z, k):
    return z + (1 << k) - 1 >> k

class Lay:

    def __init__(self, n, d, SC, s, badbits=10):
        self.n, self.d, self.SC, self.s = (n, d, SC, s)
        self.D = 2 * d + 1
        self.PLACE = {}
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

    def idx(self, a):
        v = self.PLACE.get(a)
        if v is None:
            v = self.PLACE[a] = sum((x * self.D ** i for i, x in enumerate(a)))
        return v

    def pack(self, coefs):
        return sum((c << self.s * self.idx(a) for a, c in coefs.items()))

    def unpack(self, P):
        out = {}
        for a in self.K:
            j = self.idx(a)
            dgt = P + self.BIASKF >> self.s * j & self.MS
            out[a] = dgt - self.HALF
        return out

def absdig(q, s1, ones, bias):
    f = q >> s1 & ones
    nn = ones - f
    return (q ^ bias - nn) + nn

def cm_cst(ly, a, b):
    return (a, b, abs(a) + abs(b), 0)

def cm_bvar(ly, i):
    return (ly.ONE << ly.s * ly.D ** i, 0, ly.ONE, 0)

def cm_add(x, y):
    return (x[0] + y[0], x[1] + y[1], x[2] + y[2], x[3] + y[3])

def cm_sub(x, y):
    return (x[0] - y[0], x[1] - y[1], x[2] + y[2], x[3] + y[3])

def cm_neg(x):
    return (-x[0], -x[1], x[2], x[3])

def cm_smul(k, x):
    return (k * x[0], k * x[1], abs(k) * x[2], abs(k) * x[3])

def cm_adde(x, r):
    return (x[0], x[1], x[2], x[3] + r)

def part(ly, x):
    if not hasattr(ly, 'mp'):
        ly.mp = tuple(mpz(v) for v in (ly.BIASF, ly.ONESF, ly.HIGH, ly.KEEPALL, ly.KEEPF, ly.BIASK, ly.MS))
    BIASF, ONESF, HIGH, KEEPALL, KEEPF, BIASK, MS = ly.mp
    q = x + BIASF
    if q < 0:
        q = mpz(0)
    f = q >> ly.s - 1 & ONESF
    nn = ONESF - f
    A = (q ^ BIASF - nn) + nn
    return (int((q >> ly.SC & KEEPF) - BIASK), int((A & KEEPALL) % MS), int((A & HIGH) % MS))

def cm_mul(ly, a, b):
    ar, ai, La, ea = a
    br, bi, Lb, eb = b
    ok = (La + 1) * (Lb + 1) < ly.HALF
    ar, ai, br, bi = (mpz(ar), mpz(ai), mpz(br), mpz(bi))
    k1 = br * (ar + ai)
    k2 = ar * (bi - br)
    k3 = ai * (br + bi)
    Pr, ksr, dr = part(ly, k1 - k3)
    Pi, ksi, di = part(ly, k1 + k2)
    T = ea * (Lb + eb) + eb * La
    L = cdiv(ksr + ksi, ly.SC) + 2 * ly.NK
    e = cdiv(dr + di + T, ly.SC) + 2 * ly.NK
    return ((Pr, Pi, L, e), ok)

def cm_hi(x):
    return x[2] + x[3]

def cm_norm(ly, x):
    ok = x[2] < ly.HALF
    Ls = 0
    for P in (x[0], x[1]):
        q = P + ly.BIASKF
        if q < 0:
            q = 0
        Ls += absdig(q, ly.s - 1, ly.ONESK, ly.BIASKF) % ly.MS
    return ((x[0], x[1], Ls, x[3]), ok)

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
    return ((re, im, Ls, 0), ok)

def cm_rcp(ly, a, r):
    pr, okm = cm_mul(ly, a, r)
    sres, okn = cm_norm(ly, cm_sub(cm_cst(ly, ly.ONE, 0), pr))
    sig = cm_hi(sres)
    ok = okm and okn and (sig < ly.ONE) and (r[3] == 0)
    den = ly.ONE - sig if sig < ly.ONE else 0
    e = (r[2] * sig + den - 1) // den if den > 0 else 0
    return ((r[0], r[1], r[2], e), ok)

def eval_prog(ly, prog, fins, pins, seeds):
    res = []
    ok = True
    for t in prog:
        op = t[0]
        if op == 'bv':
            v = cm_bvar(ly, t[1])
        elif op == 'fv':
            v = fins[t[1]]
        elif op == 'pv':
            v = pins[t[1]]
        elif op == 'cst':
            v = cm_cst(ly, t[1], t[2])
        elif op == 'add':
            v = cm_add(res[t[1] - 1], res[t[2] - 1])
        elif op == 'sub':
            v = cm_sub(res[t[1] - 1], res[t[2] - 1])
        elif op == 'neg':
            v = cm_neg(res[t[1] - 1])
        elif op == 'mul':
            v, o = cm_mul(ly, res[t[1] - 1], res[t[2] - 1])
            ok = ok and o
        elif op == 'smul':
            v = cm_smul(t[1], res[t[2] - 1])
        elif op == 'rcp':
            v, o = cm_rcp(ly, res[t[1] - 1], seeds[t[2]])
            ok = ok and o
        elif op == 'norm':
            v, o = cm_norm(ly, res[t[1] - 1])
            ok = ok and o
        else:
            raise ValueError(op)
        res.insert(0, v)
    return (res, ok)

def node_at(res, k):
    return res[len(res) - 1 - k]

def tube_check(ly, Fprog, Fout, Jprog, Jout, cen, rad, Y, pins, seeds):
    n = len(cen)
    resF, okF = eval_prog(ly, Fprog, cen, pins, seeds)
    Fc = [node_at(resF, k) for k in Fout]
    ok = okF
    rho = []
    for i in range(n):
        acc = cm_cst(ly, 0, 0)
        for j in range(n):
            t, o = cm_mul(ly, cm_cst(ly, *Y[i][j]), Fc[j])
            ok = ok and o
            acc = cm_add(acc, t)
        acc, o = cm_norm(ly, acc)
        ok = ok and o
        rho.append(cm_hi(acc))
    tube = [cm_adde(c, r) for c, r in zip(cen, rad)]
    resJ, okJ = eval_prog(ly, Jprog, tube, pins, seeds)
    ok = ok and okJ
    Jt = [[node_at(resJ, k) for k in row] for row in Jout]
    B = []
    for i in range(n):
        row = []
        for j in range(n):
            acc = cm_cst(ly, ly.ONE, 0) if i == j else cm_cst(ly, 0, 0)
            for k in range(n):
                t, o = cm_mul(ly, cm_cst(ly, *Y[i][k]), Jt[k][j])
                ok = ok and o
                acc = cm_sub(acc, t)
            acc, o = cm_norm(ly, acc)
            ok = ok and o
            row.append(cm_hi(acc))
        B.append(row)
    for i in range(n):
        lhs = rho[i] * ly.ONE + sum((B[i][j] * rad[j] for j in range(n)))
        ok = ok and lhs < rad[i] * ly.ONE
    return (ok, rho, B)


import sys
import fast_mul
fast_mul.install(sys.modules[__name__])
