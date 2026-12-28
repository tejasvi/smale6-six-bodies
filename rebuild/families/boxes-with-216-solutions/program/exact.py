"""The checker of a box in whole numbers, function for function as Lean's kernel runs it (PTMBoxV4_v1 and the files below it): packed polynomials of degree 8 with a rest at scale 2^60, the Krawczyk test, the tests that a solution is excluded, and the test that two classes are apart. Lib reads the straight-line programs of the equations out of the Lean files in data/library."""
import ctypes
import re
from c_code import library

def nsub(a, b):
    return a - b if a >= b else 0


def ndiv(a, b):
    return a // b if b != 0 else 0


def nmod(a, b):
    return a % b if b != 0 else a


def toN(a):
    return a if a > 0 else 0


def absDig(q, s1, ones, bias):
    f = (q >> s1) & ones
    n = nsub(ones, f)
    return (q ^ nsub(bias, n)) + n


def cdivN(z, k):
    return (z + nsub(1 << k, 1)) >> k


class Lay:
    def __init__(self, n, d, SC, s):
        self.n, self.d, self.SC, self.s = n, d, SC, s
        D = 2 * d + 1
        kept = keptIdx(D, n, d, 1)
        self.kept = kept
        ms = 2 ** s - 1
        nkpos = max(kept) + 1
        self.NK = len(kept)
        self.NKpos = nkpos
        self.NFpos = D ** n
        self.VSH = [s * D ** i for i in range(n)]
        self.ONE = 2 ** SC
        self.HALF = 2 ** (s - 1)
        self.MS = ms
        self.TOPK = s * nkpos
        allp = list(range(self.NFpos))
        allK = list(range(nkpos))
        top = ms ^ (2 ** (s - 10) - 1)
        self.ONESF = slots(s, allp, 1)
        self.BIASF = slots(s, allp, 2 ** (s - 1))
        self.ONESK = slots(s, allK, 1)
        self.BIASKF = slots(s, allK, 2 ** (s - 1))
        self.KEEPF = slots(s, kept, 2 ** (s - SC) - 1)
        self.BIASK = slots(s, kept, 2 ** (s - 1 - SC))
        self.KEEPALL = slots(s, kept, ms)
        keptset = set(kept)
        self.HIGH = slots(s, [j for j in allp if j not in keptset], ms)
        self.BAD = slots(s, allK, ms) - slots(s, kept, ms - top)
        self.product = None
        if (n, d, SC, s) == (2, 8, 60, 184):             # the layout that product.c is written for
            self.product = library('product').product
            self.BYTES = 23 * nkpos
            self.out = [ctypes.create_string_buffer(self.BYTES), ctypes.create_string_buffer(self.BYTES), (ctypes.c_uint64 * 8)()]
            self.BIASOUT = slots(s, kept, 2 ** (s - 1))


def keptIdx(D, k, b, Dp):
    if k == 0:
        return [0]
    out = []
    for a in range(b + 1):
        for j in keptIdx(D, k - 1, b - a, Dp * D):
            out.append(j + a * Dp)
    return out


def slots(s, js, v):
    acc = 0
    for j in js:
        acc |= v << (s * j)
    return acc

ZERO = (0, 0, 0, 0)

def cst(a, b):
    return (a, b, abs(a) + abs(b), 0)


def bvar(ly, i):
    vs = ly.VSH[i] if i < len(ly.VSH) else 0
    return (ly.ONE << vs, 0, ly.ONE, 0)


def add(x, y):
    return (x[0] + y[0], x[1] + y[1], x[2] + y[2], x[3] + y[3])


def sub(x, y):
    return (x[0] - y[0], x[1] - y[1], x[2] + y[2], x[3] + y[3])


def neg(x):
    return (-x[0], -x[1], x[2], x[3])


def smul(k, x):
    return (k * x[0], k * x[1], abs(k) * x[2], abs(k) * x[3])


def adde(x, r):
    return (x[0], x[1], x[2], x[3] + r)


def hi(x):
    return x[2] + x[3]


def part(ly, x):
    q = toN(x + ly.BIASF)
    A = absDig(q, nsub(ly.s, 1), ly.ONESF, ly.BIASF)
    P = ((q >> ly.SC) & ly.KEEPF) - ly.BIASK
    return P, nmod(A & ly.KEEPALL, ly.MS), nmod(A & ly.HIGH, ly.MS)


def mul(ly, a, b):
    m = mul_c(ly, a, b)
    return (m, (a[2] + 1) * (b[2] + 1) < ly.HALF) if m else mul_long(ly, a, b)


def mul_c(ly, a, b):
    """the same whole numbers as mul_long from product.c; None where a number is too large for it"""
    if not ly.product:
        return None
    try:
        x = [(z + ly.BIASKF).to_bytes(ly.BYTES, 'little') for z in (a[0], a[1], b[0], b[1])]
    except OverflowError:
        return None
    re_, im_, w = ly.out
    if ly.product(*x, re_, im_, w):
        return None
    kept, cut = (w[k] + (w[k + 1] << 64) + (w[k + 2] << 128) + (w[k + 3] << 192) for k in (0, 4))
    T = a[3] * (b[2] + b[3]) + b[3] * a[2]
    return (int.from_bytes(re_.raw, 'little') - ly.BIASOUT, int.from_bytes(im_.raw, 'little') - ly.BIASOUT,
            cdivN(kept, ly.SC) + 2 * ly.NK, cdivN(cut + T, ly.SC) + 2 * ly.NK)


def mul_long(ly, a, b):
    k1 = b[0] * (a[0] + a[1])
    k2 = a[0] * (b[1] - b[0])
    k3 = a[1] * (b[0] + b[1])
    prP, prks, prdrop = part(ly, k1 - k3)
    piP, piks, pidrop = part(ly, k1 + k2)
    T = a[3] * (b[2] + b[3]) + b[3] * a[2]
    nk2 = ly.NK + ly.NK
    m = (prP, piP, cdivN(prks + piks, ly.SC) + nk2, cdivN(prdrop + pidrop + T, ly.SC) + nk2)
    return m, (a[2] + 1) * (b[2] + 1) < ly.HALF


def l1N(ly, P):
    return nmod(absDig(toN(P + ly.BIASKF), nsub(ly.s, 1), ly.ONESK, ly.BIASKF), ly.MS)


def norm(ly, x):
    return (x[0], x[1], l1N(ly, x[0]) + l1N(ly, x[1]), x[3]), x[2] < ly.HALF


def mkOk1(ly, P):
    qi = P + ly.BIASKF
    q = toN(qi)
    return (0 <= qi) and ((q >> ly.TOPK) == 0) and ((absDig(q, nsub(ly.s, 1), ly.ONESK, ly.BIASKF) & ly.BAD) == 0)


def mk(ly, re_, im_):
    return (re_, im_, l1N(ly, re_) + l1N(ly, im_), 0), (mkOk1(ly, re_) and mkOk1(ly, im_))


def rcp(ly, a, r):
    pm, g1 = mul(ly, a, r)
    sn, g2 = norm(ly, sub(cst(ly.ONE, 0), pm))
    sig = hi(sn)
    den = nsub(ly.ONE, sig)
    e = ndiv(nsub(r[2] * sig + den, 1), den)
    return (r[0], r[1], r[2], e), (g1 and g2 and (sig < ly.ONE) and (r[3] == 0))


def evalP(ly, prog, fins, pins, seeds):
    res = []
    ok = True

    def getB(x):
        i = len(res) - 1 - (x - 1 if x >= 1 else 0)
        return res[i] if 0 <= i < len(res) else ZERO

    for nd in prog:
        t = nd[0]
        if t == 'bv':
            res.append(bvar(ly, nd[1]))
        elif t == 'fv':
            res.append(fins[nd[1]] if nd[1] < len(fins) else ZERO)
        elif t == 'pv':
            res.append(pins[nd[1]] if nd[1] < len(pins) else ZERO)
        elif t == 'cst':
            res.append(cst(nd[1], nd[2]))
        elif t == 'add':
            res.append(add(getB(nd[1]), getB(nd[2])))
        elif t == 'sub':
            res.append(sub(getB(nd[1]), getB(nd[2])))
        elif t == 'neg':
            res.append(neg(getB(nd[1])))
        elif t == 'mul':
            m, g = mul(ly, getB(nd[1]), getB(nd[2]))
            res.append(m)
            ok = ok and g
        elif t == 'smul':
            res.append(smul(nd[1], getB(nd[2])))
        elif t == 'rcp':
            sd = seeds[nd[2]] if nd[2] < len(seeds) else ZERO
            m, g = rcp(ly, getB(nd[1]), sd)
            res.append(m)
            ok = ok and g
        elif t == 'norm':
            m, g = norm(ly, getB(nd[1]))
            res.append(m)
            ok = ok and g
        else:
            raise ValueError(nd)
    return res, ok


def nodeAt(res, k):
    # newest-first index nsub(nsub(len,1),k) -> oldest-first index
    L = len(res)
    i_new = nsub(nsub(L, 1), k)
    i = L - 1 - i_new
    return res[i] if 0 <= i < L else ZERO


def mkAll(ly, ds):
    out = []
    ok = True
    for (a, b) in ds:
        m, g = mk(ly, a, b)
        out.append(m)
        ok = ok and g
    return out, ok


def dotM(ly, row, v):
    acc = ZERO
    ok = True
    for p, q in zip(row, v):
        m, g = mul(ly, p, q)
        acc = add(acc, m)
        ok = ok and g
    return acc, ok


def rowCheck(ly, Fc, Jt, rad, Yi, i):
    yf, g1 = dotM(ly, Yi, Fc)
    rn, g2 = norm(ly, yf)
    bsum = 0
    gb = True
    for j in range(len(rad)):
        col = [row[j] if j < len(row) else ZERO for row in Jt]
        dj, g3 = dotM(ly, Yi, col)
        base = cst(ly.ONE, 0) if i == j else ZERO
        mn, g4 = norm(ly, sub(base, dj))
        bsum += hi(mn) * rad[j]
        gb = gb and g3 and g4
    radi = rad[i] if i < len(rad) else 0
    return g1 and g2 and gb and (hi(rn) * ly.ONE + bsum < radi * ly.ONE)


def shapeOK(n, Fo, Jo, rad, YD):
    return (0 < n and len(Fo) == n and len(Jo) == n and len(rad) == n and len(YD) == n
            and all(len(r) == n for r in Jo) and all(len(r) == n for r in YD) and all(0 < r for r in rad))


def tubeCheck(ly, Fp, Fo, Jp, Jo, cenD, rad, YD, pins, seedD, diag=None):
    n = len(cenD)
    cen, gc = mkAll(ly, cenD)
    seeds, gs = mkAll(ly, seedD)
    Y = [mkAll(ly, r) for r in YD]
    rF, gF = evalP(ly, Fp, cen, pins, seeds)
    Fc = [nodeAt(rF, k) for k in Fo]
    fins = [adde(c, r) for c, r in zip(cen, rad)]
    rJ, gJ = evalP(ly, Jp, fins, pins, seeds)
    Jt = [[nodeAt(rJ, k) for k in row] for row in Jo]
    sh = shapeOK(n, Fo, Jo, rad, YD)
    gy = all(r[1] for r in Y)
    if not (sh and gc and gs and gy and gF and gJ):
        if diag is not None:
            diag.append(('tube_guards', sh, gc, gs, gy, gF, gJ))
        return False
    for i in range(n):
        Yi = Y[i][0] if i < len(Y) else []
        if not rowCheck(ly, Fc, Jt, rad, Yi, i):
            if diag is not None:
                diag.append(('row', i))
            return False
    return True


def conjR(x):
    return (x[0], -x[1], x[2], x[3])


def dig0(ly, P):
    return ((P + ly.HALF) % (1 << ly.s)) - ly.HALF


def hiV(ly, x):
    return l1N(ly, x[0]) + l1N(ly, x[1]) + x[3]


def loOk(ly, x, l):
    r0 = abs(dig0(ly, x[0]))
    i0 = abs(dig0(ly, x[1]))
    R = nsub(l1N(ly, x[0]) + l1N(ly, x[1]), r0 + i0) + x[3]
    t = l + R
    return (x[2] < ly.HALF) and (t * t <= r0 * r0 + i0 * i0)


def imGt(ly, x, T):
    i0 = abs(dig0(ly, x[1]))
    return (x[2] < ly.HALF) and (nsub(l1N(ly, x[1]), i0) + x[3] + T < i0)


def killTest(ly, dU, A1, M5, L0, Nm, k):
    test, lM5, lL0, lNum = k
    if test == 1:
        return loOk(ly, A1, 1) and imGt(ly, M5, 0)
    if test == 2:
        return loOk(ly, A1, 1) and loOk(ly, M5, lM5) and (dU <= 9 * lM5)
    if test == 3:
        p, g = mul(ly, Nm, conjR(L0))
        return g and imGt(ly, p, 0)
    if test == 4:
        return (Nm[2] < ly.HALF) and loOk(ly, L0, lL0) and (hiV(ly, Nm) < 9 * lL0)
    if test == 5:
        return (loOk(ly, A1, 1) and (0 < lL0) and loOk(ly, L0, lL0) and loOk(ly, M5, lM5) and loOk(ly, Nm, lNum)
                and (dU * hiV(ly, L0) <= lM5 * lNum))
    return False


def kget(lst, i):
    return lst[i] if i < len(lst) else 0


def killCheck(ly, dU, KP, KO, cenD, rad, pins, seedD, k):
    cen, gc = mkAll(ly, cenD)
    seeds, gs = mkAll(ly, seedD)
    fins = [adde(c, r) for c, r in zip(cen, rad)]
    r, gr = evalP(ly, KP, fins, pins, seeds)
    if not (len(KO) == 4 and len(rad) == len(cenD) and gc and gs and gr):
        return False
    return killTest(ly, dU, nodeAt(r, kget(KO, 0)), nodeAt(r, kget(KO, 1)), nodeAt(r, kget(KO, 2)),
                    nodeAt(r, kget(KO, 3)), k)


def loGt(ly, x, T):
    return loOk(ly, x, T + 1)


def disjCheck(ly, cens, rads, pairs):
    for (i, j, k) in pairs:
        ci = cens[i][k] if (i < len(cens) and k < len(cens[i])) else (0, 0)
        cj = cens[j][k] if (j < len(cens) and k < len(cens[j])) else (0, 0)
        a, ga = mk(ly, ci[0], ci[1])
        b, gb = mk(ly, cj[0], cj[1])
        ri = rads[i][k] if (i < len(rads) and k < len(rads[i])) else 0
        rj = rads[j][k] if (j < len(rads) and k < len(rads[j])) else 0
        if not (ga and gb and loGt(ly, sub(a, b), ri + rj)):
            return False
    return True


def reNegC(ly, x):
    r0 = abs(dig0(ly, x[0]))
    i0 = abs(dig0(ly, x[1]))
    rest = nsub(l1N(ly, x[0]) + l1N(ly, x[1]), r0 + i0)
    return (x[2] < ly.HALF) and (dig0(ly, x[0]) <= 0) and (rest + x[3] <= r0)


def killTestS(ly, A1, M5, L0, Nm):
    m, g1 = mul(ly, M5, Nm)
    p, g2 = mul(ly, m, conjR(L0))
    return loOk(ly, A1, 1) and g1 and g2 and reNegC(ly, p)


def killTestS2(ly, A1, M5, L0, Nm):
    return loOk(ly, L0, 1) and killTestS(ly, A1, M5, L0, Nm)


def killCheckS2(ly, KP, KO, cenD, rad, pins, seedD):
    cen, gc = mkAll(ly, cenD)
    seeds, gs = mkAll(ly, seedD)
    fins = [adde(c, r) for c, r in zip(cen, rad)]
    r, gr = evalP(ly, KP, fins, pins, seeds)
    if not (len(KO) == 4 and len(rad) == len(cenD) and gc and gs and gr):
        return False
    return killTestS2(ly, nodeAt(r, kget(KO, 0)), nodeAt(r, kget(KO, 1)), nodeAt(r, kget(KO, 2)),
                      nodeAt(r, kget(KO, 3)))


def imGtC(ly, x, T):
    r0 = abs(dig0(ly, x[0]))
    i0 = abs(dig0(ly, x[1]))
    rest = nsub(l1N(ly, x[0]) + l1N(ly, x[1]), r0 + i0)
    return (x[2] < ly.HALF) and (rest + x[3] + T < i0)


def killTestE(ly, Q):
    return imGtC(ly, Q, 0) or reNegC(ly, Q)


def killTestE2(ly, A1, B1, Q):
    return loOk(ly, A1, 1) and loOk(ly, B1, 1) and killTestE(ly, Q)


def killCheckE2(ly, KP, KO, cenD, rad, pins, seedD):
    cen, gc = mkAll(ly, cenD)
    seeds, gs = mkAll(ly, seedD)
    fins = [adde(c, r) for c, r in zip(cen, rad)]
    r, gr = evalP(ly, KP, fins, pins, seeds)
    outs = [nodeAt(r, k) for k in KO]
    ok = (len(KO) == 7) and (len(rad) == len(cenD)) and gc and gs and gr
    if not ok:
        return False
    g = lambda i: outs[i] if i < len(outs) else ZERO
    return killTestE2(ly, g(0), g(6), g(5))


def summOK(ly, s, c, r):
    m, _ = mk(ly, c[0], c[1])
    return (m[2] < ly.HALF) and (s[0] == dig0(ly, m[0])) and (s[1] == dig0(ly, m[1])) and \
        (nsub(nsub(m[2], abs(s[0])), abs(s[1])) + r <= s[2])


def classOK(ly, a):
    s0, s1, cen, rad = a
    c0 = cen[0] if len(cen) > 0 else (0, 0)
    c1 = cen[1] if len(cen) > 1 else (0, 0)
    r0 = rad[0] if len(rad) > 0 else 0
    r1 = rad[1] if len(rad) > 1 else 0
    return summOK(ly, s0, c0, r0) and summOK(ly, s1, c1, r1)


def sepS(a, b):
    dr = abs(a[0] - b[0])
    di = abs(a[1] - b[1])
    t = a[2] + b[2] + 1
    return t * t <= dr * dr + di * di


def pairOK(ly, a, b, k):
    if k == 0:
        return sepS(a[0], b[0])
    if k == 1:
        return sepS(a[1], b[1])
    if k == 2:
        return disjCheck(ly, [a[2], b[2]], [a[3], b[3]], [(0, 1, 0)])
    if k == 3:
        return disjCheck(ly, [a[2], b[2]], [a[3], b[3]], [(0, 1, 1)])
    return False


def walkI(ly, a, bs, ks):
    if len(bs) != len(ks):
        return False
    for b, k in zip(bs, ks):
        if not pairOK(ly, a, b, k):
            return False
    return True


def disjWalkP(ly, classes, kss):
    if len(classes) != len(kss):
        return False
    for i in range(len(classes)):
        if not walkI(ly, classes[i], classes[i + 1:], kss[i]):
            return False
    return True


def make_decoder(ly):
    s = ly.s
    D = 2 * ly.d + 1
    # in PTMBoxV4_v1: repU m = sum_{t<m} 2^(2944 t) with 2944 = 16 * 184 = (D - 1) * s; slot of digit t of class j is
    # j + 16 t, i.e. monomial z1^(j - t) z2^t (idx = a1 + D a2 = (j - t) + 17 t = j + 16 t).
    stepbits = (D - 1) * s

    def repU(m):
        return ((1 << (stepbits * m)) - 1) // ((1 << stepbits) - 1)

    def digsA(w, m, x, sh, acc):
        for _ in range(m):
            acc = acc + ((x % (1 << w)) << sh)
            x = x >> w
            sh = sh + stepbits
        return x, acc

    def clsA(e, k, j, x, U, B):
        for _ in range(k):
            w = x % 128
            x2, U2 = digsA(w, j + 1, x >> 7, s * j + e, U)
            B = B + (((1 << nsub(w, 1)) if True else 0) << (s * j + e)) * repU(j + 1)
            x, U = x2, U2
            j = j + 1
        return x, U, B

    def compR(x):
        rest, U, B = clsA((x >> 4) % 64, x % 16, 0, x >> 10, 0, 0)
        return U - B, rest

    def pairR(x):
        a, x = compR(x)
        b, x = compR(x)
        return (a, b), x

    def pairsR(n, x):
        out = []
        for _ in range(n):
            p, x = pairR(x)
            out.append(p)
        return out, x

    def rowsR(r, c, x):
        out = []
        for _ in range(r):
            p, x = pairsR(c, x)
            out.append(p)
        return out, x

    def natR(x):
        y = x >> 7
        L = x % 128
        return y % (1 << L), y >> L

    def natsR(n, x):
        out = []
        for _ in range(n):
            v, x = natR(x)
            out.append(v)
        return out, x

    def intR(x):
        v, rest = natR(x >> 1)
        return (v if x % 2 == 0 else -v - 1), rest

    def summR(x):
        a, x = intR(x)
        b, x = intR(x)
        c, x = natR(x)
        return (a, b, c), x

    def kindsR(k, x):
        out = []
        for _ in range(k):
            out.append(x % 4)
            x = x >> 2
        return out, x

    def ksR(n, x):
        # Nat.rec over n with k counting down: kss_i has length n-1-i
        out = []
        for i in range(n):
            k = n - 1 - i
            p, x = kindsR(k, x)
            out.append(p)
        return out, x

    def decT(r):
        x, rest = natsR(5, r >> 5)
        s0, rest = summR(rest)
        s1, rest = summR(rest)
        k0, rest = natR(rest)
        k1, rest = natR(rest)
        k2, rest = natR(rest)
        k3, rest = natR(rest)
        cen, rest = pairsR(5, rest)
        Y, rest = rowsR(5, 5, rest)
        ns, rest = natR(rest)
        sd, rest = pairsR(ns, rest)
        n7, rest = natR(rest)
        s7, rest = pairsR(n7, rest)
        return {'chart': r % 8, 'kind': (r // 8) % 4, 'rad': x, 's0': s0, 's1': s1, 'kd': (k0, k1, k2, k3),
                'cen': cen, 'Y': Y, 'seed': sd, 'sd7': s7}

    def decU(r):
        a, rest = natsR(1, r)
        c, rest = pairsR(1, rest)
        y, rest = rowsR(1, 1, rest)
        return {'rad': a, 'cen': c, 'Y': y}

    return {'decT': decT, 'decU': decU, 'ksR': ksR, 'compR': compR, 'natR': natR, 'intR': intR, 'repU': repU}

NODE_RE = re.compile(r'\.(bv|fv|pv|cst|add|sub|neg|mul|smul|rcp|norm)\b')

def parse_int_expr(s, i):
    """parse an Int literal expression starting at s[i]; returns (value, new_index)"""
    while s[i] == ' ':
        i += 1
    if s.startswith('(Int.ofNat (nat_lit ', i):
        j = i + len('(Int.ofNat (nat_lit ')
        k = s.index(')', j)
        v = int(s[j:k])
        assert s[k:k + 2] == '))', s[i:i + 60]
        return v, k + 2
    if s.startswith('(Int.negSucc (nat_lit ', i):
        j = i + len('(Int.negSucc (nat_lit ')
        k = s.index(')', j)
        v = -int(s[j:k]) - 1
        assert s[k:k + 2] == '))', s[i:i + 60]
        return v, k + 2
    m = re.match(r'\(?(-?\d+)\)?', s[i:])
    if m:
        return int(m.group(1)), i + m.end()
    raise ValueError('int expr at: ' + s[i:i + 80])


def parse_nat(s, i):
    while s[i] == ' ':
        i += 1
    m = re.match(r'\d+', s[i:])
    return int(m.group(0)), i + m.end()


def parse_prog(body):
    """body: the text between [ and ] of a List PTM.Node literal"""
    out = []
    i = 0
    n = len(body)
    while i < n:
        m = NODE_RE.search(body, i)
        if not m:
            break
        t = m.group(1)
        i = m.end()
        if t in ('bv', 'fv', 'pv', 'neg', 'norm'):
            a, i = parse_nat(body, i)
            out.append((t, a))
        elif t in ('add', 'sub', 'mul', 'rcp'):
            a, i = parse_nat(body, i)
            b, i = parse_nat(body, i)
            out.append((t, a, b))
        elif t == 'cst':
            a, i = parse_int_expr(body, i)
            b, i = parse_int_expr(body, i)
            out.append((t, a, b))
        elif t == 'smul':
            k, i = parse_int_expr(body, i)
            x, i = parse_nat(body, i)
            out.append((t, k, x))
    return out


def find_defs(text):
    """map name -> right-hand side text for `def NAME : TYPE := RHS` single-line defs"""
    defs = {}
    for line in text.split('\n'):
        m = re.match(r'\s*(?:noncomputable\s+)?def\s+(\S+)\s*:\s*([^:=]+?)\s*:=\s*(.*)$', line)
        if m:
            defs[m.group(1)] = (m.group(2).strip(), m.group(3).strip())
    return defs


def parse_list_nat(rhs):
    return [int(x) for x in re.findall(r'\d+', rhs)]


def parse_list_list_nat(rhs):
    inner = re.findall(r'\[([^\[\]]*)\]', rhs)
    return [[int(x) for x in re.findall(r'\d+', g)] for g in inner]

KEYS = ['H', '12', '13', '23', '1213', '1223', '1323', '121323']

class Lib:
    def __init__(self, libdir, corelib='PTMBoxV4_v1', ns_lay=None):
        def rd(name):
            with open(libdir.rstrip('/') + '/' + name + '.lean') as fh:
                return fh.read()
        t4 = find_defs(rd('T4Prog_v1'))
        t4k = find_defs(rd('T4KillProg_v1'))
        pp7 = find_defs(rd('PTMKillPP7Prog_v1'))
        core = find_defs(rd(corelib))
        self.UP = parse_prog(t4['UP'][1])
        self.UO = parse_list_nat(t4['UO'][1])
        self.FP = {k: parse_prog(t4['FP_' + k][1]) for k in KEYS}
        self.FO = {k: parse_list_nat(t4['FO_' + k][1]) for k in KEYS}
        self.KP = {k: parse_prog(t4k['KP_' + k][1]) for k in KEYS}
        self.KO = {k: parse_list_nat(t4k['KO_' + k][1]) for k in KEYS}
        self.KP7 = {k: parse_prog(pp7['KP7_' + k][1]) for k in KEYS}
        self.KO7 = {k: parse_list_nat(pp7['KO7_' + k][1]) for k in KEYS}
        # Jacobians: the core lib states JP_<key> = diffP ONE 5 FP_<key> for 6 charts; we compute diffP for all
        self.JPlit = {}
        self.JOlit = {}
        for k in KEYS:
            if ('JP_' + k) in core:
                self.JPlit[k] = parse_prog(core['JP_' + k][1])
                self.JOlit[k] = parse_list_list_nat(core['JO_' + k][1])
        self.JPU_lit = parse_prog(core['JP_U'][1]) if 'JP_U' in core else None
        self.JOU_lit = parse_list_list_nat(core['JO_U'][1]) if 'JO_U' in core else None
        # layout from the LAY literal fields n d SC s
        laytxt = rd(corelib)
        mm = {}
        for fld in ('n', 'd', 'SC', 's'):
            m = re.search(r'\b' + fld + r'\s*:=\s*\(nat_lit (\d+)\)', laytxt)
            mm[fld] = int(m.group(1))
        self.ly = Lay(mm['n'], mm['d'], mm['SC'], mm['s'])
        m = re.search(r'def DU : Nat := \(nat_lit (\d+)\)', laytxt)
        self.DU = int(m.group(1)) if m else None
        self.laytxt = laytxt


def diffP(one, nf, prog):
    # Lean st0.out = [.cst 0 0, .cst one 0] is NEWEST-first, so in program order position 0 = cst one 0 and
    # position 1 = cst 0 0 (the zero derivative used by jacOut)
    out = [('cst', one, 0), ('cst', 0, 0)]
    ents = []  # newest first in Lean; we keep oldest-first list and index from the end

    def entB(x):
        i = len(ents) - 1 - (x - 1 if x >= 1 else 0)
        return ents[i] if 0 <= i < len(ents) else (1, [])

    def br(p):
        return nsub(len(out), p)

    def emitN(t):
        out.append(t)
        return len(out) - 1

    def dget(e, j):
        return e[1][j] if j < len(e[1]) else None

    def dAdd(a, b):
        if a is None and b is None:
            return None
        if b is None:
            return a
        if a is None:
            return b
        return emitN(('add', br(a), br(b)))

    def dSub(a, b):
        if a is None and b is None:
            return None
        if b is None:
            return a
        if a is None:
            return emitN(('neg', br(b)))
        return emitN(('sub', br(a), br(b)))

    def dNeg(a):
        return None if a is None else emitN(('neg', br(a)))

    def dSmul(k, a):
        return None if a is None else emitN(('smul', k, br(a)))

    def dMul(vx, vy, a, b):
        if a is None and b is None:
            return None
        if b is None:
            return emitN(('mul', br(a), br(vy)))
        if a is None:
            return emitN(('mul', br(vx), br(b)))
        r1 = emitN(('mul', br(a), br(vy)))
        r2 = emitN(('mul', br(vx), br(b)))
        return emitN(('add', br(r1), br(r2)))

    def dRcp(qp, a):
        if a is None:
            return None
        r1 = emitN(('mul', br(qp), br(a)))
        return emitN(('neg', br(r1)))

    for nd in prog:
        t = nd[0]
        if t == 'fv':
            v = emitN(('fv', nd[1]))
            ents.append((v, [0 if j == nd[1] else None for j in range(nf)]))
        elif t in ('bv', 'pv'):
            v = emitN((t, nd[1]))
            ents.append((v, [None] * nf))
        elif t == 'cst':
            v = emitN(('cst', nd[1], nd[2]))
            ents.append((v, [None] * nf))
        elif t in ('add', 'sub'):
            ex, ey = entB(nd[1]), entB(nd[2])
            v = emitN((t, br(ex[0]), br(ey[0])))
            ds = [(dAdd if t == 'add' else dSub)(dget(ex, j), dget(ey, j)) for j in range(nf)]
            ents.append((v, ds))
        elif t == 'neg':
            ex = entB(nd[1])
            v = emitN(('neg', br(ex[0])))
            ds = [dNeg(dget(ex, j)) for j in range(nf)]
            ents.append((v, ds))
        elif t == 'smul':
            ex = entB(nd[2])
            v = emitN(('smul', nd[1], br(ex[0])))
            ds = [dSmul(nd[1], dget(ex, j)) for j in range(nf)]
            ents.append((v, ds))
        elif t == 'mul':
            ex, ey = entB(nd[1]), entB(nd[2])
            v = emitN(('mul', br(ex[0]), br(ey[0])))
            ds = [dMul(ex[0], ey[0], dget(ex, j), dget(ey, j)) for j in range(nf)]
            ents.append((v, ds))
        elif t == 'rcp':
            ex = entB(nd[1])
            v = emitN(('rcp', br(ex[0]), nd[2]))
            q = emitN(('mul', 1, 1))
            ds = [dRcp(q, dget(ex, j)) for j in range(nf)]
            ents.append((v, ds))
        elif t == 'norm':
            ex = entB(nd[1])
            v = emitN(('norm', br(ex[0])))
            ents.append((v, ex[1]))
    return out, ents


def jacOut(ents, Fo, nf):
    res = []
    for k in Fo:
        e = ents[k] if k < len(ents) else (1, [])
        row = []
        for j in range(nf):
            d = e[1][j] if j < len(e[1]) else None
            row.append(1 if d is None else d)
        res.append(row)
    return res


class BoxChecker:
    def __init__(self, lib):
        self.lib = lib
        self.ly = lib.ly
        self.dec = make_decoder(self.ly)
        one = self.ly.ONE
        self.JP = {}
        self.JO = {}
        for k in KEYS:
            jp, ents = diffP(one, 5, lib.FP[k])
            jo = jacOut(ents, lib.FO[k], 5)
            self.JP[k] = jp
            self.JO[k] = jo
        jpu, entsu = diffP(one, 1, lib.UP)
        self.JPU = jpu
        self.JOU = jacOut(entsu, lib.UO, 1)

    def check_jac_literals(self):
        res = {}
        for k in self.lib.JPlit:
            res[k] = (self.JP[k] == self.lib.JPlit[k], self.JO[k] == self.lib.JOlit[k])
        res['U'] = (self.JPU == self.lib.JPU_lit, self.JOU == self.lib.JOU_lit)
        return res

    def monoB(self, i, c):
        vs = self.ly.VSH[i] if i < len(self.ly.VSH) else 0
        return (c * (1 << vs), 0, abs(c), 0)

    def pm1(self, bx):
        return add(cst(bx['m1c'] * 2 ** 30, 0), self.monoB(0, bx['h'] * 2 ** 30))

    def pm2(self, bx):
        return add(cst(bx['m2c'] * 2 ** 30, 0), self.monoB(1, bx['h'] * 2 ** 30))

    def pm3(self, bx):
        return add(add(cst(2 ** 30 * 2 ** 30 - (bx['m1c'] + bx['m2c']) * 2 ** 30, 0),
                       self.monoB(0, -(bx['h'] * 2 ** 30))), self.monoB(1, -(bx['h'] * 2 ** 30)))

    def udec(self, bx, g):
        return self.dec['decU'](bx['u0'] if g == 0 else bx['u1'])

    def upin(self, bx, g):
        u = self.udec(bx, g)
        cm = mkAll(self.ly, u['cen'])[0]
        c0 = cm[0] if cm else ZERO
        r0 = u['rad'][0] if u['rad'] else 0
        return adde(c0, r0)

    def pins(self, bx, g):
        return [self.pm1(bx), self.pm2(bx), self.pm3(bx), self.upin(bx, g)]

    def nzB(self, cen, rad):
        cm = mkAll(self.ly, cen)[0]
        for k in range(5):
            x = cm[k] if k < len(cm) else ZERO
            if not loOk(self.ly, x, (rad[k] if k < len(rad) else 0) + 1):
                return False
        return True

    def killB(self, bx, g, t, pins=None):
        ly = self.ly
        key = chart_key(t['chart'])
        pins = pins if pins is not None else self.pins(bx, g)
        if t['kind'] == 0:
            return killCheck(ly, self.lib.DU, self.lib.KP[key], self.lib.KO[key], t['cen'], t['rad'], pins, t['seed'],
                             t['kd']) and (t['kd'][0] in (1, 3, 4))
        if t['kind'] == 1:
            return killCheckS2(ly, self.lib.KP[key], self.lib.KO[key], t['cen'], t['rad'], pins, t['seed'])
        return killCheckE2(ly, self.lib.KP7[key], self.lib.KO7[key], t['cen'], t['rad'], pins, t['sd7'])

    def leafB(self, bx, g, t, diag=None):
        ly = self.ly
        key = chart_key(t['chart'])
        pins = self.pins(bx, g)
        if len(t['cen']) != 5:
            if diag is not None:
                diag.append('cenlen')
            return False
        if not tubeCheck(ly, self.lib.FP[key], self.lib.FO[key], self.JP[key], self.JO[key], t['cen'], t['rad'], t['Y'],
                         pins, [], diag):
            if diag is not None:
                diag.append('tube')
            return False
        if not self.nzB(t['cen'], t['rad']):
            if diag is not None:
                diag.append('nz')
            return False
        if not self.killB(bx, g, t, pins):
            if diag is not None:
                diag.append('kill')
            return False
        if not classOK(ly, (t['s0'], t['s1'], t['cen'], t['rad'])):
            if diag is not None:
                diag.append('classOK')
            return False
        return True

    def uOK(self, bx, g):
        u = self.udec(bx, g)
        p3 = [self.pm1(bx), self.pm2(bx), self.pm3(bx)]
        return tubeCheck(self.ly, self.lib.UP, self.lib.UO, self.JPU, self.JOU, u['cen'], u['rad'], u['Y'], p3, []) and \
            len(u['cen']) == 1

    def boxB(self, bx):
        ly = self.ly
        u0 = self.udec(bx, 0)
        u1 = self.udec(bx, 1)
        c0 = mkAll(ly, u0['cen'])[0][0]
        c1 = mkAll(ly, u1['cen'])[0][0]
        r0 = u0['rad'][0]
        r1 = u1['rad'][0]
        res = {'h>0': 0 < bx['h'], 'uOK0': self.uOK(bx, 0), 'uOK1': self.uOK(bx, 1), 'imGt0': imGt(ly, c0, r0),
               'imGt1': imGt(ly, c1, r1), 'L1<HALF': c1[2] < ly.HALF,
               'sep': loOk(ly, c0, hiV(ly, c1) + r0 + r1 + 1)}
        return all(res.values()), res

    def box_ok(self, bx, D, verbose=False):
        out = {}
        out['len'] = (len(D) == 216)
        ok_box, det = self.boxB(bx)
        out['box'] = ok_box
        out['box_detail'] = det
        tubes = [self.dec['decT'](r) for r in D]
        fails = []
        for j, t in enumerate(tubes):
            diag = []
            if not self.leafB(bx, j // 108, t, diag):
                fails.append((j, diag))
        out['leaf_fails'] = fails
        out['all'] = (len(fails) == 0)
        for g in (0, 1):
            cls = [(t['s0'], t['s1'], t['cen'], t['rad']) for t in tubes[108 * g:108 * g + 108]]
            kss = self.dec['ksR'](108, bx['w0'] if g == 0 else bx['w1'])[0]
            out['w%d' % g] = disjWalkP(self.ly, cls, kss)
        out['BoxOK'] = out['len'] and out['box'] and out['all'] and out['w0'] and out['w1']
        out['tubes'] = tubes
        return out


def chart_key(c):
    b0, b1, b2 = (c >> 0) & 1, (c >> 1) & 1, (c >> 2) & 1
    table = {(0, 0, 0): 'H', (1, 0, 0): '12', (0, 1, 0): '13', (0, 0, 1): '23', (1, 1, 0): '1213',
             (1, 0, 1): '1223', (0, 1, 1): '1323', (1, 1, 1): '121323'}
    return table[(b0, b1, b2)]
