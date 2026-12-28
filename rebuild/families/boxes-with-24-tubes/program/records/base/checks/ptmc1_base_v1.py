#!/usr/bin/env python3
"""ptmc1_base_v1: exact Python mirror of the PTM engine (PTCore_v1, PTMCore_v1, PTMKill_v1,
PTMDiff_v1 of the ptm420 stack). VERBATIM COPY of another package ptm_v4_mirror_v1.py lines 13-390
(helpers, Lay, CM ops, evalP, tubeCheck, kills, disjCheck, reNegC) and 754-868 (diffP, jacOut). Box-v4 parts not copied."""
import re
import sys
import time

# ----------------------------------------------------------------------------------------------------------
# Nat / Int helpers (PTCore_v1 semantics)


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


# ----------------------------------------------------------------------------------------------------------
# Layout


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


# ----------------------------------------------------------------------------------------------------------
# Complex models CM = (re, im, L, e)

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


# ----------------------------------------------------------------------------------------------------------
# Programs. A node is a tuple: ('bv', i) ('fv', j) ('pv', k) ('cst', a, b) ('add', x, y) ('sub', x, y) ('neg', x)
# ('mul', x, y) ('smul', k, x) ('rcp', x, r) ('norm', x). Results kept oldest-first; getB / nodeAt translated.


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


# ----------------------------------------------------------------------------------------------------------
# Kills (PTMKill_v1, PTMKillS2Core_v1, PTMKillCx_v1, PTMKillEH2Core_v1)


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
