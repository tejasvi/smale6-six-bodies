import sys

def nsub(a, b):
    return a - b if a >= b else 0

def monos(D):
    out = []
    for g in range(D + 1):
        for a in range(g + 1):
            for b in range(g - a + 1):
                out.append((a, b, g - a - b))
    return out
MONOS = {d: monos(d) for d in range(0, 8)}

class PL:
    __slots__ = ('D', 'w')

    def __init__(self, D, w):
        self.D = D
        self.w = w

    def B(self):
        return 2 * self.D + 1

def pexp(L, t):
    B = L.B()
    return t[0] + B * t[1] + B * B * t[2]

def nmon(D):
    return (D + 1) * (D + 2) * (D + 3) // 6

def digit1(L):
    return (1 << L.w) - 1

def guard(L, b):
    return b < 1 << L.w - 16

def mask(L):
    acc = 0
    for t in MONOS[L.D]:
        acc = acc + (digit1(L) << L.w * pexp(L, t))
    return acc

def unitMask(L):
    acc = 0
    for t in MONOS[L.D]:
        acc = acc + (1 << L.w * pexp(L, t))
    return acc

def signMask(L):
    return unitMask(L) << L.w - 1
PZERO = (0, 0, 0, 0, 0, True)
CZERO = (PZERO, PZERO)

def dsum(L, x):
    return x % digit1(L)

def pconstInt(S, v):
    if v < 0:
        av = -v
        return (0, av, S, 0, av, True)
    av = v
    return (av, 0, S, 0, av, True)

def packLin(L, S, pc, h, axis):
    t = (1, 0, 0) if axis == 0 else (0, 1, 0) if axis == 1 else (0, 0, 1)
    bd = h if pc < h else pc
    return (pc + (h << L.w * pexp(L, t)), 0, S, 0, bd, guard(L, bd))

def shiftTo(L, sg, x):
    k = nsub(sg, x[2])
    bd = x[4] << k
    return (x[0] << k, x[1] << k, sg, x[3] << k, bd, x[5] and guard(L, bd))

def padd(L, x, y):
    sg = max(x[2], y[2])
    a = shiftTo(L, sg, x)
    b = shiftTo(L, sg, y)
    bd = a[4] + b[4]
    return (a[0] + b[0], a[1] + b[1], sg, a[3] + b[3], bd, a[5] and b[5] and guard(L, bd))

def pneg(x):
    return (x[1], x[0], x[2], x[3], x[4], x[5])

def psub(L, x, y):
    return padd(L, x, pneg(y))

def pmul(L, MASK, x, y):
    xp = x[0] * y[0] + x[1] * y[1]
    xm = x[0] * y[1] + x[1] * y[0]
    kp = xp & MASK
    km = xm & MASK
    dropped = dsum(L, nsub(xp, kp) + nsub(xm, km))
    ax = dsum(L, x[0] + x[1])
    ay = dsum(L, y[0] + y[1])
    bd = 2 * nmon(L.D) * x[4] * y[4]
    return (kp, km, x[2] + y[2], ax * y[3] + ay * x[3] + x[3] * y[3] + dropped, bd, x[5] and y[5] and guard(L, bd))

def cadd(L, x, y):
    return (padd(L, x[0], y[0]), padd(L, x[1], y[1]))

def csub(L, x, y):
    return (psub(L, x[0], y[0]), psub(L, x[1], y[1]))

def cneg(x):
    return (pneg(x[0]), pneg(x[1]))

def cmulR(L, MASK, r, x):
    return (pmul(L, MASK, r, x[0]), pmul(L, MASK, r, x[1]))

def cmul(L, MASK, x, y):
    return (psub(L, pmul(L, MASK, x[0], y[0]), pmul(L, MASK, x[1], y[1])), padd(L, pmul(L, MASK, x[0], y[1]), pmul(L, MASK, x[1], y[0])))

def pmulSmall(L, k, x):
    bd = x[4] * k
    return (x[0] * k, x[1] * k, x[2], x[3] * k, bd, x[5] and guard(L, bd))

def cmulSmall(L, k, x):
    return (pmulSmall(L, k, x[0]), pmulSmall(L, k, x[1]))

def pmag(L, x):
    base = 1 << L.w
    acc = x[3]
    for t in MONOS[L.D]:
        k = L.w * pexp(L, t)
        a = (x[0] >> k) % base
        b = (x[1] >> k) % base
        acc = acc + (a - b if b <= a else b - a)
    return acc

def pmagAt(L, St, x):
    m = pmag(L, x)
    if St <= x[2]:
        sh = x[2] - St
        return m + ((1 << sh) - 1) >> sh
    return m << St - x[2]

def packOne(L, S):
    v = 1 << S
    return (v, 0, S, 0, v, guard(L, v))

def pcancelSWAR(w, sg, p, m):
    d = nsub(sg + p, m)
    posBits = d & sg
    negBits = nsub(sg, posBits)
    posMask = nsub(posBits, posBits >> w - 1)
    negMask = nsub(negBits, negBits >> w - 1)
    return (nsub(d, posBits) & posMask, nsub(negBits, d & negMask) & negMask)

def pnormSWAR(L, u, sg, d1, St, x):
    if not x[5]:
        return (0, 0, St, 0, 0, False)
    if x[2] <= St:
        return shiftTo(L, St, x)
    sh = x[2] - St
    p2, m2 = pcancelSWAR(L.w, sg, x[0], x[1])
    loMask = u * ((1 << sh) - 1)
    np_ = nsub(p2, p2 & loMask) >> sh
    nm_ = nsub(m2, m2 & loMask) >> sh
    ne = (x[3] + ((1 << sh) - 1) >> sh) + nmon(L.D)
    nbd = (np_ + nm_) % d1
    return (np_, nm_, St, ne, nbd, guard(L, nbd))

def cnormSWAR(L, u, sg, d1, St, x):
    return (pnormSWAR(L, u, sg, d1, St, x[0]), pnormSWAR(L, u, sg, d1, St, x[1]))

def pmagAtSWAR(L, sg, d1, St, x):
    p2, m2 = pcancelSWAR(L.w, sg, x[0], x[1])
    m = (p2 + m2) % d1 + x[3]
    if St <= x[2]:
        sh = x[2] - St
        return m + ((1 << sh) - 1) >> sh
    return m << St - x[2]
L6W = PL(6, 256)
L2P9 = PL(3, 256)
S_Z9 = 64
S_Y9 = 32

def p9Width(dg):
    return 96 if dg <= 1 else 80

def unpackOneP9_L6(degUsed, chunk):
    ts = MONOS[4] if degUsed <= 4 else MONOS[6]
    cur = chunk
    p = m = bd = 0
    for t in ts:
        dg = t[0] + t[1] + t[2]
        bw = p9Width(dg)
        fld = cur & ((1 << 96) - 1 if dg <= 1 else (1 << 80) - 1)
        cur = cur >> bw
        sgn = fld & 1
        mag = fld >> 1
        sh = L6W.w * pexp(L6W, t)
        bd = mag if bd < mag else bd
        if sgn == 1:
            m = m + (mag << sh)
        else:
            p = p + (mag << sh)
    return (p, m, S_Z9, 0, bd, guard(L6W, bd))

def unpackOneP9_L2Box(degUsed, rd, chunk):
    ts = MONOS[4] if degUsed <= 4 else MONOS[6]
    cur = chunk
    p = m = bd = 0
    e = rd
    for t in ts:
        dg = t[0] + t[1] + t[2]
        bw = p9Width(dg)
        fld = cur & ((1 << 96) - 1 if dg <= 1 else (1 << 80) - 1)
        cur = cur >> bw
        sgn = fld & 1
        mag = fld >> 1
        if dg <= 3:
            sh = L2P9.w * pexp(L2P9, t)
            bd = mag if bd < mag else bd
            if sgn == 1:
                m = m + (mag << sh)
            else:
                p = p + (mag << sh)
        else:
            e = e + mag
    return (p, m, S_Z9, e, bd, guard(L2P9, bd))

def unpackOneY3(chunk):
    cur = chunk
    p = m = bd = 0
    for t in MONOS[1]:
        fld = cur & (1 << 64) - 1
        cur = cur >> 64
        sgn = fld & 1
        mag = fld >> 1
        sh = L2P9.w * pexp(L2P9, t)
        bd = mag if bd < mag else bd
        if sgn == 1:
            m = m + (mag << sh)
        else:
            p = p + (mag << sh)
    return (p, m, S_Y9, 0, bd, guard(L2P9, bd))

class Lane:

    def __init__(self, L):
        self.L = L
        self.m = mask(L)
        self.u = unitMask(L)
        self.sg = signMask(L)
        self.d1 = digit1(L)

    def nrm(self, x):
        return cnormSWAR(self.L, self.u, self.sg, self.d1, SI, x)

    def pnrm(self, x):
        return pnormSWAR(self.L, self.u, self.sg, self.d1, SI, x)

    def mul(self, x, y):
        return self.nrm(cmul(self.L, self.m, x, y))

    def mulR(self, r, x):
        return self.nrm(cmulR(self.L, self.m, r, x))

    def pmulN(self, x, y):
        return self.pnrm(pmul(self.L, self.m, x, y))
SI = 80
LANE6 = None
LANE2 = None

def lanes():
    global LANE6, LANE2
    if LANE6 is None:
        LANE6 = Lane(L6W)
        LANE2 = Lane(L2P9)
    return (LANE6, LANE2)

def gN(l, i):
    return l[i] if 0 <= i < len(l) else 0

def gZ(l, i):
    return l[i] if 0 <= i < len(l) else 0

def rowZ3(l, j):
    return (gZ(l, 3 * j), gZ(l, 3 * j + 1), gZ(l, 3 * j + 2))

def z3add(a, b):
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2])

def z3sub(a, b):
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2])

def z3smul(c, a):
    return (c * a[0], c * a[1], c * a[2])

def z3min(a, b):
    return (min(a[0], b[0]), min(a[1], b[1]), min(a[2], b[2]))
Z0 = (0, 0, 0)

def z3nat(a):
    return (max(a[0], 0), max(a[1], 0), max(a[2], 0))
PAIRS = [(0, 1, 4), (0, 2, 5), (0, 3, 6), (1, 2, 7), (1, 3, 8), (2, 3, 9)]
ROW0T = [(False, 0, [0]), (False, 1, [1]), (False, 2, [2]), (False, 3, [3])]
ROW7T = [(False, 0, [0, 4]), (False, 2, [2, 7]), (False, 3, [3, 8]), (True, 1, [1, 4]), (True, 2, [2, 5]), (True, 3, [3, 6])]
ROW8T = [(False, 0, [0, 5]), (False, 1, [1, 7]), (False, 3, [3, 9]), (True, 1, [1, 4]), (True, 2, [2, 5]), (True, 3, [3, 6])]
ROW9T = [(False, 0, [0, 6]), (False, 1, [1, 8]), (False, 2, [2, 9]), (True, 1, [1, 4]), (True, 2, [2, 5]), (True, 3, [3, 6])]

def pairExp(E, i, j, R):
    nP = z3add(rowZ3(E, i), rowZ3(E, j))
    m = z3min(Z0, nP)
    n = z3add(z3smul(3, rowZ3(E, R)), z3smul(2, m))
    M = z3min(Z0, n)
    return (z3nat(z3sub(Z0, m)), z3nat(z3sub(nP, m)), z3nat(z3sub(n, M)), z3nat(z3sub(Z0, M)))

def termExp(G, E, t):
    acc = Z0 if t[1] == 0 else rowZ3(G, t[1] - 1)
    for j in t[2]:
        acc = z3add(acc, rowZ3(E, j))
    return acc

def minExp(G, E, ts):
    if not ts:
        return Z0
    if len(ts) == 1:
        return termExp(G, E, ts[0])
    return z3min(termExp(G, E, ts[0]), minExp(G, E, ts[1:]))

def termShift(G, E, ts, t):
    return z3nat(z3sub(termExp(G, E, t), minExp(G, E, ts)))

def maxN3(a, b):
    return (max(a[0], b[0]), max(a[1], b[1]), max(a[2], b[2]))

def pairMax(E, p):
    e = pairExp(E, p[0], p[1], p[2])
    return maxN3(maxN3(e[0], e[1]), maxN3(e[2], e[3]))

def sumMax(G, E, ts):
    acc = (0, 0, 0)
    for t in ts:
        acc = maxN3(acc, termShift(G, E, ts, t))
    return acc

def expMax(G, E):
    a = (0, 0, 0)
    for p in PAIRS:
        a = maxN3(a, pairMax(E, p))
    return maxN3(a, maxN3(maxN3(sumMax(G, E, ROW0T), sumMax(G, E, ROW7T)), maxN3(sumMax(G, E, ROW8T), sumMax(G, E, ROW9T))))

class Cert:

    def __init__(self, d):
        self.__dict__.update(d)

def ucC(c, j):
    return (pconstInt(64, gZ(c.ucR, j)), pconstInt(64, gZ(c.ucI, j)))

def rhoP(c, k):
    return pconstInt(64, gN(c.rhoC, k))

def lamP(c, r):
    return pconstInt(64, gN(c.lam, r))
ONEP = pconstInt(SI, 1 << SI)
ONEC = (ONEP, PZERO)

def xLin(A, c, k):
    return packLin(A.L, 64, gN(c.xA, k), gN(c.xB, k), k)

def powList(A, x, e):
    out = []
    cur = ONEP
    for _ in range(e + 1):
        out.append(cur)
        cur = A.pmulN(cur, x)
    return out

def powTabs(A, c, mx):
    return (powList(A, xLin(A, c, 0), mx[0]), powList(A, xLin(A, c, 1), mx[1]), powList(A, xLin(A, c, 2), mx[2]))

def getD(l, i, d):
    return l[i] if 0 <= i < len(l) else d

def xmon(A, P, s):
    return A.pmulN(A.pmulN(getD(P[0], s[0], PZERO), getD(P[1], s[1], PZERO)), getD(P[2], s[2], PZERO))

def pairO(A, c, P, eta, i, j, a, b):
    cP = A.mul(ucC(c, i), ucC(c, j))
    return cadd(A.L, (xmon(A, P, a), PZERO), A.mulR(xmon(A, P, b), A.mul(cP, A.mul(getD(eta, i, CZERO), getD(eta, j, CZERO)))))

def pairQ(A, c, P, eta, R, cc):
    cR3 = A.mul(A.mul(ucC(c, R), ucC(c, R)), ucC(c, R))
    return A.mulR(xmon(A, P, cc), A.mul(cR3, A.mul(getD(eta, R, CZERO), getD(eta, R, CZERO))))

def pairRow(A, c, P, eta, p):
    e = pairExp(c.E, p[0], p[1], p[2])
    O = pairO(A, c, P, eta, p[0], p[1], e[0], e[1])
    Q = pairQ(A, c, P, eta, p[2], e[2])
    return csub(A.L, A.mul(A.mul(Q, getD(eta, p[2], CZERO)), A.mul(O, O)), (xmon(A, P, e[3]), PZERO))

def termCoef(A, c, r, t):
    pu = ONEC
    for j in t[2]:
        pu = A.mul(pu, ucC(c, j))
    pm = pu if t[1] == 0 else A.mulR(rhoP(c, t[1] - 1), pu)
    pl = A.mulR(lamP(c, r), pm)
    return cneg(pl) if t[0] else pl

def termEta(A, eta, t):
    acc = ONEC
    for j in t[2]:
        acc = A.mul(acc, getD(eta, j, CZERO))
    return acc

def termVal(A, c, P, eta, r, ts, t):
    return A.mulR(xmon(A, P, termShift(c.G, c.E, ts, t)), A.mul(termCoef(A, c, r, t), termEta(A, eta, t)))

def sumRow(A, c, P, eta, r, ts):
    acc = CZERO
    for t in ts:
        acc = cadd(A.L, acc, termVal(A, c, P, eta, r, ts, t))
    return acc

def rowsP(A, c, P, eta):
    return [sumRow(A, c, P, eta, 0, ROW0T)] + [pairRow(A, c, P, eta, p) for p in PAIRS] + [sumRow(A, c, P, eta, 1, ROW7T), sumRow(A, c, P, eta, 2, ROW8T), sumRow(A, c, P, eta, 3, ROW9T)]

def termDEta(A, eta, t, l):
    if l in t[2]:
        acc = ONEC
        for j in [j for j in t[2] if j != l]:
            acc = A.mul(acc, getD(eta, j, CZERO))
        return acc
    return CZERO

def sumRowD(A, c, P, eta, r, ts, l):
    acc = CZERO
    for t in ts:
        if l in t[2]:
            acc = cadd(A.L, acc, A.mulR(xmon(A, P, termShift(c.G, c.E, ts, t)), A.mul(termCoef(A, c, r, t), termDEta(A, eta, t, l))))
    return acc

def pairRowD(A, c, P, eta, p, l):
    e = pairExp(c.E, p[0], p[1], p[2])
    O = pairO(A, c, P, eta, p[0], p[1], e[0], e[1])
    Q = pairQ(A, c, P, eta, p[2], e[2])
    if l == p[2]:
        return cmulSmall(A.L, 3, A.mul(Q, A.mul(O, O)))
    if l == p[0] or l == p[1]:
        other = p[1] if l == p[0] else p[0]
        cP = A.mul(ucC(c, p[0]), ucC(c, p[1]))
        return cmulSmall(A.L, 2, A.mul(A.mul(A.mul(Q, getD(eta, p[2], CZERO)), O), A.mulR(xmon(A, P, e[1]), A.mul(cP, getD(eta, other, CZERO)))))
    return CZERO

def jacRow(A, c, P, eta, k):
    out = []
    for l in range(10):
        if k == 0:
            out.append(sumRowD(A, c, P, eta, 0, ROW0T, l))
        elif k <= 6:
            out.append(pairRowD(A, c, P, eta, PAIRS[k - 1], l))
        elif k == 7:
            out.append(sumRowD(A, c, P, eta, 1, ROW7T, l))
        elif k == 8:
            out.append(sumRowD(A, c, P, eta, 2, ROW8T, l))
        else:
            out.append(sumRowD(A, c, P, eta, 3, ROW9T, l))
    return out

def etaC(c):
    return [(unpackOneP9_L6(c.degUsed, gN(c.uPolys, 2 * j)), unpackOneP9_L6(c.degUsed, gN(c.uPolys, 2 * j + 1))) for j in range(10)]

def etaB(c):
    return [(unpackOneP9_L2Box(c.degUsed, gN(c.rd, j), gN(c.uPolys, 2 * j)), unpackOneP9_L2Box(c.degUsed, gN(c.rd, j), gN(c.uPolys, 2 * j + 1))) for j in range(10)]
LK = PL(3, 256)

def cstErr(eR, eI):
    return ((0, 0, SI, eR, 0, True), (0, 0, SI, eI, 0, True))

def cpmOk(x):
    return x[0][5] and x[1][5]

def yEnt(ys, i, j):
    return (unpackOneY3(gN(ys, 2 * (10 * i + j))), unpackOneY3(gN(ys, 2 * (10 * i + j) + 1)))

def yS(ys):
    return [[yEnt(ys, i, j) for j in range(10)] for i in range(10)]

def resMag(r):
    A6, _ = lanes()
    return cstErr(pmagAtSWAR(A6.L, A6.sg, A6.d1, SI, r[0]), pmagAtSWAR(A6.L, A6.sg, A6.d1, SI, r[1]))
S_Q = 16

def checkEndKrawN(L, MASK, S, Fs, Jbox, Y, rds, ells, diag=None):
    n = len(Fs)
    if n == 0 or len(Jbox) != n or len(Y) != n or (len(rds) != n) or (len(ells) != n):
        return False
    if not all((f[0][5] and f[1][5] for f in Fs)):
        return False
    oneS = 1 << S
    oneQ = 1 << S_Q
    oneCk = (packOne(L, S), PZERO)
    fRe = [pmagAt(L, S, f[0]) for f in Fs]
    fIm = [pmagAt(L, S, f[1]) for f in Fs]
    ok_all = True
    for i in range(n):
        Yi = Y[i] if i < len(Y) else []
        if len(Yi) != n:
            return False
        ar = ai = 0
        okY = True
        for j in range(n):
            Yij = getD(Yi, j, CZERO)
            yr = pmagAt(L, S, Yij[0])
            yi = pmagAt(L, S, Yij[1])
            fr = getD(fRe, j, 0)
            fi = getD(fIm, j, 0)
            ar = ar + yr * fr + yi * fi
            ai = ai + yi * fr + yr * fi
            okY = okY and Yij[0][5] and Yij[1][5]
        if not okY:
            return False
        y0 = max(ar, ai) + oneS - 1 >> S
        qRd = 0
        okM = True
        mrow = []
        for l in range(n):
            prod = CZERO
            for j in range(n):
                Jjl = getD(getD(Jbox, j, []), l, CZERO)
                prod = cadd(L, prod, cmul(L, MASK, getD(Yi, j, CZERO), Jjl))
            Mil = csub(L, oneCk, prod) if i == l else cneg(prod)
            mil = pmagAt(L, S_Q, Mil[0]) + pmagAt(L, S_Q, Mil[1])
            mrow.append(mil)
            qRd = qRd + mil * getD(rds, l, 0)
            okM = okM and Mil[0][5] and Mil[1][5]
        rdi = getD(rds, i, 0)
        elli = getD(ells, i, 0)
        good = okM and qRd < oneQ * rdi and (oneQ * y0 + qRd <= oneQ * elli) and (elli < rdi)
        if diag is not None:
            diag.append(dict(i=i, y0=y0, qRd=qRd, rd=rdi, ell=elli, okM=okM, mrow=mrow, good=good))
        ok_all = ok_all and good
        if diag is None and (not good):
            return False
    return ok_all

def stages(c):
    A6, A2 = lanes()
    mx = expMax(c.G, c.E)
    P6 = powTabs(A6, c, mx)
    res = rowsP(A6, c, P6, etaC(c))
    eb = etaB(c)
    P2 = powTabs(A2, c, mx)
    jac = [jacRow(A2, c, P2, eb, k) for k in range(10)]
    return (res, eb, jac, mx)

def checkNK(c, diag=None):
    res, eb, jac, mx = stages(c)
    if not all((cpmOk(r) for r in res)):
        return False
    if not all((cpmOk(x) for x in eb)):
        return False
    if not all((all((cpmOk(x) for x in r)) for r in jac)):
        return False
    return checkEndKrawN(LK, mask(LK), 64, [resMag(r) for r in res], jac, yS(c.ys), c.rd, c.ell, diag)
