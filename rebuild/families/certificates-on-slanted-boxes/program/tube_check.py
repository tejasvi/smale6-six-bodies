"""The equations and the parametric Krawczyk test on Taylor models, integer for integer as the Lean module MixTMCoreV6: evaluation of a row program and of its slopes, checkCore, and the Newton steps that make centre and approximate inverse out of the start values.
A row program is a list of operations: (v, i) variable, (c, kr, ki) constant, (d, kr, ki, e) constant over 2^e, (a, a, b) sum, (s, a, b) difference, (m, a, b) product, (n, a) minus, (k, a, kr, ki) multiple, (p, a, m) power; each operation names earlier results by their number."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import taylor_models as T

nsub = T.nsub


class ROps:
    def __init__(self, K, series):
        self.K, self.series = K, series

    zero = T.czero

    def cst(self, kr, ki):
        return T.ccst(self.K, kr, ki)

    def add(self, a, b):
        return T.cadd(self.K, a, b)

    def sub(self, a, b):
        return T.csub(self.K, a, b)

    def mul(self, a, b):
        return T.cmulS(self.K, a, b) if self.series else T.cmulC(self.K, a, b)

    def neg(self, a):
        return T.cneg(a)

    def kmul(self, a, kr, ki):
        return T.ckmul(self.K, a, kr, ki)

    def cstD(self, kr, ki, e):
        return (pcstD(self.K, kr, e), pcstD(self.K, ki, e))


def pcstD(K, k, e):
    """MixTM5.pcstD: exact k / 2^e at the kit scale for e <= S; else floored with error 1"""
    if e <= K.S:
        return T.pconst(K, k * 2 ** (K.S - e))
    r = T.pconst(K, (k * 2 ** K.S) // 2 ** e)
    return T.PM(r.v, r.e + 1, r.bd)


def rops(K):
    return ROps(K, False)


def ropsS(K):
    return ROps(K, True)


def getD(l, i, d):
    return l[i] if 0 <= i < len(l) else d


def tget(O, regs, i):
    return regs[i] if 0 <= i < len(regs) else O.zero


def tpowL(O, A, m):
    acc = A
    for _ in range(m):
        acc = O.mul(acc, A)
    return acc


def tvalues(O, env, prog):
    regs = []
    for ins in prog:
        t = ins[0]
        if t == 'v':
            r = getD(env, ins[1], O.zero)
        elif t == 'c':
            r = O.cst(ins[1], ins[2])
        elif t == 'a':
            r = O.add(tget(O, regs, ins[1]), tget(O, regs, ins[2]))
        elif t == 's':
            r = O.sub(tget(O, regs, ins[1]), tget(O, regs, ins[2]))
        elif t == 'm':
            r = O.mul(tget(O, regs, ins[1]), tget(O, regs, ins[2]))
        elif t == 'n':
            r = O.neg(tget(O, regs, ins[1]))
        elif t == 'k':
            r = O.kmul(tget(O, regs, ins[1]), ins[2], ins[3])
        elif t == 'p':
            A = tget(O, regs, ins[1])
            r = O.mul(tpowL(O, A, nsub(ins[2], 2)), A)
        elif t == 'd':
            r = O.cstD(ins[1], ins[2], ins[3])
        else:
            raise ValueError(t)
        regs.append(r)
    return regs


def nonev(nu):
    return [None] * nu


def unitv(O, nu, j):
    return [O.cst(1, 0) if i == j else None for i in range(nu)]


def tsget(O, nu, st, i):
    return st[i] if 0 <= i < len(st) else (O.zero, nonev(nu))


def sAddSub(O, isadd, x, y):
    if x is None and y is None:
        return None
    if y is None:
        return x
    if x is None:
        return y if isadd else O.neg(y)
    return O.add(x, y) if isadd else O.sub(x, y)


def sMul(O, A, B, sa, sb):
    if sa is None and sb is None:
        return None
    if sa is None:
        return O.mul(A, sb)
    if sb is None:
        return O.mul(sa, B)
    return O.add(O.mul(A, sb), O.mul(sa, B))


def tslopes(O, k, nu, env, prog):
    st = []
    for ins in prog:
        t = ins[0]
        if t == 'v':
            i = ins[1]
            r = (getD(env, i, O.zero), unitv(O, nu, i - k) if k <= i else nonev(nu))
        elif t == 'c':
            r = (O.cst(ins[1], ins[2]), nonev(nu))
        elif t in ('a', 's'):
            x, y = tsget(O, nu, st, ins[1]), tsget(O, nu, st, ins[2])
            isadd = t == 'a'
            v = O.add(x[0], y[0]) if isadd else O.sub(x[0], y[0])
            r = (v, [sAddSub(O, isadd, a, b) for a, b in zip(x[1], y[1])])
        elif t == 'm':
            x, y = tsget(O, nu, st, ins[1]), tsget(O, nu, st, ins[2])
            r = (O.mul(x[0], y[0]), [sMul(O, x[0], y[0], a, b) for a, b in zip(x[1], y[1])])
        elif t == 'n':
            x = tsget(O, nu, st, ins[1])
            r = (O.neg(x[0]), [None if z is None else O.neg(z) for z in x[1]])
        elif t == 'k':
            x = tsget(O, nu, st, ins[1])
            r = (O.kmul(x[0], ins[2], ins[3]), [None if z is None else O.kmul(z, ins[2], ins[3]) for z in x[1]])
        elif t == 'p':
            x = tsget(O, nu, st, ins[1])
            P = tpowL(O, x[0], nsub(ins[2], 2))
            mP = O.kmul(P, ins[2], 0)
            r = (O.mul(P, x[0]), [None if z is None else O.mul(mP, z) for z in x[1]])
        elif t == 'd':
            r = (O.cstD(ins[1], ins[2], ins[3]), nonev(nu))
        else:
            raise ValueError(t)
        st.append(r)
    return st


def mget(O, M, i, j):
    return getD(getD(M, i, []), j, O.zero)


def yfT(O, Y, F, nu, a):
    acc = O.zero
    for j in range(nu):
        acc = O.add(acc, O.mul(mget(O, Y, a, j), getD(F, j, O.zero)))
    return acc


def mT(O, Y, Sm, nu, a, b):
    acc = O.cst(1 if a == b else 0, 0)
    for j in range(nu):
        s = getD(getD(Sm, j, []), b, None)
        if s is not None:
            acc = O.sub(acc, O.mul(mget(O, Y, a, j), s))
    return acc


def parEnv(K, pc, h):
    return [(T.plin(K, getD(pc, t, 0), getD(h, t, 0), t), T.pzero) for t in range(len(pc))]


def checkCore(KR, KM, KC, KY, k, nu, prog, out, pc, h, rR, rI, X, Y, detail=False):
    OR, OM = rops(KR), rops(KM)
    XS = [T.csan(KC, x) for x in X]
    YS = [[T.csan(KY, y) for y in row] for row in Y]
    envR = parEnv(KR, pc, h) + [T.ccast(KC, KR, x) for x in XS]
    V = tvalues(OR, envR, prog)
    F = [tget(OR, V, o) for o in out]
    YR = [[T.ccast(KY, KR, y) for y in row] for row in YS]
    envM = parEnv(KM, pc, h) + [T.caddErr(T.ccast(KC, KM, getD(XS, j, T.czero)), getD(rR, j, 0), getD(rI, j, 0))
                                for j in range(nu)]
    st = tslopes(OM, k, nu, envM, prog)
    Sm = [tsget(OM, nu, st, o)[1] for o in out]
    YM = [[T.ccast(KY, KM, y) for y in row] for row in YS]
    St = KR.S
    YF = [yfT(OR, YR, F, nu, a) for a in range(nu)]
    A = [T.mag1(KR, YF[a][0]) for a in range(nu)] + [T.mag1(KR, YF[a][1]) for a in range(nu)]
    M = [[mT(OM, YM, Sm, nu, a, b) for b in range(nu)] for a in range(nu)]

    def bm(a, b):
        if a < nu:
            return T.mag1(KM, M[a][b][0]) if b < nu else T.mag1(KM, M[a][b - nu][1])
        return T.mag1(KM, M[a - nu][b][1]) if b < nu else T.mag1(KM, M[a - nu][b - nu][0])
    rad = list(rR) + list(rI)
    ok = all(r > 0 for r in rad)
    worst = 0.0
    for a in range(2 * nu):
        lhs = A[a] * 2 ** St + sum(bm(a, b) * getD(rad, b, 0) for b in range(2 * nu))
        rhs = getD(rad, a, 0) * 2 ** St
        if not lhs < rhs:
            ok = False
        if rhs > 0:
            worst = max(worst, lhs / rhs)
    if detail:
        return ok, worst, A, [[bm(a, b) for b in range(2 * nu)] for a in range(2 * nu)]
    return ok


# ---------------- option-B Newton ----------------

def kitAt(Ks, i):
    return Ks[i] if 0 <= i < len(Ks) else Ks[0]


def jacS(K, k, nu, env, prog, out):
    O = ropsS(K)
    st = tslopes(O, k, nu, env, prog)
    return [tsget(O, nu, st, o)[1] for o in out]


def matmulS(K, n, A, B):
    res = []
    for i in range(n):
        row = []
        for j in range(n):
            acc = T.czero
            for l in range(n):
                a = getD(getD(A, i, []), l, None)
                if a is not None:
                    acc = T.cadd(K, acc, T.cmulS(K, a, getD(getD(B, l, []), j, T.czero)))
            row.append(acc)
        res.append(row)
    return res


def nsStep(K, n, J, Y):
    JY = matmulS(K, n, J, Y)
    Z = [[T.csub(K, T.ccst(K, 2 if i == j else 0, 0), getD(getD(JY, i, []), j, T.czero)) for j in range(n)] for i in range(n)]
    return matmulS(K, n, [[y for y in row] for row in Y], Z)


def centreStep(Ks, k, nu, pc, h, prog, out, Y0, X, i):
    K = kitAt(Ks, i)
    XT = [T.ccast(kitAt(Ks, nsub(i, 1)), K, x) for x in X]
    O = ropsS(K)
    V = tvalues(O, parEnv(K, pc, h) + XT, prog)
    F = [tget(O, V, o) for o in out]
    res = []
    for a in range(nu):
        acc = T.czero
        for j in range(nu):
            acc = T.cadd(K, acc, T.cmulS(K, T.ccast(kitAt(Ks, 0), K, getD(getD(Y0, a, []), j, T.czero)), getD(F, j, T.czero)))
        res.append(T.csub(K, getD(XT, a, T.czero), acc))
    return res


def ysched(ydeg, fuel, m):
    out = []
    while fuel > 0 and m < ydeg:
        m = min(2 * m + 1, ydeg)
        out.append(m)
        fuel -= 1
    return out


def newton(Ks, k, nu, cdeg, ydeg, pc, h, x0, y0, prog, out):
    K0 = kitAt(Ks, 0)
    X0 = [(T.pconst(K0, x[0]), T.pconst(K0, x[1])) for x in x0]
    Y0 = [[(T.pconst(K0, y[0]), T.pconst(K0, y[1])) for y in row] for row in y0]
    X = X0
    for i in range(cdeg):
        X = centreStep(Ks, k, nu, pc, h, prog, out, Y0, X, i + 1)
    KY = kitAt(Ks, ydeg)
    J = jacS(KY, k, nu, parEnv(KY, pc, h) + [T.ccast(kitAt(Ks, cdeg), KY, x) for x in X], prog, out)
    Yq, cur = Y0, 0
    for m in ysched(ydeg, 8, 0):
        Km = kitAt(Ks, m)
        Jm = [[None if z is None else T.ccast(KY, Km, z) for z in row] for row in J]
        Yq = nsStep(Km, nu, Jm, [[T.ccast(kitAt(Ks, cur), Km, y) for y in row] for row in Yq])
        cur = m
    return X, Yq
