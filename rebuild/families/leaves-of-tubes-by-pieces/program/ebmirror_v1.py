import nkmirror_v1 as K
BND = 1 << 200
gone = (1, 0, 0)


def gmul(a, b): return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0], a[2] + b[2])


def gpw(a, n):
    r = gone
    for _ in range(n):
        r = gmul(r, a)
    return r


def guc(c, j): return (K.gZ(c.ucR, j), K.gZ(c.ucI, j), 64)
def grho(c, k): return (K.gN(c.rhoC, k), 0, 64)
def gmass(c, m): return gmul(gmul(gpw(grho(c, 0), m[0]), gpw(grho(c, 1), m[1])), gpw(grho(c, 2), m[2]))


def gus(c, e):
    if not e:
        return gone
    return gmul(guc(c, e[0]), gus(c, e[1:]))


def gcut(a):
    if a[2] <= 128:
        return a
    q = 1 << (a[2] - 128)
    return (a[0] // q, a[1] // q, 128)


def gOK(a):
    q = 1 << K.nsub(a[2], 128); g = gcut(a)
    return (a[2] <= 128 or (a[0] % q == 0 and a[1] % q == 0)) and abs(g[0]) < BND and abs(g[1]) < BND


def mexp(c, m): return K.z3add(K.z3add(K.z3smul(m[0], K.rowZ3(c.G, 0)), K.z3smul(m[1], K.rowZ3(c.G, 1))), K.z3smul(m[2], K.rowZ3(c.G, 2)))


def uexp(c, e):
    r = K.Z0
    for j in reversed(e):
        r = K.z3add(K.rowZ3(c.E, j), r)
    return r


def texp(c, t): return K.z3add(mexp(c, t[1]), uexp(c, t[2]))


def minE(c, ts):
    if not ts:
        return K.Z0
    r = texp(c, ts[-1])
    for t in reversed(ts[:-1]):
        r = K.z3min(texp(c, t), r)
    return r


def scT(c, f, mn, t): return (gmul(gmul((t[0][0], t[0][1], 0), f), gmul(gmass(c, t[1]), gus(c, t[2]))), K.z3nat(K.z3sub(texp(c, t), mn)), tuple(t[2]))


def scaleRow(c, f, w):
    lam, a, b, a1, b1 = f
    if w[0] == 'S':
        mn = minE(c, w[1])
        return ('S', [scT(c, (lam, 0, 64), mn, t) for t in w[1]])
    _, R, ts, zs = w
    mo, mz = minE(c, ts), minE(c, zs)
    q0 = K.z3add(K.z3smul(3, K.rowZ3(c.E, R)), K.z3smul(2, mo)); zE = K.z3smul(2, mz); M = K.z3min(q0, zE)
    return ('P', gmul((lam * 4 ** b, 0, 64 + 2 * a), gpw(guc(c, R), 3)), K.z3nat(K.z3sub(q0, M)), R, [scT(c, (2 ** a, 0, b), mo, t) for t in ts],
            (lam * 4 ** b1, 0, 64 + 2 * a1), K.z3nat(K.z3sub(zE, M)), [scT(c, (2 ** a1, 0, b1), mz, t) for t in zs])


def gP(a):
    g = gcut(a)
    return (K.pconstInt(g[2], g[0]), K.pconstInt(g[2], g[1]))


def prP(A, eta, e, a):
    for j in e:
        a = A.mul(a, K.getD(eta, j, K.CZERO))
    return a


def stP(A, P, eta, t): return A.mulR(K.xmon(A, P, t[1]), prP(A, eta, t[2], gP(t[0])))


def sumP(A, P, eta, ts):
    acc = K.CZERO
    for t in ts:
        acc = K.cadd(A.L, acc, stP(A, P, eta, t))
    return acc


def rowP(A, P, eta, r):
    if r[0] == 'S':
        return sumP(A, P, eta, r[1])
    _, cR, q, R, ts, cz, zq, zs = r
    O = sumP(A, P, eta, ts); Z = sumP(A, P, eta, zs)
    return K.csub(A.L, A.mul(A.mul(stP(A, P, eta, (cR, q, (R, R))), K.getD(eta, R, K.CZERO)), A.mul(O, O)), A.mul(stP(A, P, eta, (cz, zq, ())), A.mul(Z, Z)))


def rem(l, e):
    if not e:
        return []
    r = [(e[0],) + x for x in rem(l, e[1:])]
    return ([tuple(e[1:])] if e[0] == l else []) + r


def dTs(l, ts): return [(t[0], t[1], e) for t in ts for e in rem(l, tuple(t[2]))]


def twoP(A, P, eta, x, ds): return K.CZERO if not ds else K.cmulSmall(A.L, 2, A.mul(x, sumP(A, P, eta, ds)))


def drowP(A, P, eta, r):
    if r[0] == 'S':
        return [sumP(A, P, eta, dTs(l, r[1])) for l in range(10)]
    _, cR, q, R, ts, cz, zq, zs = r
    O = sumP(A, P, eta, ts); Q = stP(A, P, eta, (cR, q, (R, R))); QO = A.mul(A.mul(Q, K.getD(eta, R, K.CZERO)), O); Q3 = K.cmulSmall(A.L, 3, A.mul(Q, A.mul(O, O)))
    ZZ = A.mul(stP(A, P, eta, (cz, zq, ())), sumP(A, P, eta, zs))
    return [K.csub(A.L, K.cadd(A.L, Q3 if l == R else K.CZERO, twoP(A, P, eta, QO, dTs(l, ts))), twoP(A, P, eta, ZZ, dTs(l, zs))) for l in range(10)]


def allT(r): return r[1] if r[0] == 'S' else [(r[1], r[2], (r[3], r[3]))] + list(r[4]) + [(r[5], r[6], ())] + list(r[7])


def mxOf(srows):
    m = [0, 0, 0]
    for r in srows:
        for t in allT(r):
            m = [max(x, y) for x, y in zip(m, t[1])]
    return tuple(m)


def wf(srows, mx): return all(gOK(t[0]) and all(x <= y for x, y in zip(t[1], mx)) and all(j < 10 for j in t[2]) for r in srows for t in allT(r))


def stages(c, srows, mx):
    A6, A2 = K.lanes()
    P6 = K.powTabs(A6, c, mx); res = [rowP(A6, P6, K.etaC(c), r) for r in srows]
    eb = K.etaB(c); P2 = K.powTabs(A2, c, mx); jac = [drowP(A2, P2, eb, r) for r in srows]
    return res, eb, jac


def check(c, srows, mx, diag=None, res=None):

    A6, A2 = K.lanes()
    if res is None:
        P6 = K.powTabs(A6, c, mx); res = [rowP(A6, P6, K.etaC(c), r) for r in srows]
    eb = K.etaB(c); P2 = K.powTabs(A2, c, mx); jac = [drowP(A2, P2, eb, r) for r in srows]
    if not all(K.cpmOk(r) for r in res) or not all(K.cpmOk(x) for x in eb) or not all(K.cpmOk(x) for r in jac for x in r):
        return False, res
    return K.checkEndKrawN(K.LK, K.mask(K.LK), 64, [K.resMag(r) for r in res], jac, K.yS(c.ys), c.rd, c.ell, diag), res
