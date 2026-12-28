#!/usr/bin/env python3
"""htwo_twin_v11.py: EXACT whole-number copy of the Lean check LBHCNK.Q2.qChk6 (modules LBHCNK.HTwoDefV1 to V6), kill kind Q2 with two heavy bodies, and the search for its data.
As version 8 (T1 or H per sign pattern) and WIDE ROOTS (De = 0: both roots of a light body in one disc, where it is near the line of the heavy pair).  RATIO FROM THE FORCES (big = 2, function kapQ): where the light bodies nearly coincide (x0 - x1) / (z0 - z1) comes from the difference of their force equations; uniform to m1/m2 = 0.  MODEZ=1: experiment without Lean counterpart (light body near the centre of mass).
Function names as in Lean.  search(c) -> (D or None, why);  qchk(c, D) -> bool (exact copy, independent of the search);  lean(D) -> Lean term of type LBHCNK.Q2.QDat6"""
import sys, os, math, cmath
sys.dont_write_bytecode = True; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import e71_twin_v1 as E
K = E.K; S = 1 << 64; AL = K.lanes()[1]; L = AL.L; M256 = (1 << 256) - 1; BND = 1 << 200; CNT = [0]; LAST = {}


class Fail(Exception):
    """reason and the quantities whose variation decides the next cut"""
    def __init__(s, why, q=()): super().__init__(why); s.q = list(q)


# ---- DiscV1 ----
strip1 = lambda x: (x[0], x[1], x[2], 0, x[4], x[5])
strip = lambda a: (strip1(a[0]), strip1(a[1]))
md = lambda m, k: max(m, k) + min(m, k) // 2 + 1
cok = lambda x: x[0][0][5] and x[0][1][5]
e1 = lambda x: x[3] // (1 << (x[2] - 64)) + 1 if x[2] >= 64 else x[3] << (64 - x[2])
e64 = lambda a: md(e1(a[0]), e1(a[1]))
SC = {}
def msup(a):
    k = id(a); v = SC.get(k)
    if v is None or v[0] is not a:
        m, n = (K.pmagAtSWAR(L, AL.sg, AL.d1, 80, p) for p in a); v = SC[k] = (a, md(m, n) // 65536 + 1)
        if len(SC) > 200000: SC.clear()
    return v[1]
BAD = (((0, 0, 0, 0, 0, False), (0, 0, 0, 0, 0, False)), 0)
qlift = lambda a: (strip(a), e64(a))
def qmul(x, y):
    CNT[0] += 1; P = AL.mul(x[0], y[0]); return (strip(P), (msup(x[0]) * y[1] + msup(y[0]) * x[1] + x[1] * y[1]) // S + e64(P) + 1)
def qadd(x, y): return (K.cadd(L, x[0], y[0]), x[1] + y[1])
def qsub(x, y): return (K.csub(L, x[0], y[0]), x[1] + y[1])
ER = (0, 0, 64, 1, 0, True)
cE = lambda v: K.padd(L, K.pconstInt(64, v), ER)
def qcst(z): return qlift((cE(z[0]), cE(z[1]))) if abs(z[0]) < BND and abs(z[1]) < BND else BAD
qwid = lambda x, e: (x[0], x[1] + e)
qcen = lambda x: (x[0], 0)
qsup = lambda x: msup(x[0]) + x[1]
ONE = qcst((S, 0)); ZERO = qcst((0, 0))
def ab2(a): x, y = (a[0], K.PZERO), (a[1], K.PZERO); return K.cadd(L, AL.mul(x, x), AL.mul(y, y))
def qab2(x): m = ab2(x[0]); return (strip(m), (2 * msup(x[0]) * x[1] + x[1] * x[1]) // S + e64(m) + 1)
def tOK(P, Q): return cok(P) and cok(Q) and qnz(qsub(qab2(P), qab2(Q)), 0)   # |P| <> |Q|
cab = lambda z: md(abs(z[0]), abs(z[1]))
k1 = lambda x: ((x[0] & M256) - (x[1] & M256)) // (1 << (x[2] - 64)) if x[2] >= 64 else ((x[0] & M256) - (x[1] & M256)) << (64 - x[2])
k0 = lambda x: (k1(x[0][0]), k1(x[0][1]))
def cinv(z):
    d = z[0] * z[0] + z[1] * z[1]
    return (0, 0) if d == 0 else (z[0] * (1 << 128) // d, -(z[1] * (1 << 128) // d))
def qinvA(c, T, t):
    if not cok(T) or 2 * t >= S: return BAD
    return qwid(qmul(qcst(c), qadd(qadd(ONE, T), qmul(T, T))), cab(c) * (t * t * t // (S * S) + 1) // (S - t) + 1)
def qinv(x): c = cinv(k0(x)); T = qsub(ONE, qmul(x, qcst(c))); return qinvA(c, T, qsup(T))
HF = qcst((S // 2, 0)); TE = qcst((3 * S // 8, 0))
def qrsq(x, y):
    T = qsub(ONE, qmul(qmul(qcst(y), qcst(y)), x)); t = qsup(T)
    if not cok(T) or 2 * t >= S: return BAD
    return qwid(qmul(qcst(y), qadd(qadd(ONE, qmul(HF, T)), qmul(TE, qmul(T, T)))), cab(y) * (3 * (t * t * t // (S * S) + 1)) // (2 * S) + 1)
def nzp(x): z = k0(x); n = cab(z); u = (z[0] * S // n, -(z[1] * S // n)); k = (z[0] * z[0] + z[1] * z[1]) // n; return u, k, qsub(qmul(qcst(u), x), qcst((k, 0)))
def qnz(x, e): u, k, d = nzp(x); return bool(cok(d) and qsup(d) + cab(u) * e // S + 1 < k)
def low(x):
    """largest e with qnz(x, e) (or -1)"""
    u, k, d = nzp(x); r = k - qsup(d) - 2
    if not cok(d) or r < 0: return -1
    e = r * S // cab(u) + 1
    while e >= 0 and not qnz(x, e): e -= max(1, e >> 60)
    return e


# ---- HTwoDefV1, 1 ----
T1 = [(S, [], [])]; tr = lambda k: [(S, [k], [])]; tu = lambda k: [(S, [], [k])]; tdd = lambda i, j: [(S, [], [i, j])]; tp = lambda i, j: [(S, [], []), (S, [], [i, j])]
TA1 = [(S, [], []), (S, [0], []), (S, [], [0, 1]), (S, [0], [0, 1])]


class Ct:
    """term sums of one certificate"""
    def __init__(s, c):
        s.c = c; s.s = E.Tw(c); s.X = {}; s.IP = {}
        s.base = all(p[0][5] and p[1][5] for p in s.s.eta) if not isinstance(s.s.eta, dict) else True
    def gen0(s, l, K_, F, mx):
        for t in l:
            te = s.s.te(t)
            if any(F[i] > te[i] or te[i] - F[i] > mx[i] for i in range(3)): return BAD
        b = s.s.sum(dict(K=K_, F=F, mx=mx), l); return BAD if b is None or not s.base else qlift(b)
    def xq(s, i): return s.gen0(T1, S, (-1, 0, 0), (1, 0, 0)) if i == 0 else s.gen0(T1, S, (0, -1, 0), (0, 1, 0))
    def xn(s, n): return s.gen0(T1, S, (0, 0, -n), (0, 0, n))
    def ipw(s, i, n):
        if (i, n) not in s.IP: s.IP[i, n] = qinv(s.xq(i)) if n == 1 else qmul(s.ipw(i, n - 1), s.ipw(i, 1))
        return s.IP[i, n]
    def gen(s, l, K_, g):
        te = [s.s.te(t) for t in l]; F = (min([g[0]] + [t[0] for t in te]), min([g[1]] + [t[1] for t in te]), g[2]); mx = (max([F[0]] + [t[0] for t in te]) - F[0], max([F[1]] + [t[1] for t in te]) - F[1], max([g[2]] + [t[2] for t in te]) - g[2])
        x = s.gen0(l, K_, F, mx); m, n = g[0] - F[0], g[1] - F[1]
        if m: x = qmul(x, s.ipw(0, m))
        if n: x = qmul(x, s.ipw(1, n))
        return x
    def rat(s, l, k): return s.gen(l, s.c['rhoC'][k], s.s.row('G', k))
    def val(s, l, n): return s.gen(l, S, (0, 0, n))


def base(c):
    e = Ct(c); n = max(0, e.s.row('E', 4)[2]); p23 = qadd(ONE, e.val(tdd(2, 3), 0)); Q = {}
    a0, a1, a2, v = e.rat(T1, 2), e.rat(tr(0), 2), e.rat(tr(1), 2), e.rat(T1, 0)
    iM = qinv(qadd(qadd(qadd(a0, a1), a2), ONE)); w1 = qinv(qadd(ONE, v)); i2 = qinv(qadd(ONE, a2)); ep = qmul(qadd(a0, a1), iM); i1 = qinv(qsub(ONE, ep)); w0 = qmul(v, w1)
    Q.update(a0=a0, a1=a1, a2=a2, w0=w0, w1=w1, ep=ep, i1=i1, ka=qadd(ONE, qmul(ep, i1)), mu2=qmul(a2, iM), mu3=iM, s2=qmul(a2, i2), s3=i2, ww=qmul(w0, w1))
    r = e.val(tu(9), 0); g = qinv(p23); R = qadd(ONE, qmul(qsub(qmul(g, g), ONE), qinv(qadd(qadd(ONE, r), qmul(r, r))))); q = qmul(p23, R); r01 = e.val(tu(4), n)
    Q.update(R02=e.val(tu(5), 0), R03=e.val(tu(6), 0), R12=e.val(tu(7), 0), R13=e.val(tu(8), 0), p02=e.val(tp(0, 2), 0), p03=e.val(tp(0, 3), 0), p12=e.val(tp(1, 2), 0), p13=e.val(tp(1, 3), 0),
             R=R, iR=qinv(R), N23=qmul(qmul(q, q), p23), r01=r01, ir=qinv(r01), A1=qmul(e.rat(TA1, 2), iM), S=e.xn(n), n=n)
    return Q


# ---- 2 ----
def qf(m, R, F, F3): return qsub(qadd(qmul(F, qsub(ONE, m)), qmul(F3, m)), qmul(qmul(R, m), qsub(ONE, m)))
def nwt(R, F, F3, C, m): return qcen(qsub(m, qmul(qf(m, R, F, F3), qcen(qinv(qsub(qmul(R, qadd(m, m)), C))))))
rtest = lambda a, t, De, r: 2 * r + a < De and t * S <= r * (De - r - a)
def rt0(R, iR, F, F3, z1, z2):
    C = qsub(qadd(F, R), F3); ms = []
    for z in (z1, z2):
        m = qcen(qcst(z))
        for _ in range(3): m = nwt(qcen(R), qcen(F), qcen(F3), qcen(C), m)
        ms.append(m)
    a = qsub(qsub(qmul(C, iR), ms[0]), ms[1]); return a, qmul(qf(ms[0], R, F, F3), iR), qmul(qf(ms[1], R, F, F3), iR), ms[0], ms[1]
def rt3(a, t1, t2, m1, m2, d):
    return (cok(a) and cok(t1) and cok(t2) and qnz(qsub(m1, m2), d['De']) and rtest(qsup(a), qsup(t1), d['De'], d['r1']) and rtest(qsup(a), qsup(t2), d['De'], d['r2']), qwid(m1, d['r1']), qwid(m2, d['r2']))
cx = lambda x: complex(k0(x)[0] / S, k0(x)[1] / S)
dy = lambda z: (round(complex(z).real * S), round(complex(z).imag * S))
HALF = qcst((S // 2, 0))
def rtW(R, iR, F, F3, rho): c = qmul(qmul(qsub(qadd(F, R), F3), iR), HALF); q = qsub(qmul(c, c), qmul(F, iR)); return (cok(q) and qsup(q) * S <= rho * rho, qwid(c, rho), qwid(c, rho)), q
def rt(R, iR, F, F3, d): return rtW(R, iR, F, F3, d['r1'])[0] if d['De'] == 0 else rt3(*rt0(R, iR, F, F3, d['z1'], d['z2']), d)
def rdat5(R, iR, F, F3):
    try: return rdat(R, iR, F, F3)
    except Fail as ex:
        if 'double root' not in str(ex) and 'model' not in str(ex): raise
        c, q = rtW(R, iR, F, F3, 0)
        if not (cok(q) and cok(c[1])): raise
        rho = math.isqrt(qsup(q) * S) + 1; d = dict(z1=(0, 0), z2=(0, 0), De=0, r1=rho, r2=0); LAST['wide'] = LAST.get('wide', 0) + 1; return d, rtW(R, iR, F, F3, rho)[0]
def rdat(R, iR, F, F3):
    C = cx(F) + cx(R) - cx(F3); s = cmath.sqrt(C * C - 4 * cx(R) * cx(F)); z1, z2 = dy((C + s) / (2 * cx(R))), dy((C - s) / (2 * cx(R))); o = rt0(R, iR, F, F3, z1, z2); a, t1, t2, m1, m2 = o
    if not (cok(a) and cok(t1) and cok(t2)): raise Fail('positions: model', (R, F, F3))
    De = low(qsub(m1, m2)); a_ = qsup(a); rs = []
    for t in (t1, t2):
        t = qsup(t); b = De - a_
        if b <= 0 or b * b <= 4 * t * S: raise Fail('positions: double root %.2g / %.2g' % (t / S, (max(b, 0) / S) ** 2), (R, F, F3))
        r = (b - math.isqrt(b * b - 4 * t * S)) // 2 + 1
        while not rtest(a_, t, De, r) and 2 * r < b: r += r // 64 + 1
        if not rtest(a_, t, De, r): raise Fail('positions', (R, F, F3))
        rs.append(r)
    d = dict(z1=z1, z2=z2, De=De, r1=rs[0], r2=rs[1]); return d, rt3(a, t1, t2, m1, m2, d)


# ---- 3, 4 ----
def qdot(r, s):
    x = qmul(r[0], s[0])
    for i in range(1, 5): x = qadd(x, qmul(r[i], s[i]))
    return x
ndot = lambda r, s: sum(a * b for a, b in zip(r, s))
E5 = [[ONE if i == j else ZERO for j in range(5)] for i in range(5)]
q3 = lambda a: qadd(qadd(a, a), a)
q2 = lambda a: qadd(a, a)
av = lambda w0, w1, a, b: qadd(qmul(w0, a), qmul(w1, b))
qpzw = lambda p, Z, iW: qmul(qmul(p, Z), iW)
def sep(Q, Zr, z1, iw0):
    W = qmul(qmul(Q['S'], Q['r01']), qinv(Zr)); Z = qmul(qsub(qsub(Q['R02'], Q['R12']), qmul(z1, W)), iw0); iZ = qinv(Z); return qmul(qmul(Q['A1'], qmul(Z, Z)), Q['ir']), qmul(qmul(qmul(Q['A1'], Q['S']), Q['r01']), qmul(iZ, iZ))
def kapQ(Q, z0, z1, x0, x1):
    """kappa = (x0 - x1) / (z0 - z1) from the difference of the force equations of the light bodies: regular where they nearly coincide"""
    gd = lambda a, b: (lambda ab: qmul(qsub(ZERO, qmul(qadd(qadd(qmul(a, a), ab), qmul(b, b)), qmul(ab, ab))), qinv(qadd(a, b))))(qmul(a, b))
    m2, m3 = qmul(Q['mu2'], gd(qmul(Q['p02'], Q['R02']), qmul(Q['p12'], Q['R12']))), qmul(Q['mu3'], gd(qmul(Q['p03'], Q['R03']), qmul(Q['p13'], Q['R13']))); z13, x03 = qsub(z1, ONE), qsub(x0, Q['R']); u, v = qmul(m2, z1), qmul(m3, z13)
    B = qsub(qsub(qsub(ONE, qmul(Q['mu2'], Q['p02'])), qmul(Q['mu3'], Q['p03'])), Q['A1']); return qmul(qsub(B, qadd(qmul(u, x0), qmul(v, x03))), qinv(qadd(qmul(u, z1), qmul(v, z13))))
def geoA(Q, big, z0, z1, x0, x1):
    z03, z13, x03, x13 = qsub(z0, ONE), qsub(z1, ONE), qsub(x0, Q['R']), qsub(x1, Q['R']); iz0, iz1, ix0, ix1 = qinv(z0), qinv(z1), qinv(x0), qinv(x1); m02, m03, m12, m13 = qmul(Q['mu2'], Q['p02']), qmul(Q['mu3'], Q['p03']), qmul(Q['mu2'], Q['p12']), qmul(Q['mu3'], Q['p13'])
    u02, u03, u12, u13 = qpzw(Q['p02'], z0, ix0), qpzw(Q['p03'], z03, qinv(x03)), qpzw(Q['p12'], z1, ix1), qpzw(Q['p13'], z13, qinv(x13)); v02, v03, v12, v13 = qpzw(Q['p02'], x0, iz0), qpzw(Q['p03'], x03, qinv(z03)), qpzw(Q['p12'], x1, iz1), qpzw(Q['p13'], x13, qinv(z13))
    if big == 2: ka_ = kapQ(Q, z0, z1, x0, x1); A2, A3 = qmul(Q['A1'], qinv(ka_)), qmul(Q['A1'], ka_); Sz, Sw = ONE, ONE
    elif not big: A2, A3 = sep(Q, qsub(z0, z1), z1, ix0); Sz, Sw = ONE, Q['S']
    else: A3, A2 = sep(Q, qsub(x0, x1), x1, iz0); Sz, Sw = Q['S'], ONE
    y02, y03, y12, y13 = qmul(Q['mu2'], u02), qmul(Q['mu3'], u03), qmul(Q['mu2'], u12), qmul(Q['mu3'], u13); s2, s3 = Q['s2'], Q['s3']
    a0, a1, b0, b1, c0, c1 = qadd(m02, m03), qadd(m12, m13), qadd(y02, y03), qadd(y12, y13), qadd(qmul(Q['mu2'], v02), qmul(Q['mu3'], v03)), qadd(qmul(Q['mu2'], v12), qmul(Q['mu3'], v13))
    al0, al1, be0, be1, n0, n1 = qsub(qmul(m02, s3), qmul(m03, s2)), qsub(qmul(m12, s3), qmul(m13, s2)), qsub(qmul(y02, s3), qmul(y03, s2)), qsub(qmul(y12, s3), qmul(y13, s2)), u03, u13
    w0, w1, ep, ka = Q['w0'], Q['w1'], Q['ep'], Q['ka']; da, aa, db, ab, dc, ac, dn, an = qsub(a0, a1), av(w0, w1, a0, a1), qsub(b0, b1), av(w0, w1, b0, b1), qsub(c0, c1), av(w0, w1, c0, c1), qsub(n0, n1), av(w0, w1, n0, n1); dA = qadd(qadd(q2(ONE), av(w1, w0, a0, a1)), Q['A1']); wz, wW = qmul(Q['ww'], Sz), qmul(Q['ww'], Sw); ng = lambda x: qsub(ZERO, x)
    return [[qadd(q2(ONE), qmul(ka, aa)), qmul(wz, da), q3(ab), q3(qmul(wW, db)), q3(qmul(ep, av(w0, w1, be0, be1)))],
            [qmul(ka, da), qmul(Sz, dA), q3(db), q3(qadd(qmul(Sw, av(w1, w0, b0, b1)), A2)), q3(qmul(ep, qsub(be0, be1)))],
            [q3(qmul(ka, ac)), q3(qmul(wz, dc)), qadd(qsub(q2(ONE), q2(ep)), aa), qmul(wW, da), qmul(ep, av(w0, w1, al0, al1))],
            [q3(qmul(ka, dc)), q3(qadd(qmul(Sz, av(w1, w0, c0, c1)), A3)), da, qmul(Sw, dA), qmul(ep, qsub(al0, al1))],
            [ng(qadd(q2(Q['i1']), qmul(ka, av(w0, w1, Q['p03'], Q['p13'])))), ng(qmul(wz, qsub(Q['p03'], Q['p13']))), ng(q3(an)), ng(q3(qmul(wW, dn))), q3(qadd(qmul(qmul(ep, s2), an), qmul(Q['mu2'], Q['N23'])))]], wz


# ---- 5 ----
def finv(M):
    n = len(M); A = [[complex(x) for x in r] + [complex(i == j) for j in range(n)] for i, r in enumerate(M)]
    for i in range(n):
        p = max(range(i, n), key=lambda k: abs(A[k][i])); A[i], A[p] = A[p], A[i]
        if abs(A[i][i]) < 1e-13: return None
        q = A[i][i]; A[i] = [v / q for v in A[i]]
        for k in range(n):
            if k != i and A[k][i] != 0: f = A[k][i]; A[k] = [u - f * v for u, v in zip(A[k], A[i])]
    return [r[n:] for r in A]
def bound(cc, s, ts, T=()):
    U = [2 * a * s // S + 1 for a in cc]; X = [float(u) for u in U]
    for _ in range(300):
        Y = [(U[i] + sum(ts[i][k] / S * X[k] for k in range(5))) * (1 + 1e-6) + 16 for i in range(5)]
        if max(Y) > 1e12 * S: raise Fail('inverse %.2f' % (max(sum(r) for r in ts) / S), T)
        if all(a <= b * (1 + 1e-9) for a, b in zip(Y, X)): break
        X = Y
    X = [int(v * 1.0001) + 64 for v in X]
    if not bndok(cc, s, X, [ndot(r, X) // S + 1 for r in ts]): raise Fail('inverse (%.2f)' % (max(sum(r) for r in ts) / S), T)
    return X
bndok = lambda cc, s, X, Er: all(2 * cc[i] * s // S + 1 + Er[i] < X[i] for i in range(5))


B2 = (False, True); ng = lambda v: qsub(ZERO, v); sgq = lambda b, x: x if b else ng(x)
IX = lambda k0, k1, s0, s1: 8 * k0 + 4 * k1 + 2 * s0 + s1


def killZ(Q, z0, z1, x0, x1, k, d=None):
    """light body k near the centre of mass.  Data: big, rho (|1 / y_k| <= rho), y of the other light body, y3, C, X1, X2"""
    se = d is None; zc = qadd(qmul(Q['ep'], qadd(qmul(Q['w0'], z0), qmul(Q['w1'], z1))), Q['mu3']); X2, X3 = qsub(ZERO, zc), qsub(ONE, zc); xs, xo = (qsub(z0, zc), qsub(z1, zc)) if k == 0 else (qsub(z1, zc), qsub(z0, zc)); as_, ao = (Q['a0'], Q['a1']) if k == 0 else (Q['a1'], Q['a0'])
    if se:
        if abs(cx(xo)) < 1e-12 or abs(cx(X3)) < 1e-12: raise Fail('mode Z: other body', (xo, X3))
        d = dict(Z=k, big=0 if msup(qsub(z0, z1)[0]) >= msup(qsub(x0, x1)[0]) else 1, rho=math.isqrt(qsup(xs) * S) + 1, yo=dy(1 / cmath.sqrt(cx(xo))), y3=dy(1 / cmath.sqrt(cx(X3))))
    rho = d['rho']; yo, y3 = qrsq(xo, d['yo']), qrsq(X3, d['y3']); q = qmul(qinv(X2), Q['s3']); lam = qmul(qmul(ao, yo), q); Yo = qmul(qmul(yo, yo), yo); bc = qmul(qmul(y3, qsub(qinv(X3), qinv(X2))), Q['s3']); aq = qmul(as_, q)
    if not (cok(xs) and qsup(xs) * S <= rho * rho and all(cok(v) for v in (lam, Yo, bc, aq))):
        if se: raise Fail('mode Z: models', (xs, xo, X3))
        return False
    r2 = rho * rho // S + 1; r3 = rho * r2 // S + 1; B0 = qsup(aq) * r2 // S + 1; e0 = B0 + r3 * (qsup(lam) + qsup(bc)) // S + 1; e1 = B0 + r3 * (qsup(Yo) + qsup(lam) + qsup(bc)) // S + 1; g = (qwid(ONE, e0), qwid(ZERO, e1)); g = g if k == 0 else (g[1], g[0])
    o = kill_(Q, z0, z1, x0, x1, dict(d) if not se else None, True, 0, gz=g, big=d['big'])
    if not se: return o
    o.update(Z=k, rho=rho, yo=d['yo'], y3=d['y3'], big=d['big']); return o


def kill(Q, z0, z1, x0, x1, d=None):
    if d is not None: return killZ(Q, z0, z1, x0, x1, d['Z'], d) if 'Z' in d else killY(Q, z0, z1, x0, x1, d)
    zc = qadd(qmul(Q['ep'], qadd(qmul(Q['w0'], z0), qmul(Q['w1'], z1))), Q['mu3']); xi = [qsub(z0, zc), qsub(z1, zc)]; small = [cok(x) and abs(cx(x)) < .06 for x in xi]; err = None
    if not all(cok(x) for x in xi): raise Fail('centre of mass', xi)
    try: return killY(Q, z0, z1, x0, x1)
    except Fail as ex: err = ex
    for k in (0, 1):
        if small[k] and os.environ.get('MODEZ'):   # mode Z is not in the Lean check
            try: return killZ(Q, z0, z1, x0, x1, k)
            except Fail as ex: err = Fail('mode Z: ' + str(ex), ex.q)
    raise err


def killY(Q, z0, z1, x0, x1, d=None):
    """d = None: search the data (raises Fail); else check them (bool).  Data: y0..y3, ex (c2 = +-1 excluded by the size of the light terms, else by 32 modulus tests), tm = 16 bits (1 = pattern impossible by T1), and for the other patterns the H data"""
    zc = qadd(qmul(Q['ep'], qadd(qmul(Q['w0'], z0), qmul(Q['w1'], z1))), Q['mu3']); xi = [qsub(z0, zc), qsub(z1, zc), qsub(ZERO, zc), qsub(ONE, zc)]; se = d is None
    if se:
        d = {}
        for i in range(4):
            if abs(cx(xi[i])) < 1e-12: raise Fail('body %d at the centre of mass' % i, xi)
            d['y%d' % i] = dy(1 / cmath.sqrt(cx(xi[i])))
    y = [qrsq(xi[i], d['y%d' % i]) for i in range(4)]; t0, t1, h2 = qmul(Q['a0'], y[0]), qmul(Q['a1'], y[1]), qmul(Q['a2'], y[2])
    if not all(cok(v) for v in y + [t0, t1, h2]):
        if se: raise Fail('square roots', xi)
        return False
    i2 = qinv(h2); r32 = qmul(y[3], i2); li = qsup(t0) + qsup(t1); w = li * qsup(i2) // S + 1; near = lambda: cok(i2) and qnz(qadd(r32, ONE), w) and qnz(qsub(r32, ONE), w)
    def far():   # c2 = +-1: 32 modulus tests
        for s2 in (True, False):
            b = qadd(y[3], sgq(s2, h2))
            for k0 in B2:
                for k1 in B2:
                    for s0 in (True, False):
                        for s1 in (True, False):
                            u, v = sgq(s0, t0), sgq(s1, t1); P = b if k0 else qadd(b, u); P = P if k1 else qadd(P, v); R = qadd(u, v) if k0 and k1 else u if k0 else v if k1 else ZERO
                            if not tOK(P, R): return False
        return True
    if se: d['ex'] = near()
    if not (near() if d['ex'] else far()):
        if se: raise Fail('T1 of the heavy pair', y + [t0, t1])
        return False
    def PQ(k0, k1, s0, s1): u, v = sgq(s0, t0), sgq(s1, t1); P = y[3] if k0 else qadd(y[3], u); P = P if k1 else qadd(P, v); R = qsub(h2, u) if k0 else h2; R = qsub(R, v) if k1 else R; return P, R
    PT = [(k0, k1, s0, s1) for k0 in B2 for k1 in B2 for s0 in B2 for s1 in B2]
    if se: d['tm'] = sum(1 << IX(*q) for q in PT if tOK(*PQ(*q)))
    for q in PT:
        if d['tm'] >> IX(*q) & 1 and not tOK(*PQ(*q)): return False
    if d['tm'] == 65535: d['worst'] = 9e9; return d if se else True
    if not d['ex']:
        if se: raise Fail('T1 of the heavy pair (H needs it near)', y + [t0, t1])
        return False
    if not se: return kill_(Q, z0, z1, x0, x1, dict(d), d['sg'], d['tm'])
    best = None; err = None
    for bg in (None, 2):
        if best is not None: break
        for sg in (True, False) if bg is None else (False, True):
            try: o = kill_(Q, z0, z1, x0, x1, None, sg, d['tm'], big=bg)
            except Fail as ex:
                if err is None or str(ex).startswith('H'): err = ex
                if not str(ex).startswith('H'): break
                continue
            if best is None or o['worst'] > best['worst']: best = o
            if best['worst'] >= 1.5: break
    if best is None: raise err
    return dict(best, ex=True, tm=d['tm'])


def kill_(Q, z0, z1, x0, x1, d, sg, tm, gz=None, big=None):
    zc = qadd(qmul(Q['ep'], qadd(qmul(Q['w0'], z0), qmul(Q['w1'], z1))), Q['mu3']); xi = [qsub(z0, zc), qsub(z1, zc), qsub(ZERO, zc), qsub(ONE, zc)]; se = d is None
    if se:
        d = dict(sg=sg, big=0 if msup(qsub(z0, z1)[0]) >= msup(qsub(x0, x1)[0]) else 1)
        if gz is None:
            for i in range(4): d['y%d' % i] = dy(1 / cmath.sqrt(cx(xi[i])))
        if big is not None: d['big'] = big
    A, wz = geoA(Q, d['big'], z0, z1, x0, x1)
    if gz is None:
        y = [qrsq(xi[i], d['y%d' % i]) for i in range(4)]; ay0, ay1 = qmul(Q['a0'], y[0]), qmul(Q['a1'], y[1])
        if not all(cok(v) for v in y + [ay0, ay1]):
            if se: raise Fail('square roots', xi)
            return False
    if se:
        C0 = finv([[cx(v) for v in r] for r in A])
        if C0 is None or not all(cok(v) for r in A for v in r): raise Fail('matrix', xi + [z0, z1, x0, x1])
        d['C'] = [[dy(v) for v in r] for r in C0]
    Cq = [[qcst(z) for z in r] for r in d['C']]; AT = list(zip(*A)); T = [[qsub(E5[i][j], qdot(Cq[i], AT[j])) for j in range(5)] for i in range(5)];
    if gz is None:
        i2 = qinv(qmul(Q['a2'], y[2])); t0 = qmul(y[3], i2); li = qsup(ay0) + qsup(ay1); w = li * qsup(i2) // S + 1
        if not (cok(i2) and qnz(qadd(t0, ONE), w) and qnz(qsub(t0, ONE), w)):
            if se: raise Fail('T1 of the heavy pair', y + [ay0, ay1])
            return False
    e1_ = qsub(ONE, Q['ep']); ts = [[qsup(v) for v in r] for r in T];
    if gz is None:
        q = qmul(qinv(xi[2]), Q['s3']); cub = lambda v: qmul(qmul(v, v), v); lam = lambda w_, Y, a, v: qmul(qmul(a, v), q); Y0, Y1 = cub(y[0]), cub(y[1]); p0, p1 = lam(Q['w0'], Y0, Q['a0'], y[0]), lam(Q['w1'], Y1, Q['a1'], y[1]); bc = qmul(qmul(y[3], qsub(qinv(xi[3]), qinv(xi[2]))), Q['s3']); th = qwid(t0, w)
    if not (cok(e1_) and all(cok(v) for r in T for v in r)):
        if se: raise Fail('matrix', xi + [z0, z1, x0, x1])
        return False
    c2, c3 = [cab(r[2]) for r in d['C']], [cab(r[3]) for r in d['C']]
    if se: d['X1'], d['X2'] = bound(c2, qsup(e1_), ts, [v for r in T for v in r]), bound(c3, S, ts, [v for r in T for v in r])
    E1, E2 = ([ndot(r, d[x]) // S + 1 for r in ts] for x in ('X1', 'X2'))
    if not (bndok(c2, qsup(e1_), d['X1'], E1) and bndok(c3, S, d['X2'], E2)): return False
    # response of the single light bodies: K_ij = l_i^T A^-1 u_j, l_0 = (1, w1 Sz, 0..), l_1 = (1, -w0 Sz, 0..), u_0 = (0, 0, 2 e1 w0, 2, 0), u_1 = (0, 0, 2 e1 w1, -2, 0)
    Sz = Q['S'] if d['big'] == 1 else ONE; w0, w1 = Q['w0'], Q['w1']
    if sg:
        lz = [qmul(w1, Sz), qsub(ZERO, qmul(w0, Sz))]; pp = [q2(qmul(e1_, w0)), q2(qmul(e1_, w1))]; tw = [q2(ONE), qsub(ZERO, q2(ONE))]; Lr = [[qadd(Cq[0][k], qmul(lz[i], Cq[1][k])) for k in range(5)] for i in (0, 1)]; ell = [[ONE, lz[i], ZERO, ZERO, ZERO] for i in (0, 1)]
    else: pp = [q2(e1_), ZERO]; tw = [ZERO, q2(ONE)]; Lr = [Cq[0], Cq[1]]; ell = [E5[0], E5[1]]
    Mi = [[qsub(ell[i][j], qdot(Lr[i], AT[j])) for j in range(5)] for i in (0, 1)]
    Yc = [[qadd(qmul(Cq[k][2], pp[j]), qmul(Cq[k][3], tw[j])) for k in range(5)] for j in (0, 1)]; u_ = [[ZERO, ZERO, pp[j], tw[j], ZERO] for j in (0, 1)]; Rj = [[qsub(u_[j][k], qdot(Yc[j], A[k])) for k in range(5)] for j in (0, 1)]; CR = [[qdot(Rj[j], Cq[k]) for k in range(5)] for j in (0, 1)]
    if not all(cok(v) for r in Mi for v in r):
        if se: raise Fail('matrix', [v for r in T for v in r])
        return False
    kij = lambda i, j: qadd(qadd(qadd(Yc[j][0], qmul(lz[i], Yc[j][1])) if sg else Yc[j][i], qdot(Lr[i], Rj[j])), qdot(Mi[i], CR[j])); K00, K01, K10, K11 = kij(0, 0), kij(0, 1), kij(1, 0), kij(1, 1); rs = [[ndot([qsup(v) for v in Mi[i]], [ts[k][m] for k in range(5)]) // S + 1 for m in range(5)] for i in (0, 1)]
    if not (cok(w0) and cok(w1) and cok(wz)): return False
    E10, E20, E11, E21 = ndot(rs[0], E1) // S + 1, ndot(rs[0], E2) // S + 1, ndot(rs[1], E1) // S + 1, ndot(rs[1], E2) // S + 1; worst = [9e9]
    if sg: KA, KB, KC = qmul(w0, K00), qadd(qmul(w0, K01), qmul(w1, K10)), qmul(w1, K11); sw0, sw1 = qsup(w0), qsup(w1)
    else: KA, KB, KC = K00, qadd(K01, qmul(wz, K10)), qmul(wz, K11); sw0, sw1 = S, qsup(wz)
    def pat(g0, g1):
        if not (cok(g0) and cok(g1)): return False
        n0, n1 = qsup(g0), qsup(g1); G, D = ((sw0 * n0 + sw1 * n1) // S + 1, n0 + n1) if sg else (n0, n1); er = ((sw0 * n0 // S + 1) * ((E10 * G + E20 * D) // S + 1) + (sw1 * n1 // S + 1) * ((E11 * G + E21 * D) // S + 1)) // S + 1
        h = qadd(qmul(g0, qadd(qmul(KA, g0), qmul(KB, g1))), qmul(qmul(KC, g1), g1)); ok = qnz(h, er)
        if se:
            u, k, df = nzp(h); worst[0] = min(worst[0], (k - qsup(df)) / er)
            if not ok: raise Fail('H %.2f (|h| %.3g, spread %.3g, error %.3g)' % ((k - qsup(df)) / er, k / S, qsup(df) / S, er / S), (h,) if qsup(df) > er else [v for r in T for v in r])
        return ok
    if gz is not None: ok = pat(*gz); d['worst'] = worst[0]; return d if se else ok
    if not sg: p0, p1 = qadd(qmul(w0, Y0), p0), qadd(qmul(w1, Y1), p1)   # mean and difference: p_k = w_k Y_k + l_k
    tp0, tY0, tp1, tY1 = qmul(th, p0), qmul(th, Y0), qmul(th, p1), qmul(th, Y1); ok = True
    for k0 in B2:
        for k1 in B2:
            for s0 in (True, False):
                for s1 in (True, False):
                    if tm >> IX(k0, k1, s0, s1) & 1: continue
                    a, b = sgq(s0, tp0 if k0 else p0), sgq(s1, tp1 if k1 else p1); u, v = sgq(s0, tY0 if k0 else Y0), sgq(s1, tY1 if k1 else Y1); m = qsub(qadd(a, b), bc); ok = ok and (pat(qadd(u, m), qadd(v, m)) if sg else pat(m, qsub(u, v)))
    d['worst'] = worst[0]; return d if se else ok


def ochk(Q, z0, z1, o0, o1, d):
    if d is None: return qnz(qsub(qmul(qsub(z0, z1), qmul(Q['R'], qsub(o0, o1))), qmul(Q['r01'], Q['S'])), 0)
    return kill(Q, z0, z1, qmul(Q['R'], o0), qmul(Q['R'], o1), d)


def search(c):
    LAST.clear(); CNT[0] = 0
    try:
        Q = base(c)
        for k, v in Q.items():
            if k != 'n' and not cok(v): raise Fail('model of ' + k, [w for j, w in Q.items() if j != 'n' and cok(w)])
        d0, r = rdat5(Q['R'], Q['iR'], Q['R02'], Q['R03']); d1, s = rdat5(Q['R'], Q['iR'], Q['R12'], Q['R13']); D = dict(r0=d0, r1=d1); worst = 9e9; n = 0
        if not (r[0] and s[0]): raise Fail('positions')
        for i in (0, 1):
            for j in (0, 1):
                a = (Q, r[1 + i], s[1 + j], r[2 - i], s[2 - j]); D['o%d%d' % (i, j)] = None
                if ochk(*a, None): continue
                n += 1
                if n > 2 and not (d0['De'] == 0 or d1['De'] == 0): raise Fail('pairings of the positions')
                same = [D[k] for k in ('o%d%d' % (0 if d0['De'] == 0 else i, 0 if d1['De'] == 0 else j),) if k in D and D[k] is not None]
                D['o%d%d' % (i, j)] = o = same[0] if same else kill(Q, a[1], a[2], qmul(Q['R'], a[3]), qmul(Q['R'], a[4])); LAST[i, j] = o['worst']; worst = min(worst, o['worst'])
        D['value'] = worst; return D, 'two heavy H'
    except Fail as ex: LAST['q'] = ex.q; return None, 'two heavy: ' + str(ex)


def axes():
    """variation of the quantities of the last failure along the three axes, each relative to its size"""
    w = [0.0] * 3; D1 = K.digit1(L)
    for x in LAST.get('q', ()):
        if not cok(x): continue
        z = max(1.0, sum(abs(v) for v in k0(x))); g = [0.0] * 3
        for p in x[0]:
            for t in K.MONOS[L.D]:
                if sum(t) == 0: continue
                k = L.w * K.pexp(L, t); v = abs(((p[0] >> k) & D1) - ((p[1] >> k) & D1)) * 2.0 ** (64 - p[2])
                for i in range(3):
                    if t[i]: g[i] += v
        for i in range(3): w[i] += g[i] / z
    return w


def qchk(c, D):
    Q = base(c)
    r, s = (rt(Q['R'], Q['iR'], Q[a], Q[b], d) for a, b, d in (('R02', 'R03', D['r0']), ('R12', 'R13', D['r1'])))
    return bool(r[0] and s[0] and all(ochk(Q, r[1 + i], s[1 + j], r[2 - i], s[2 - j], D['o%d%d' % (i, j)]) for i in (0, 1) for j in (0, 1)))


def lean(D):
    z = lambda p: '(%s, %s)' % tuple('(%d)' % v if v < 0 else '%d' % v for v in p); v5 = lambda v, f=str: '⟨' + ', '.join(f(x) for x in v) + '⟩'
    rd = lambda d: '⟨%s, %s, %d, %d, %d⟩' % (z(d['z1']), z(d['z2']), d['De'], d['r1'], d['r2'])
    bo = lambda b: 'true' if b else 'false'; od = lambda d: 'none' if d is None else 'some ⟨%s, ⟨%s, %s, %s, %s, %s, %d, %s⟩⟩' % (bo(d.get('big') == 2), z(d['y0']), z(d['y1']), z(d['y2']), z(d['y3']), bo(d['ex']), d['tm'], 'none' if d['tm'] == 65535 else 'some ⟨%s, ⟨%s, %s, %s, %s, %s, %s, %s, %s⟩⟩' % (bo(d['sg']), bo(d['big'] == 1), z(d['y0']), z(d['y1']), z(d['y2']), z(d['y3']), v5(d['C'], lambda r: v5(r, z)), v5(d['X1']), v5(d['X2'])))
    return '⟨%s, %s,\n  %s,\n  %s,\n  %s,\n  %s⟩' % (rd(D['r0']), rd(D['r1']), od(D['o00']), od(D['o01']), od(D['o10']), od(D['o11']))
