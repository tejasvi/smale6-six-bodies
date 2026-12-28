"""search.py: the search for the case tree of one leaf on affine forms (a, b, a0, b0, a1, b1, a2, b2, r) at scale 2^40.  The numbers of a leaf are whole numbers; floating point proposes them, always in one fixed order of single operations
(cnum.py, matrix.c), so that every machine proposes the same.  The accepted leaves were proposed by a numerical library on several machines: a few last digits are different, they stand in the table (marks)."""
import math
import cnum as X
import matrix as MX
from math import isqrt
import numpy as np
import discs as QD, entries as SE
ENT = SE.entries()
SC = QD.SC
SC2 = SC * SC
up2, lo2 = (QD.up2, QD.lo2)
ZERO = (0,) * 9
ONE = (SC,) + (0,) * 8
DD = QD
def lin(x):
    return up2(x[2], x[3]) + up2(x[4], x[5]) + up2(x[6], x[7])
def add(x, y):
    return tuple((p + q for p, q in zip(x, y)))
def neg(x):
    return (-x[0], -x[1], -x[2], -x[3], -x[4], -x[5], -x[6], -x[7], x[8])
def sub(x, y):
    return (x[0] - y[0], x[1] - y[1], x[2] - y[2], x[3] - y[3], x[4] - y[4], x[5] - y[5], x[6] - y[6], x[7] - y[7], x[8] + y[8])
def mul(x, y):
    a, b, a0, b0, a1, b1, a2, b2, r = x
    c, d, c0, d0, c1, d1, c2, d2, s = y
    lx, ly = (lin(x), lin(y))
    return ((a * c - b * d) // SC, (a * d + b * c) // SC, (a * c0 - b * d0 + c * a0 - d * b0) // SC, (a * d0 + b * c0 + c * b0 + d * a0) // SC, (a * c1 - b * d1 + c * a1 - d * b1) // SC, (a * d1 + b * c1 + c * b1 + d * a1) // SC, (a * c2 - b * d2 + c * a2 - d * b2) // SC, (a * d2 + b * c2 + c * b2 + d * a2) // SC, (lx * ly + (up2(a, b) + lx) * s + (up2(c, d) + ly) * r + r * s) // SC + 9)
def cmul(p, q, x):
    return ((p * x[0] - q * x[1]) // SC, (p * x[1] + q * x[0]) // SC, (p * x[2] - q * x[3]) // SC, (p * x[3] + q * x[2]) // SC, (p * x[4] - q * x[5]) // SC, (p * x[5] + q * x[4]) // SC, (p * x[6] - q * x[7]) // SC, (p * x[7] + q * x[6]) // SC, up2(p, q) * x[8] // SC + 9)
def hf(x):
    return tuple((v // 2 for v in x[:8])) + (x[8] // 2 + 5,)
def th(x):
    return hf(tuple((3 * v for v in x)))
def leB(x, y):
    return up2(x[0] - y[0], x[1] - y[1]) + up2(x[2] - y[2], x[3] - y[3]) + up2(x[4] - y[4], x[5] - y[5]) + up2(x[6] - y[6], x[7] - y[7]) + x[8] <= y[8]
def wid(x):
    return x[:8] + (x[8] + 4,)
def szA(x):
    return up2(x[0], x[1]) + (lin(x) + x[8])
def lom(x):
    return max(0, lo2(x[0], x[1]) - (lin(x) + x[8]))
def lo(x):
    return max(0, lo2(x[0], x[1]) - lin(x))
def hiA(x):
    return up2(x[0], x[1]) + lin(x)
def c0(x):
    return x[:8] + (0,)
def toD(x):
    return (x[0], x[1], lin(x) + x[8])
def nzB(x):
    return QD.nzB(toD(x), 0)
def invB(x, e):
    m = lom(x)
    return szA(sub(ONE, mul(x, c0(e)))) * SC <= e[8] * m and m > 0
def inv(x):
    m = lom(x)
    if m <= 0:
        return None
    n = x[0] * x[0] + x[1] * x[1]
    a = x[0] * SC2 // n
    b = -x[1] * SC2 // n
    p = (a * a - b * b) // SC
    q = 2 * (a * b) // SC
    e = (a, b)
    for i in (2, 4, 6):
        e += ((q * x[i + 1] - p * x[i]) // SC, -((p * x[i + 1] + q * x[i]) // SC))
    e += (0,)
    return e[:8] + (szA(sub(ONE, mul(x, e))) * SC // m + 1,)
def cc(x):
    return (float(x[0]), float(x[1]))
def mag(x):
    return X.hyp(float(x[0]), float(x[1]))
def sl(x):
    return [(float(x[i]), float(x[i + 1])) for i in (2, 4, 6)]
def form(c, ls, r=0):
    return (round(c[0]), round(c[1])) + tuple((round(v) for l in ls for v in l)) + (r,)
def sqrB(d, e):
    l = lo(e)
    return szA(sub(d, mul(c0(e), c0(e)))) * SC + e[8] ** 2 <= 2 * e[8] * l and e[8] <= l
def sqB(s, w):
    return sqrB(s, w) or (not any(w[:8]) and SC * szA(s) <= w[8] ** 2)
def dt(a, b, c, d):
    return a * c + b * d
def sepE(x):
    l = lin(x)
    return l * l + x[8] * (2 * (up2(x[0], x[1]) + l) + x[8])
def sepB(x, y):
    return sum((2 * abs(dt(x[0], x[1], x[i], x[i + 1]) - dt(y[0], y[1], y[i], y[i + 1])) for i in (2, 4, 6))) + sepE(x) + sepE(y) < abs(dt(x[0], x[1], x[0], x[1]) - dt(y[0], y[1], y[0], y[1]))
def ival(p, E, l, h, ax):
    from fractions import Fraction as FR
    f = lambda q: q.numerator * SC // q.denominator
    c = f(p[0] + p[1] * FR(l + h, 2 ** (E + 1)))
    g = f(p[1] * FR(h - l, 2 ** (E + 1)))
    o = [c, 0, 0, 0, 0, 0, 0, 0, 2]
    o[2 + 2 * ax] = g
    return tuple(o)
def qE1(P, b, x, y):
    return szA(sub(b, mul(P, add(c0(x), c0(y)))))
def qE0(P, Q, x, y):
    return szA(sub(mul(P, mul(c0(x), c0(y))), Q))
def rootB(P, b, Q, T):
    p = lom(P)
    return 0 < p and 0 < T and (SC * szA(b) * T + SC2 * szA(Q) < p * T * T)
def quadB(P, b, Q, c):
    x, y, T, R, r1, r2, q1, q2 = c
    e1 = SC * qE1(P, b, x, y)
    e0 = SC2 * qE0(P, Q, x, y)
    G = lo(sub(x, y))
    p = lom(P)
    return rootB(P, b, Q, T) and 2 * R <= G and (R < G) and (e1 * T + e0 <= p * (R * (G - R))) and (e1 * (hiA(x) + R) + e0 <= p * (G - R) * r1) and (e1 * (hiA(y) + R) + e0 <= p * (G - R) * r2) and (r1 < G) and (r2 < G) and (e1 * (hiA(x) + r1) + e0 <= p * (G - r1) * q1) and (e1 * (hiA(y) + r2) + e0 <= p * (G - r2) * q2)
def T_of(P, b, Q):
    p = lom(P)
    be, ga = (SC * szA(b), SC2 * szA(Q))
    return (be + isqrt(be * be + 4 * p * ga) + 1) // (2 * p) + 2
def quad(P, b, Q):
    p = lom(P)
    if p <= 0:
        return None
    P0, B0, Q0 = (X.scale(1 / SC, cc(P)), X.scale(1 / SC, cc(b)), X.scale(1 / SC, cc(Q)))
    dd = X.root(X.sub(X.mul(B0, B0), X.mul(X.scale(4.0, P0), Q0)))
    u, w = (X.add(B0, dd), X.sub(B0, dd))
    u = u if X.hyp(*u) >= X.hyp(*w) else w
    if u == (0, 0) or dd == (0, 0):
        return None
    f = []
    for z in (X.div(u, X.scale(2.0, P0)), X.div(X.scale(2.0, Q0), u)):
        k = X.sub(X.mul(X.scale(2.0, P0), z), B0)
        f.append(form(X.scale(SC, z), [X.div(X.neg(X.add(X.sub(X.mul(X.mul(Pi, z), z), X.mul(bi, z)), Qi)), k) for Pi, bi, Qi in zip(sl(P), sl(b), sl(Q))]))
    x, y = f
    G = lo(sub(x, y))
    T = T_of(P, b, Q)
    if G <= 0:
        return None
    e1 = SC * qE1(P, b, x, y)
    e0 = SC2 * qE0(P, Q, x, y)
    di = G * G - 4 * ((e1 * T + e0) // p + 1)
    if di <= 0:
        return None
    R = (G - isqrt(di)) // 2 + 1
    if 2 * R > G:
        return None
    r1 = (e1 * (hiA(x) + R) + e0) // (p * (G - R)) + 1
    r2 = (e1 * (hiA(y) + R) + e0) // (p * (G - R)) + 1
    if r1 >= G or r2 >= G:
        return None
    c = (x, y, T, R, r1, r2, (e1 * (hiA(x) + r1) + e0) // (p * (G - r1)) + 1, (e1 * (hiA(y) + r2) + e0) // (p * (G - r2)) + 1)
    return c if quadB(P, b, Q, c) else None
def oneB(P, b, Q, c):
    x, y, T, R, r1, r2, q1, q2 = c
    e1 = SC * qE1(P, b, x, x)
    e0 = SC2 * qE0(P, Q, x, x)
    p = lom(P)
    return rootB(P, b, Q, T) and e1 * T + e0 <= p * r1 * r1 and (e1 * (hiA(x) + r1) + e0 <= p * q1 * q1)
def one(P, b, Q):
    p = lom(P)
    if p <= 0:
        return None
    c = X.div(cc(b), X.scale(2.0, cc(P)))
    x = form(X.scale(SC, c), [X.div(X.sub(X.scale(0.5, bi), X.mul(Pi, c)), X.scale(1 / SC, cc(P))) for Pi, bi in zip(sl(P), sl(b))])
    T = T_of(P, b, Q)
    e1 = SC * qE1(P, b, x, x)
    e0 = SC2 * qE0(P, Q, x, x)
    r1 = isqrt((e1 * T + e0) // p + 1) + 1
    q1 = isqrt((e1 * (hiA(x) + r1) + e0) // p + 1) + 1
    o = (x, x, T, 0, r1, 0, q1, 0)
    return o if oneB(P, b, Q, o) else None
def D1(c):
    return c[0][:8] + (c[6],)
def D2(c):
    return c[1][:8] + (c[7],)
class CD:

    def __init__(s, o, A, B, T):
        s.o = o
        t2 = mul(T, T)
        a2 = mul(A, A)
        b2 = mul(B, B)
        s.ma = mul(t2, a2)
        s.mb = mul(t2, b2)
        s.mc = mul(t2, T)
        s.mh = sub(ONE, add(s.mc, add(s.ma, s.mb)))
        ab = mul(s.ma, b2)
        i = [inv(x) for x in (T, s.mc, a2, b2, ab)]
        s.ok = all(i)
        if not s.ok:
            return
        s.mu0 = mul(a2, i[0])
        s.mu1 = mul(b2, i[0])
        s.mu3 = mul(s.mh, i[1])
        q = mul(t2, o[2])
        s.k = (o[4], o[5], mul(t2, o[6]))
        s.K = {(0, 1): mul(o[21], i[4]), (0, 2): mul(o[7], i[2]), (1, 2): mul(o[8], i[3])}
        for x, y in list(s.K):
            s.K[y, x] = s.K[x, y]
        s.q2 = add(q, q)
        s.P = (o[0], o[1], o[3])
        s.b = (o[4], o[5], o[6])
        s.Q = (q, q, o[2])
        s._q = {}
        s._pd = None

    def quad(s, x):
        if x not in s._q:
            s._q[x] = quad(s.P[x], s.b[x], s.Q[x])
        return s._q[x]

    def one(s, x):
        if ('o', x) not in s._q:
            s._q['o', x] = one(s.P[x], s.b[x], s.Q[x])
        return s._q['o', x]

    def pole(s, x):
        if ('p', x) not in s._q:
            s._q['p', x] = pole(s, x)
        return s._q['p', x]

    def pairs(s):
        if s._pd is None:
            o = s.o
            i = [inv(o[k]) for k in range(9, 15)]
            if not all(i):
                s._pd = False
            else:
                p = [[ZERO, mul(s.mb, o[18]), o[15], mul(s.mh, o[19])], [mul(s.ma, o[18]), ZERO, o[16], mul(s.mh, o[20])], [mul(s.mu0, o[15]), mul(s.mu1, o[16]), ZERO, mul(s.mu3, o[17])], [mul(s.ma, o[19]), mul(s.mb, o[20]), o[17], ZERO]]
                s._pd = (p, {(0, 1): mul(mul(s.ma, s.mb), i[3]), (0, 2): i[0], (0, 3): mul(s.ma, i[4]), (1, 2): i[1], (1, 3): mul(s.mb, i[5]), (2, 3): i[2]})
        return s._pd or None
OTH = {0: (1, 2), 1: (0, 2), 2: (0, 1)}
def poB(N, x, o, y, B):
    d = lom(sub(N.K[x, o], mul(N.k[o], y)))
    return d > 0 and SC * szA(sub(N.k[x], mul(N.q2, y))) <= B * d
def poleB(N, x, c, B1, B2):
    m = (N.mu0, N.mu1, N.mu3)
    o1, o2 = OTH[x]
    a, b = (szA(m[o1]), szA(m[o2]))
    l = lom(m[x])
    y = D1(c)
    e = inv(D2(c))
    return quadB(N.Q[x], N.b[x], N.P[x], c) and poB(N, x, o1, y, B1) and poB(N, x, o2, y, B2) and (e is not None) and invB(D2(c), e) and (3 * (SC2 * SC + a * a * B1 + b * b * B2) * szA(y) < l * l * SC2)
def pole(N, x):
    q = quad(N.Q[x], N.b[x], N.P[x])
    if not q:
        return None
    f, g, T, R, r1, r2, q1, q2 = q
    if mag(f) > mag(g):
        q = (g, f, T, R, r2, r1, q2, q1)
    y = D1(q)
    B = []
    for o in OTH[x]:
        d = lom(sub(N.K[x, o], mul(N.k[o], y)))
        if d <= 0:
            return None
        B.append(-(-SC * szA(sub(N.k[x], mul(N.q2, y))) // d))
    return (q, B[0], B[1], inv(D2(q))) if poleB(N, x, q, B[0], B[1]) else None
def lin1(N, y, x, d):
    i = inv(sub(mul(N.K[x, y], d), N.k[y]))
    return wid(mul(sub(mul(N.k[x], d), N.q2), i)) if i else None
def linB(N, y, x, d, e):
    i = inv(sub(mul(N.K[x, y], d), N.k[y]))
    return x != y and i is not None and leB(mul(sub(mul(N.k[x], d), N.q2), i), e)
def noB(N, x, y, d, e):
    return x != y and nzB(sub(add(mul(N.k[x], d), mul(N.k[y], e)), add(N.q2, mul(N.K[x, y], mul(d, e)))))
def rootD(s):
    w = X.root(X.scale(SC, cc(s)))
    if w != (0, 0):
        x = form(w, [X.div(X.scale(SC, l), X.scale(2.0, w)) for l in sl(s)])
        L = lo(x)
        n = szA(sub(s, mul(x, x))) * SC
        d = L * L - n
        if L > 0 and d > 0:
            r = L - isqrt(d) + 1
            if r <= L and r * 4 < 3 * L and sqrB(s, x[:8] + (r,)):
                return x[:8] + (r,)
    return (0,) * 8 + (isqrt(SC * szA(s)) + 1,)
def wv(N, S):
    w = [rootD(s) for s in S]
    return tuple(w) + (wid(mul(N.mu0, w[0])), wid(mul(N.mu1, w[1])), wid(mul(N.mu3, w[2])))
def wvB(N, S, c):
    return all((sqB(s, w) for s, w in zip(S, c[:3]))) and leB(mul(N.mu0, c[0]), c[3]) and leB(mul(N.mu1, c[1]), c[4]) and leB(mul(N.mu3, c[2]), c[5])
CLS = QD.CLS
PA, QA_ = (QD.PA, QD.QA_)
def psd(v, c):
    p = list(ONE)
    q = [0] * 9
    for d, a, S in zip(v, c[:3], c[3:]):
        t = p if S else q
        for i in range(8):
            t[i] += d[i] if a else -d[i]
        t[8] += d[8]
    return (tuple(p), tuple(q))
def crs(a, b, c, d):
    return a * d - b * c
def sepU(x, y, c, d):
    return abs(crs(x[2], x[3], c, d)) + abs(crs(x[4], x[5], c, d)) + abs(crs(x[6], x[7], c, d)) + (x[8] + szA(y)) * up2(c, d) < abs(crs(x[0], x[1], c, d))
def sepD(x, y):
    return any((sepU(x, y, x[i], x[i + 1]) for i in (2, 4, 6)))
def sepX(x, y):
    return sepB(x, y) or sepD(x, y) or sepD(y, x)
def times(A, B):
    """matrix product, the terms added in their order"""
    s = A[:, 0:1] * B[0:1]
    for j in range(1, A.shape[1]):
        s = s + A[:, j:j + 1] * B[j:j + 1]
    return s
def t1margin(v):
    """float: how far the first test holds, at least over the classes; only for the order of the attempts"""
    Zr, Zi = [np.array([[c] + [float(x[i]) / SC for x in v] for c, i in zip((o, 0.0, 0.0, 0.0), q)]).T for o, q in ((1.0, (0, 2, 4, 6)), (0.0, (1, 3, 5, 7)))]
    R = np.array([0.0] + [float(x[8]) / SC for x in v])[:, None]
    ab = lambda x, y: np.sqrt(x * x + y * y)
    s3 = lambda a: a[:, 0] + a[:, 1] + a[:, 2]
    W = []
    for A in (PA, QA_):
        r, i = (times(A, Zr), times(A, Zi))
        a = ab(r, i)
        W.append((r, i, a[:, 0], s3(a[:, 1:]), times(np.abs(A), R)[:, 0]))
    (Pr, Pi, aP, lP, rP), (Qr, Qi, aQ, lQ, rQ) = W
    g = np.abs(aP * aP - aQ * aQ) - 2 * s3(np.abs(Pr[:, :1] * Pr[:, 1:] + Pi[:, :1] * Pi[:, 1:] - (Qr[:, :1] * Qr[:, 1:] + Qi[:, :1] * Qi[:, 1:]))) - lP * lP - lQ * lQ - rP * (2 * (aP + lP) + rP) - rQ * (2 * (aQ + lQ) + rQ)
    m = g / ((aP + aQ) * (aP + aQ))
    for Ur, Ui, rX, sY in ((Pr, Pi, rP, aQ + lQ + rQ), (Qr, Qi, rQ, aP + lP + rP)):
        for k in (1, 2, 3):
            x, y = (Ur[:, k], Ui[:, k])
            nu = ab(x, y)
            cr = lambda j: np.abs(Ur[:, j] * y - Ui[:, j] * x)
            w = cr(0) - cr(1) - cr(2) - cr(3) - (rX + sY) * nu
            m = np.maximum(m, np.where(nu > 0, w / np.where(nu > 0, nu, 1.0) / (aP + aQ), -9.0))
    return (float(m.min()), float(m[REST].min()))
BIG = 3.0
REST = np.array([not (k[3] and k[4] and k[5]) for k in CLS])
def nzAll(L, ep, a0, a1):
    g = lambda t, x: x if t else (-x[0], -x[1], x[2])
    q = (L[0], L[1], L[2], g(a0 == a1, L[3]), g(a0, L[4]), g(a1, L[5]))
    a, b, r = (sum((x[i] for x in q)) for i in range(3))
    return (r + ep) ** 2 < a * a + b * b
def t1ok(v):
    return all((sepX(*psd(v, c)) for c in CLS))
B3 = (0, 1, 3)
PR3 = ((0, 1), (0, 3), (1, 3))
def spre(N, S):
    pd = N.pairs()
    if not pd:
        return None
    p, ir = pd
    s = {0: S[0], 1: S[1], 2: ONE, 3: S[2]}
    x = {i: ONE if i == 2 else inv(s[i]) for i in s}
    if not all(x.values()):
        return None
    r = {(i, j): mul(s[i], x[j]) for i in s for j in s}
    E = {}
    J = {}
    zx = {}
    zq = {}
    wx = {}
    wq = {}
    o = {}
    for i in B3:
        d = sub(ONE, s[i])
        E[i] = mul(mul(d, d), ir[min(i, 2), max(i, 2)])
        J[i] = inv(E[i])
        if J[i] is None:
            return None
    for i, j in PR3:
        o[i, j] = mag(s[i]) <= mag(s[j])
        a, b = (i, j) if o[i, j] else (j, i)
        d = sub(ONE, r[a, b])
        A = mul(mul(d, d), ir[i, j])
        I = inv(A)
        if I is None:
            return None
        zx[i, j] = zx[j, i] = mul(A, r[b, a])
        zq[a, b] = A
        zq[b, a] = mul(zx[b, a], r[b, a])
        wx[i, j] = wx[j, i] = mul(I, r[a, b])
        wq[a, b] = I
        wq[b, a] = mul(wx[b, a], r[a, b])
    return dict(p=p, r=r, zx=zx, zq=zq, wx=wx, wq=wq, s=s, E=E, J=J, x=x, o=o)
def cst(c):
    return (c,) + (0,) * 8
def spreC(N, S, C):
    pd = N.pairs()
    if not pd:
        return None
    p, ir = pd
    s = {0: S[0], 1: S[1], 3: S[2]}
    y = {i: inv(s[i]) for i in B3}
    if not all(y.values()):
        return None
    tau = {i: cst(C[i]) if C[i] else s[i] for i in B3}
    ti = {i: inv(cst(C[i])) if C[i] else y[i] for i in B3}
    sig = {i: mul(cst(C[i]), y[i]) if C[i] else ONE for i in B3}
    kap = {i: mul(s[i], ti[i]) if C[i] else ONE for i in B3}
    if not all(ti.values()):
        return None
    r = {(i, j): mul(tau[i], ti[j]) for i in B3 for j in B3}
    E = {}
    J = {}
    zx = {}
    zq = {}
    wx = {}
    wq = {}
    o = {}
    for i in B3:
        d = sub(sig[i], tau[i])
        E[i] = mul(mul(d, d), ir[min(i, 2), max(i, 2)])
        J[i] = inv(E[i])
        if J[i] is None:
            return None
    for i, j in PR3:
        o[i, j] = mag(tau[i]) <= mag(tau[j])
        a, b = (i, j) if o[i, j] else (j, i)
        d = sub(sig[a], mul(r[a, b], sig[b]))
        A = mul(mul(d, d), ir[i, j])
        I = inv(A)
        if I is None:
            return None
        zx[i, j] = zx[j, i] = mul(A, r[b, a])
        zq[a, b] = A
        zq[b, a] = mul(zx[b, a], r[b, a])
        wx[i, j] = wx[j, i] = mul(I, r[a, b])
        wq[a, b] = I
        wq[b, a] = mul(wx[b, a], r[a, b])
    return dict(p=p, r=r, zx=zx, zq=zq, wx=wx, wq=wq, s=tau, E=E, J=J, x=ti, o=o, kap=kap)
def fgC(P, c):
    k = P['kap']
    return (mul(c[3], k[0]), mul(c[4], k[1]), mul(c[0], k[0]), mul(c[1], k[1]))
def smat(P, k1, k2):
    memo = {}

    def at(t):
        t = t.split()
        if t[0] == 'one':
            return ONE
        if t[0] == 'zero':
            return ZERO
        if t[0] == 'rk':
            k = {'k1': k1, 'k2': k2}[t[1]]
            j = int(t[2])
            return ONE if j == k else P['r'][k, j]
        if t[0] == 's':
            return P['s'][k2 if t[1] == 'k2' else int(t[1])]
        if t[0] in ('E', 'J'):
            return P[t[0]][int(t[1])]
        return P['p'][int(t[1])][int(t[2])] if t[0] == 'p' else P[t[0]][int(t[1]), int(t[2])]

    def ev(e):
        if e in memo:
            return memo[e]
        memo[e] = v = at(e) if isinstance(e, str) else dict(add=add, neg=neg, hf=hf, th=th, mul=mul)[e[0]](*[ev(q) for q in e[1:]])
        return v
    return [[ev(ENT[i, j]) for j in range(7)] for i in range(7)]
def sphi(P):
    Z, O = (ZERO, ONE)
    return [[O, Z, neg(P['r'][0, 3]), Z, Z, Z, Z], [Z, O, neg(P['r'][1, 3]), Z, Z, Z, Z], [Z, Z, neg(P['x'][3]), Z, Z, Z, Z]]
def fg(c):
    return (c[3], c[4], c[0], c[1])
def cres(C, M):
    R = []
    for r in range(7):
        row = []
        for c in range(7):
            row.append(up2((SC2 if r == c else 0) - sum((C[r][j][0] * M[j][c][0] - C[r][j][1] * M[j][c][1] for j in range(7))), -sum((C[r][j][0] * M[j][c][1] + C[r][j][1] * M[j][c][0] for j in range(7)))))
        R.append(row)
    return R
def rowsum(C, M, om):
    R = cres(C, M)
    rn = [sum(((lin(M[j][c]) + M[j][c][8]) * om[c] for c in range(7))) for j in range(7)]
    return [sum((R[r][c] * om[c] for c in range(7))) + sum((up2(*C[r][j]) * rn[j] for j in range(7))) for r in range(7)]
def x0n(C, g0, g1):
    a, b = (DD.szD(toD(g0)), DD.szD(toD(g1)))
    return [up2(*C[r][4]) * a + up2(*C[r][5]) * b + up2(*C[r][6]) * SC for r in range(7)]
def dnum(Zt, M, Ph):
    D = []
    for i in range(3):
        row = []
        for c in range(7):
            if c < 6:
                t = mul(Zt[i][0], M[0][c])
                for j in range(1, 7):
                    t = add(t, mul(Zt[i][j], M[j][c]))
            else:
                t = add(mul(Zt[i][4], M[4][c]), add(mul(Zt[i][5], M[5][c]), mul(Zt[i][6], M[6][c])))
            row.append(szA(sub(Ph[i][c], t)))
        D.append(row)
    return D
def lhsS(Zt, f0, f1, g0, g1):
    z = Zt
    return (toD(mul(mul(z[0][4], f0), g0)), toD(mul(mul(z[1][5], f1), g1)), toD(z[2][6]), toD(add(mul(mul(z[0][5], f0), g1), mul(mul(z[1][4], f1), g0))), toD(add(mul(z[0][6], f0), mul(z[2][4], g0))), toD(add(mul(z[1][6], f1), mul(z[2][5], g1))))
def epsl(D, X0, om, rhoN, bN, f0, f1):
    X = [X0[c] * (SC - rhoN) + rhoN * bN * om[c] for c in range(7)]
    return szA(f0) * sum((D[0][c] * X[c] for c in range(7))) + szA(f1) * sum((D[1][c] * X[c] for c in range(7))) + SC * sum((D[2][c] * X[c] for c in range(7)))
def raw(M):
    """the nine numbers of every form of a matrix as doubles"""
    return np.array([[[float(q[i]) for q in r] for r in M] for i in range(9)])
KEEP = {}
def tail(P, f, k1, k2, M, b, Ci, v, d=None):
    """the whole numbers of a matrix leaf out of the proposed inverse Ci and weights v; d = (differences of the seven weights, [[place, difference], ..] of the inverse (0 .. 97) and of the left vectors (98 ..))"""
    m = max(v)
    w = [x + 1e-12 * m for x in v]
    m = max(w)
    om = [max(1, round(x / m * float(1 << 60))) for x in w]
    C = [round(x * SC) for x in Ci]
    Ph = sphi(P)
    Z = [round(x) for x in MX.vectors(b, raw(Ph), Ci)]
    if d:
        om = [x + y for x, y in zip(om, d[0])]
        for n, y in d[1]:
            if n < 98:
                C[n] += y
            else:
                Z[n - 98] += y
    C = [[(C[14 * r + 2 * c], C[14 * r + 2 * c + 1]) for c in range(7)] for r in range(7)]
    ls = rowsum(C, M, om)
    rhoN = max((-(-ls[r] // (SC * om[r])) for r in range(7)))
    if rhoN >= SC:
        return None
    f0, f1, g0, g1 = f
    X0 = x0n(C, g0, g1)
    bN = max((-(-X0[r] // om[r]) for r in range(7)))
    Zt = [[tuple((Z[2 * (7 * (3 * q + i) + k) + j] for q in range(4) for j in (0, 1))) + (0,) for k in range(7)] for i in range(3)]
    ep = -(-epsl(dnum(Zt, M, Ph), X0, om, rhoN, bN, f0, f1) // ((SC - rhoN) * SC2 * SC))
    h = (k1, k2, tuple((P['o'][q] for q in PR3)), C, om, rhoN, bN, ep, tuple((DD.wid(q) for q in lhsS(Zt, f0, f1, g0, g1))), Zt)
    KEEP[id(h)] = (h, (P, f, k1, k2, M, b, Ci, v))
    return h
def cert(P, f):
    best = None
    for k1 in B3:
        for k2 in B3:
            M = smat(P, k1, k2)
            b = raw(M)
            rho, Ci, v = MX.choose(b)
            if rho >= 0 and (best is None or rho < best[0]):
                best = (rho, k1, k2, M, b, Ci, v)
    return None if best is None or best[0] >= 0.95 else tail(P, f, *best[1:])
def hcert(N, S, c):
    P = spre(N, S)
    return None if P is None else cert(P, fg(c))
def hcertC(N, S, c, C):
    P = spreC(N, S, C)
    return None if P is None else cert(P, fgC(P, c))
def hBC(N, S, c, h, C):
    P = spreC(N, S, C)
    if P is None:
        return False
    k1, k2, o, Ci, om, rhoN, bN, ep, L, Zt = h
    if o != tuple((P['o'][q] for q in PR3)):
        return False
    M = smat(P, k1, k2)
    f0, f1, g0, g1 = fgC(P, c)
    X0 = x0n(Ci, g0, g1)
    ls = rowsum(Ci, M, om)
    return all((om[r] > 0 and ls[r] <= rhoN * SC * om[r] and (X0[r] <= bN * om[r]) for r in range(7))) and rhoN < SC and (epsl(dnum(Zt, M, sphi(P)), X0, om, rhoN, bN, f0, f1) <= ep * (SC - rhoN) * SC2 * SC) and all((DD.leB(a, b) for a, b in zip(lhsS(Zt, f0, f1, g0, g1), L)))
def hB(N, S, c, h):
    P = spre(N, S)
    if P is None:
        return False
    k1, k2, o, C, om, rhoN, bN, ep, L, Zt = h
    if o != tuple((P['o'][q] for q in PR3)):
        return False
    M = smat(P, k1, k2)
    f0, f1, g0, g1 = fg(c)
    X0 = x0n(C, g0, g1)
    ls = rowsum(C, M, om)
    return all((om[r] > 0 and ls[r] <= rhoN * SC * om[r] and (X0[r] <= bN * om[r]) for r in range(7))) and rhoN < SC and (epsl(dnum(Zt, M, sphi(P)), X0, om, rhoN, bN, f0, f1) <= ep * (SC - rhoN) * SC2 * SC) and all((DD.leB(a, b) for a, b in zip(lhsS(Zt, f0, f1, g0, g1), L)))
def clsA(v, L, ep):
    vd = [toD(x) for x in v]
    return all((sepX(*psd(v, k)) or (nzAll(L, ep, k[0], k[1]) if k[3] and k[4] and k[5] else DD.clsB(L, ep, k, *DD.psd(vd, k))) for k in CLS))
def leaf(N, S, info, hok):
    c = wv(N, S)
    m, mr = t1margin(c[3:])
    info['m'] = min(info.get('m', 9.0), mr)
    if m > -1e-09 and t1ok(c[3:]):
        return ('t1', c)
    if not hok or mr < -1.5:
        return None
    h = hcert(N, S, c)
    if h is None:
        return None
    info['rho'] = max(info.get('rho', 0.0), h[5] / SC)
    return ('h', c, h) if clsA(c[3:], h[8], h[7]) else None
def rel(x):
    m = mag(x)
    return (lin(x) + x[8]) / m if m else math.inf
def rr(x):
    m = mag(x)
    return x[8] / m if m else math.inf
def reL(f):
    return abs(f[2]) + abs(f[4]) + abs(f[6]) + f[8]
def imD(f, b):
    return abs(f[1] - b) + (abs(f[3]) + abs(f[5]) + abs(f[7])) + f[8]
def dsB(f, d, lo_, hi):
    R = max(abs(lo_ - d[0]), abs(hi - d[0]))
    return not any(d[2:8]) and R * R + imD(f, d[1]) ** 2 <= d[8] ** 2
def lnE(N, x, o, d):
    i = inv(sub(N.K[x, o], mul(N.k[o], d)))
    return wid(mul(sub(N.k[x], mul(N.q2, d)), i)) if i else None
def lnB(N, x, o, d, e):
    i = inv(sub(N.K[x, o], mul(N.k[o], d)))
    return i is not None and leB(mul(sub(N.k[x], mul(N.q2, d)), i), e)
def domB(N, x, f, lo_, hi, B1, B2):
    m = (N.mu0, N.mu1, N.mu3)
    o1, o2 = OTH[x]
    a, b = (szA(m[o1]), szA(m[o2]))
    l = lom(m[x])
    return poB(N, x, o1, f, B1) and poB(N, x, o2, f, B2) and (3 * (SC2 * SC + a * a * B1 + b * b * B2) * (max(abs(lo_), abs(hi)) + imD(f, 0)) < l * l * SC2)
def sdx(x, s_, e1, e2):
    return {0: (s_, e1, e2), 1: (e1, s_, e2), 2: (e1, e2, s_)}[x]
def ptB(N, x, f, t, lo_, hi, hok):
    k = t[0]
    if k == 'cut':
        return ptB(N, x, f, t[2], lo_, t[1], hok) and ptB(N, x, f, t[3], t[1], hi, hok)
    if k == 'dom':
        return domB(N, x, f, lo_, hi, t[1], t[2])
    d, e1, e2, c = t[1:5]
    i = inv(d)
    if not (dsB(f, d, lo_, hi) and i is not None and invB(d, i) and lnB(N, x, OTH[x][0], d, e1) and lnB(N, x, OTH[x][1], d, e2)):
        return False
    S = sdx(x, i, e1, e2)
    if not wvB(N, S, c):
        return False
    if k == 'pt1':
        return t1ok(c[3:])
    return hok and N.pairs() is not None and hBC(N, S, c, t[5], dict(zip(B3, t[6]))) and clsA(c[3:], t[5][8], t[5][7])
NPC = 90
RELMIN = 0.003
def piece(N, x, f, dm, lo_, hi, info, hok, cnt):
    cnt[0] += 1
    if cnt[0] > NPC:
        return None
    B1, B2, Y = dm
    mx = max(abs(lo_), abs(hi))
    if mx + imD(f, 0) < Y:
        return ('dom', B1, B2)
    a = (lo_ + hi) // 2
    R = max(abs(lo_ - a), abs(hi - a))
    d = (a, f[1], 0, 0, 0, 0, 0, 0, isqrt(R * R + imD(f, f[1]) ** 2) + 1)
    m = up2(d[0], d[1])
    w = d[8] / m if m else 9.0
    if w > 0.35:
        g0 = abs(f[1])
        H_ = lambda t: isqrt(t * t + g0 * g0) + 1
        Yd = int(0.999 * (Y - imD(f, 0)))
        if lo_ < 0 < hi:
            if Yd > 0:
                q = [Yd, -Yd] if hi >= -lo_ else [-Yd, Yd]
                c = next((v for v in q if lo_ < v < hi), None)
                c = a if c is None else c
            else:
                c = 0
        else:
            sg = 1 if lo_ >= 0 else -1
            l_, h_ = sorted((abs(lo_), abs(hi)))
            g = isqrt(H_(l_) * H_(h_))
            c = sg * isqrt(max(g * g - g0 * g0, 0))
            c = c if lo_ < c < hi else a
        if not lo_ < c < hi or 2 * R < imD(f, f[1]):
            return None
    else:
        i = inv(d)
        e1 = lnE(N, x, OTH[x][0], d) if i else None
        e2 = lnE(N, x, OTH[x][1], d) if e1 else None
        if not e2:
            return None
        S = sdx(x, i, e1, e2)
        v = wv(N, S)
        g, gr = t1margin(v[3:])
        if g > -1e-09 and t1ok(v[3:]):
            return ('pt1', d, e1, e2, v)
        if hok and w < 0.16:
            C = {k: int(mag(q)) if mag(q) > BIG * SC else 0 for k, q in zip(B3, S)}
            h = hcertC(N, S, v, C)
            if h is not None:
                info['rho'] = max(info.get('rho', 0.0), h[5] / SC)
                if clsA(v[3:], h[8], h[7]):
                    return ('ph', d, e1, e2, v, h, (C[0], C[1], C[3]))
        if w < RELMIN * (1 if hok else 4) or 2 * R < imD(f, f[1]):
            return None
        c = (isqrt(lo_ * hi) if lo_ > 0 else -isqrt(lo_ * hi)) if lo_ * hi > 0 else a
        if not lo_ < c < hi:
            return None
    p = piece(N, x, f, dm, lo_, c, info, hok, cnt)
    if p is None:
        return None
    q = piece(N, x, f, dm, c, hi, info, hok, cnt)
    return None if q is None else ('cut', c, p, q)
def addR(x, e):
    return x[:8] + (x[8] + e,)
def spl(N, x, Ey=None, Es=None):
    b = N.b[x]
    i = inv(b)
    if i is None:
        return None
    p, q, l = (szA(N.P[x]), szA(N.Q[x]), lom(b))
    L3 = l * l * l
    if L3 <= 0:
        return None
    if Ey is None:
        Ey = -(-4 * q * p * p * SC // L3)
        Es = -(-4 * p * q * q * SC // L3)
    elif not (4 * q * p * p * SC <= Ey * L3 and 4 * p * q * q * SC <= Es * L3):
        return None
    return (Ey, Es, addR(mul(N.P[x], i), Ey), addR(mul(N.Q[x], i), Es))
def strip(N, x, info, hok):
    q = spl(N, x)
    if not q:
        return None
    Ey, Es, y, e = q
    B = []
    if Ey > SC // 1000 or Es > SC // 1000:
        return None
    for o in OTH[x]:
        d = lom(sub(N.K[x, o], mul(N.k[o], y)))
        if d <= 0:
            return None
        B.append(-(-SC * szA(sub(N.k[x], mul(N.q2, y))) // d))
    m = (N.mu0, N.mu1, N.mu3)
    o1, o2 = OTH[x]
    a, b = (szA(m[o1]), szA(m[o2]))
    l = lom(m[x])
    Y = l * l * SC2 // (3 * (SC2 * SC + a * a * B[0] + b * b * B[1]))
    lo_, hi = (y[0] - reL(y), y[0] + reL(y))
    a = piece(N, x, y, (B[0], B[1], Y), lo_, hi, info, hok, [0])
    return (Ey, Es, lo_, hi, a, e) if a else None
def ext(N, S, info, hok):
    if len(S) == 3:
        return leaf(N, (S[0], S[1], S[2]), info, hok)
    best = None
    for y in (0, 1, 2):
        if y in S:
            continue
        for x in S:
            e = lin1(N, y, x, S[x])
            if e and rel(e) < 0.9 and (best is None or rr(e) < best[0]):
                best = (rr(e), 'lin', y, x, e)
        q = N.quad(y)
        if q:
            r = (D1(q), D2(q))
            dead = [next((x for x in S if noB(N, x, y, S[x], r[k])), None) for k in (0, 1)]
            if dead[0] is not None and dead[1] is not None:
                return ('quad', y, q, ('no', dead[0], y), ('no', dead[1], y))
            if dead[0] is not None or dead[1] is not None:
                k = 0 if dead[0] is None else 1
                if best is None or rr(r[k]) < best[0]:
                    best = (rr(r[k]), 'quad', y, q, k, dead[1 - k], r[k])
        else:
            o = N.one(y)
            if o and rel(D1(o)) < 0.9 and (best is None or rr(D1(o)) < best[0]):
                best = (rr(D1(o)), 'one', y, o, D1(o))
    if best is None:
        for y in (0, 1, 2):
            if y in S:
                continue
            q = N.quad(y)
            if not q:
                continue
            a = ext(N, {**S, y: D1(q)}, info, hok)
            if a is None:
                continue
            b = ext(N, {**S, y: D2(q)}, info, hok)
            if b is not None:
                return ('quad', y, q, a, b)
        return None
    if best[1] == 'one':
        _, _, y, o, d = best
        t = ext(N, {**S, y: d}, info, hok)
        return ('one', y, o, t) if t else None
    if best[1] == 'lin':
        _, _, y, x, e = best
        t = ext(N, {**S, y: e}, info, hok)
        return ('lin', y, x, e, t) if t else None
    _, _, y, q, k, x, d = best
    t = ext(N, {**S, y: d}, info, hok)
    return None if t is None else ('quad', y, q, t, ('no', x, y)) if k == 0 else ('quad', y, q, ('no', x, y), t)
def cells(t):
    """the matrix leaves of a case tree in the order of its text"""
    k = t[0]
    if k == 'quad':
        return cells(t[3]) + cells(t[4])
    if k == 'one':
        return cells(t[3])
    if k == 'lin':
        return cells(t[4])
    if k == 'strip':
        return cells(t[6]) + cells(t[7])
    if k == 'cut':
        return cells(t[2]) + cells(t[3])
    return [t[5]] if k == 'ph' else [t[2]] if k == 'h' else []
def put(t, it):
    """the case tree with other matrix leaves"""
    k = t[0]
    if k == 'quad':
        a = put(t[3], it)
        return t[:3] + (a, put(t[4], it))
    if k == 'one':
        return t[:3] + (put(t[3], it),)
    if k == 'lin':
        return t[:4] + (put(t[4], it),)
    if k == 'strip':
        a = put(t[6], it)
        return t[:6] + (a, put(t[7], it))
    if k == 'cut':
        a = put(t[2], it)
        return t[:2] + (a, put(t[3], it))
    if k == 'ph':
        return t[:5] + (next(it),) + t[6:]
    return t[:2] + (next(it),) if k == 'h' else t
def again(h, d):
    """one matrix leaf with its corrections; d[2]: the other one of two equally good choices of the reference bodies"""
    P, f, k1, k2, M, b, Ci, v = KEEP[id(h)][1]
    if d[2]:
        k1, k2 = d[2]
        M = smat(P, k1, k2)
        b = raw(M)
        _, Ci, v = MX.choose(b)
    return tail(P, f, k1, k2, M, b, Ci, v, d)
def corrected(t, D):
    """the case tree with the last digits of the table; D: one correction for each matrix leaf (or None)"""
    return put(t, iter([again(h, d) if d else h for h, d in zip(cells(t), D)]))
def find(o, A, B, T, info=None, hok=True):
    N = CD(o, A, B, T)
    info = {} if info is None else info
    info['score'] = -2.0
    if not N.ok:
        return None
    for x in (2, 0, 1):
        q = N.quad(x)
        if not q:
            continue
        i1 = {}
        t1 = ext(N, {x: D1(q)}, i1, hok)
        if t1 is None:
            info['score'] = max(info['score'], min(0.5, i1.get('m', -2.0)))
            continue
        i2 = {}
        t2 = ext(N, {x: D2(q)}, i2, hok)
        if t2 is not None:
            return ('quad', x, q, t1, t2)
        info['score'] = max(info['score'], min(0.5, i2.get('m', -2.0)))
    for x in (1, 0, 2):
        q = N.quad(x)
        if q and mag(D1(q)) < 2.5 * SC and (mag(D2(q)) < 2.5 * SC):
            continue
        if ('s', x, hok) not in N._q:
            N._q['s', x, hok] = strip(N, x, info, hok)
        p = N._q['s', x, hok]
        if not p:
            info['score'] = max(info['score'], -0.6)
            continue
        i1 = {}
        t = ext(N, {x: p[5]}, i1, hok)
        if t is not None:
            return ('strip', x, p[0], p[1], p[2], p[3], p[4], t)
        info['score'] = max(info['score'], min(0.5, i1.get('m', -2.0)))
    for x in (2, 0, 1):
        o_ = N.one(x)
        if not o_ or rel(D1(o_)) >= 0.9:
            continue
        i1 = {}
        t = ext(N, {x: D1(o_)}, i1, hok)
        if t is not None:
            return ('one', x, o_, t)
        info['score'] = max(info['score'], min(0.5, i1.get('m', -2.0)))
    return None
def rtB(N, t, S, hok):
    k = t[0]
    if k == 'quad':
        _, x, q, a, b = t
        return quadB(N.P[x], N.b[x], N.Q[x], q) and rtB(N, a, {**S, x: D1(q)}, hok) and rtB(N, b, {**S, x: D2(q)}, hok)
    if k == 'one':
        _, x, q, a = t
        return oneB(N.P[x], N.b[x], N.Q[x], q) and rtB(N, a, {**S, x: D1(q)}, hok)
    if k == 'lin':
        _, y, x, e, a = t
        return x in S and linB(N, y, x, S[x], e) and rtB(N, a, {**S, y: e}, hok)
    if k == 'strip':
        _, x, Ey, Es, lo_, hi, a, b = t
        q = spl(N, x, Ey, Es)
        if not q:
            return False
        f, e = (q[2], q[3])
        return lo_ + reL(f) <= f[0] and f[0] + reL(f) <= hi and ptB(N, x, f, a, lo_, hi, hok) and rtB(N, b, {**S, x: e}, hok)
    if k == 'no':
        return t[1] in S and t[2] in S and noB(N, t[1], t[2], S[t[1]], S[t[2]])
    if len(S) < 3:
        return False
    s = (S[0], S[1], S[2])
    c = t[1]
    if not wvB(N, s, c):
        return False
    if k == 't1':
        return t1ok(c[3:])
    return hok and N.pairs() is not None and hB(N, s, c, t[2]) and clsA(c[3:], t[2][8], t[2][7])
def check(o, A, B, T, t, hok=True):
    N = CD(o, A, B, T)
    return N.ok and rtB(N, t, {}, hok)
def al(x):
    return '⟨%s⟩' % ', '.join(('%d' % v for v in x))
def hsL(h):
    k1, k2, o, C, om, rhoN, bN, ep, L, Zt = h
    b_ = lambda v: 'true' if v else 'false'
    return '⟨%d, %d, %s, ⟨0, [%s], [%s], %d, %d, %d, ⟨%s⟩⟩,\n   [%s]⟩' % (k1, k2, ', '.join((b_(v) for v in o)), ',\n   '.join(('[%s]' % ', '.join(('(%d, %d)' % v for v in r)) for r in C)), ', '.join(('%d' % v for v in om)), rhoN, bN, ep, ', '.join((DD.dl(d) for d in L)), ',\n    '.join(('[%s]' % ', '.join((al(z) for z in r)) for r in Zt)))
def z1(v):
    return '(%d)' % v if v < 0 else '%d' % v
def leanP(t):
    k = t[0]
    if k == 'cut':
        return '.cut %s (%s)\n (%s)' % (z1(t[1]), leanP(t[2]), leanP(t[3]))
    if k == 'dom':
        return '.dom %d %d' % (t[1], t[2])
    w = '%s %s %s ⟨%s⟩' % (al(t[1]), al(t[2]), al(t[3]), ', '.join((al(d) for d in t[4])))
    return '.t1 %s' % w if k == 'pt1' else '.h %s\n  %s %d %d %d' % ((w, hsL(t[5])) + tuple(t[6]))
def lean(t):
    k = t[0]
    if k in ('quad', 'one'):
        q = '⟨%s, %s, %s⟩' % (al(t[2][0]), al(t[2][1]), ', '.join(('%d' % v for v in t[2][2:])))
        return '.quad %d %s\n (%s)\n (%s)' % (t[1], q, lean(t[3]), lean(t[4])) if k == 'quad' else '.one %d %s\n (%s)' % (t[1], q, lean(t[3]))
    if k == 'lin':
        return '.lin %d %d %s (%s)' % (t[1], t[2], al(t[3]), lean(t[4]))
    if k == 'strip':
        return '.strip %d %d %d %s %s\n (%s)\n (%s)' % (t[1], t[2], t[3], z1(t[4]), z1(t[5]), leanP(t[6]), lean(t[7]))
    if k == 'no':
        return '.no %d %d' % (t[1], t[2])
    w = '⟨%s⟩' % ', '.join((al(d) for d in t[1]))
    if k == 't1':
        return '.t1 %s' % w
    k1, k2, o, C, om, rhoN, bN, ep, L, Zt = t[2]
    b_ = lambda v: 'true' if v else 'false'
    return '.h %s\n  ⟨%d, %d, %s, ⟨0, [%s], [%s], %d, %d, %d, ⟨%s⟩⟩,\n   [%s]⟩' % (w, k1, k2, ', '.join((b_(v) for v in o)), ',\n   '.join(('[%s]' % ', '.join(('(%d, %d)' % v for v in r)) for r in C)), ', '.join(('%d' % v for v in om)), rhoN, bN, ep, ', '.join((DD.dl(d) for d in L)), ',\n    '.join(('[%s]' % ', '.join((al(z) for z in r)) for r in Zt)))
kinds = QD.kinds
def pcs(t):
    if t[0] == 'strip':
        a = pcsP(t[6])
        b = pcs(t[7])
        return (a[0] + b[0], a[1] + b[1])
    if t[0] == 'quad':
        a = pcs(t[3])
        b = pcs(t[4])
        return (a[0] + b[0], a[1] + b[1])
    if t[0] == 'one':
        return pcs(t[3])
    if t[0] == 'lin':
        return pcs(t[4])
    return (0, 0)
def pcsP(t):
    if t[0] == 'cut':
        a = pcsP(t[2])
        b = pcsP(t[3])
        return (a[0] + b[0], a[1] + b[1])
    return (0, 1) if t[0] == 'ph' else (1, 0) if t[0] == 'pt1' else (0, 0)
