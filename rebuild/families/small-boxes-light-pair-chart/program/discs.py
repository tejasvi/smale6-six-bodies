"""discs.py: integer discs at scale 2^40 (centre, radius) and the case tree over them; the numbers that the search leaves.py shares with it"""
import math, cmath
from math import isqrt
import numpy as np
SC = 1 << 40
SC2 = SC * SC
ZERO = (0, 0, 0)
ONE = (SC, 0, 0)
def up2(a, b):
    a = abs(a)
    b = abs(b)
    m = a + b // 2 + 1 if a > b else b + a // 2 + 1
    return (m + (a * a + b * b) // m) // 2 + 1
def lo2(a, b):
    return (a * a + b * b) // up2(a, b)
def add(d, e):
    return (d[0] + e[0], d[1] + e[1], d[2] + e[2])
def sub(d, e):
    return (d[0] - e[0], d[1] - e[1], d[2] + e[2])
def neg(d):
    return (-d[0], -d[1], d[2])
def mul(d, e):
    return ((d[0] * e[0] - d[1] * e[1]) // SC, (d[0] * e[1] + d[1] * e[0]) // SC, (up2(d[0], d[1]) * e[2] + up2(e[0], e[1]) * d[2] + d[2] * e[2]) // SC + 3)
def invN(d, e):
    return up2(SC2 - (d[0] * e[0] - d[1] * e[1]), -(d[0] * e[1] + d[1] * e[0])) + up2(e[0], e[1]) * d[2]
def inv(d):
    n = d[0] * d[0] + d[1] * d[1]
    l = lo2(d[0], d[1])
    if d[2] >= l:
        return None
    a = d[0] * SC2 // n
    b = -d[1] * SC2 // n
    return (a, b, invN(d, (a, b, 0)) // (l - d[2]) + 1)
def invB(d, e):
    l = lo2(d[0], d[1])
    return invN(d, e) + e[2] * d[2] <= e[2] * l and d[2] < l
def leB(d, e):
    return up2(d[0] - e[0], d[1] - e[1]) + d[2] <= e[2]
def wid(d):
    return (d[0], d[1], d[2] + 1)
def nzB(d, m):
    return (d[2] + m) ** 2 < d[0] * d[0] + d[1] * d[1]
def sepB(d, e):
    A = d[0] * d[0] + d[1] * d[1]
    B = e[0] * e[0] + e[1] * e[1]
    n = A - B
    R = d[2] + e[2]
    R2 = R * R
    return R2 < n and 4 * R2 * B < (n - R2) ** 2 or (R2 < -n and 4 * R2 * A < (-n - R2) ** 2)
def sqrN(d, e):
    return up2(SC * d[0] - (e[0] * e[0] - e[1] * e[1]), SC * d[1] - 2 * e[0] * e[1]) + SC * d[2]
def sqB(s, w):
    l = lo2(w[0], w[1])
    return sqrN(s, w) + w[2] ** 2 <= 2 * w[2] * l and w[2] <= l or (w[0] == 0 and w[1] == 0 and (SC * (up2(s[0], s[1]) + s[2]) <= w[2] ** 2))
def cc(d):
    return complex(d[0], d[1])
def ival(lo, hi):
    a = lo.numerator * SC // lo.denominator
    b = hi.numerator * SC // hi.denominator + 1
    return ((a + b) // 2, 0, (b - a) // 2 + 1)
def quE(P, b, Q, c):
    c1, d1, c2, d2 = c[:4]
    e1 = up2(SC * b[0] - (P[0] * (c1 + c2) - P[1] * (d1 + d2)), SC * b[1] - (P[0] * (d1 + d2) + P[1] * (c1 + c2))) + SC * b[2]
    x = c1 * c2 - d1 * d2
    y = c1 * d2 + d1 * c2
    return (e1, up2(P[0] * x - P[1] * y - SC2 * Q[0], P[0] * y + P[1] * x - SC2 * Q[1]) + SC2 * Q[2])
def quadB(P, b, Q, c):
    c1, d1, c2, d2, T, R, r1, r2, q1, q2 = c
    p0 = lo2(P[0], P[1])
    G = lo2(c1 - c2, d1 - d2)
    e1, e0 = quE(P, b, Q, c)
    T1 = up2(c1, d1) + R
    T2 = up2(c2, d2) + R
    U1 = up2(c1, d1) + r1
    U2 = up2(c2, d2) + r2
    return P[2] < p0 and 0 < T and (SC * (up2(b[0], b[1]) + b[2]) * T + SC2 * (up2(Q[0], Q[1]) + Q[2]) < (p0 - P[2]) * T * T) and (2 * R <= G) and (R < G) and (P[2] * T * T + e1 * T + e0 <= p0 * (R * (G - R))) and (P[2] * T1 * T1 + e1 * T1 + e0 <= p0 * (G - R) * r1) and (P[2] * T2 * T2 + e1 * T2 + e0 <= p0 * (G - R) * r2) and (r1 < G) and (r2 < G) and (P[2] * U1 * U1 + e1 * U1 + e0 <= p0 * (G - r1) * q1) and (P[2] * U2 * U2 + e1 * U2 + e0 <= p0 * (G - r2) * q2)
def quad(P, b, Q):
    p0 = lo2(P[0], P[1])
    if P[2] >= p0:
        return None
    al = p0 - P[2]
    be = SC * (up2(b[0], b[1]) + b[2])
    ga = SC2 * (up2(Q[0], Q[1]) + Q[2])
    T = (be + isqrt(be * be + 4 * al * ga) + 1) // (2 * al) + 2
    p, q, s = (cc(P), cc(b), cc(Q))
    dd = cmath.sqrt(q * q - 4 * p * s)
    u = q + dd if abs(q + dd) >= abs(q - dd) else q - dd
    if u == 0:
        return None
    z1 = u / (2 * p)
    z2 = 2 * s / u
    c1, d1, c2, d2 = (round(z1.real * SC), round(z1.imag * SC), round(z2.real * SC), round(z2.imag * SC))
    G = lo2(c1 - c2, d1 - d2)
    e1, e0 = quE(P, b, Q, (c1, d1, c2, d2))
    N = P[2] * T * T + e1 * T + e0
    di = G * G - 4 * (N // p0 + 1)
    if di <= 0:
        return None
    R = (G - isqrt(di)) // 2 + 1
    if 2 * R > G:
        return None
    T1 = up2(c1, d1) + R
    T2 = up2(c2, d2) + R
    den = p0 * (G - R)
    r1 = (P[2] * T1 * T1 + e1 * T1 + e0) // den + 1
    r2 = (P[2] * T2 * T2 + e1 * T2 + e0) // den + 1
    if r1 >= G or r2 >= G:
        return None
    U1 = up2(c1, d1) + r1
    U2 = up2(c2, d2) + r2
    c = (c1, d1, c2, d2, T, R, r1, r2, (P[2] * U1 * U1 + e1 * U1 + e0) // (p0 * (G - r1)) + 1, (P[2] * U2 * U2 + e1 * U2 + e0) // (p0 * (G - r2)) + 1)
    return c if quadB(P, b, Q, c) else None
def oneB(P, b, Q, c):
    c1, d1, c2, d2, T, R, r1, r2, q1, q2 = c
    p0 = lo2(P[0], P[1])
    e1, e0 = quE(P, b, Q, c)
    T1 = up2(c1, d1) + r1
    return P[2] < p0 and 0 < T and (SC * (up2(b[0], b[1]) + b[2]) * T + SC2 * (up2(Q[0], Q[1]) + Q[2]) < (p0 - P[2]) * T * T) and (c2 == c1) and (d2 == d1) and (P[2] * T * T + e1 * T + e0 <= p0 * r1 * r1) and (P[2] * T1 * T1 + e1 * T1 + e0 <= p0 * q1 * q1)
def one(P, b, Q):
    p0 = lo2(P[0], P[1])
    if P[2] >= p0:
        return None
    al = p0 - P[2]
    be = SC * (up2(b[0], b[1]) + b[2])
    ga = SC2 * (up2(Q[0], Q[1]) + Q[2])
    T = (be + isqrt(be * be + 4 * al * ga) + 1) // (2 * al) + 2
    z = cc(b) / (2 * cc(P))
    c1, d1 = (round(z.real * SC), round(z.imag * SC))
    c = (c1, d1, c1, d1)
    e1, e0 = quE(P, b, Q, c)
    r1 = isqrt((P[2] * T * T + e1 * T + e0) // p0 + 1) + 1
    T1 = up2(c1, d1) + r1
    q1 = isqrt((P[2] * T1 * T1 + e1 * T1 + e0) // p0 + 1) + 1
    c = c + (T, 0, r1, 0, q1, 0)
    return c if oneB(P, b, Q, c) else None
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
def lin(N, y, x, d):
    a = sub(mul(N.K[x, y], d), N.k[y])
    i = inv(a)
    return wid(mul(sub(mul(N.k[x], d), N.q2), i)) if i else None
def linB(N, y, x, d, e):
    a = sub(mul(N.K[x, y], d), N.k[y])
    i = inv(a)
    return x != y and i is not None and leB(mul(sub(mul(N.k[x], d), N.q2), i), e)
def noB(N, x, y, d, e):
    return x != y and nzB(sub(add(mul(N.k[x], d), mul(N.k[y], e)), add(N.q2, mul(N.K[x, y], mul(d, e)))), 0)
def rootD(s):
    l2 = abs(cc(s))
    w = cmath.sqrt(cc(s) * SC)
    a, b = (round(w.real), round(w.imag))
    L = lo2(a, b)
    n = sqrN(s, (a, b, 0))
    d = L * L - n
    if d > 0 and L:
        r = L - isqrt(d) + 1
        if r <= L and r * 4 < 3 * L and sqB(s, (a, b, r)):
            return (a, b, r)
    return (0, 0, isqrt(SC * (up2(s[0], s[1]) + s[2])) + 1)
def wv(N, S):
    w = [rootD(s) for s in S]
    return tuple(w) + (wid(mul(N.mu0, w[0])), wid(mul(N.mu1, w[1])), wid(mul(N.mu3, w[2])))
def wvB(N, S, c):
    return all((sqB(s, w) for s, w in zip(S, c[:3]))) and leB(mul(N.mu0, c[0]), c[3]) and leB(mul(N.mu1, c[1]), c[4]) and leB(mul(N.mu3, c[2]), c[5])
BB = (True, False)
CLS = [(a0, a1, a3, S0, S1, S3) for a0 in BB for a1 in BB for a3 in BB for S0 in BB for S1 in BB for S3 in BB]
def psd(v, c):
    p = [SC, 0, 0]
    q = [0, 0, 0]
    for d, a, S in zip(v, c[:3], c[3:]):
        t = p if S else q
        if a:
            t[0] += d[0]
            t[1] += d[1]
        else:
            t[0] -= d[0]
            t[1] -= d[1]
        t[2] += d[2]
    return (tuple(p), tuple(q))
def t1bad(v):
    return [(c, pq) for c, pq in ((c, psd(v, c)) for c in CLS) if not sepB(*pq)]
def sgl(s, d):
    return d if s else neg(d)
def hd(L, c, pS, pD):
    a0, a1, a3, S0, S1, S3 = c
    l00, l11, l22, l01, l02, l12 = L
    e = a0 == a1
    pk = lambda t, d: d if t else ZERO
    KS = add(add(add(add(l22, pk(S0, l00)), pk(S1, l11)), pk(S0 and S1, sgl(e, l01))), add(pk(S0, sgl(a0, l02)), pk(S1, sgl(a1, l12))))
    KD = add(add(pk(not S0, l00), pk(not S1, l11)), pk(not S0 and (not S1), sgl(e, l01)))
    KX = add(pk(S0 != S1, sgl(e, l01)), add(pk(not S0, sgl(a0, l02)), pk(not S1, sgl(a1, l12))))
    return add(sub(mul(mul(pD, pD), KS), mul(mul(pD, pS), KX)), mul(mul(pS, pS), KD))
def errN(pS, pD, ep):
    U = max(up2(pS[0], pS[1]) + pS[2], up2(pD[0], pD[1]) + pD[2])
    return U * U * ep // SC2 + 1
def clsB(L, ep, c, pS, pD):
    return sepB(pS, pD) or (nzB(pD, 0) and nzB(hd(L, c, pS, pD), errN(pS, pD, ep)))
def hf(d):
    return (d[0] // 2, d[1] // 2, d[2] // 2 + 2)
def th(d):
    return hf((3 * d[0], 3 * d[1], 3 * d[2]))
rI = (0, 1, 2, 3, 0, 1, 2)
cI = (0, 1, 2, 0, 1, 2, 3)
def zpairs(N, S):
    pd = N.pairs()
    if not pd:
        return None
    x = [inv(S[0]), inv(S[1]), ONE, inv(S[2])]
    if not all(x):
        return None
    Z = {}
    W = {}
    for (i, j), ir in pd[1].items():
        d = sub(x[i], x[j])
        z = mul(mul(d, d), ir)
        w = inv(z)
        if w is None:
            return None
        Z[i, j] = Z[j, i] = z
        W[i, j] = W[j, i] = w
    return (Z, W)
def mat(p, Z, W):
    off = lambda f, i: add(add(add(*(ZERO if j == i else f(i, j) for j in (0, 1))), ZERO if i == 2 else f(i, 2)), ZERO if i == 3 else f(i, 3))
    fp = lambda i, j: p[i][j]
    fz = lambda i, j: mul(p[i][j], Z[i, j])
    fw = lambda i, j: mul(p[i][j], W[i, j])
    M = []
    dg = [add(ONE, hf(off(fp, i))) for i in range(4)]
    for r in range(7):
        i = rI[r]
        row = []
        for c in range(7):
            k = cI[c]
            if (r < 4) == (c < 3):
                row.append(dg[i] if k == i else neg(hf(p[i][k])))
            else:
                f = fz if r < 4 else fw
                row.append(th(off(f, i)) if k == i else neg(th(f(i, k))))
        M.append(row)
    return M
def szD(d):
    return up2(d[0], d[1]) + d[2]
def resid(Cc, M):
    R = []
    for r in range(7):
        row = []
        for c in range(7):
            sa = sb = sr = 0
            for j in range(7):
                x, y = Cc[r][j]
                m = M[j][c]
                sa += (x * m[0] - y * m[1]) // SC
                sb += (x * m[1] + y * m[0]) // SC
                sr += up2(x, y) * m[2] // SC + 3
            row.append(up2((SC if r == c else 0) - sa, -sb) + sr)
        R.append(row)
    return R
def lhsL(Cc, f0, f1, g0, g1):
    c = lambda r, j: Cc[r][j] + (0,)
    return (mul(mul(c(0, 4), f0), g0), mul(mul(c(1, 5), f1), g1), c(2, 6), add(mul(mul(c(0, 5), f0), g1), mul(mul(c(1, 4), f1), g0)), add(mul(c(0, 6), f0), mul(c(2, 4), g0)), add(mul(c(1, 6), f1), mul(c(2, 5), g1)))
def matN(N, S, Z, W, k0):
    p = N.pairs()[0]
    s = [S[0], S[1], ONE, S[2]]
    x = [inv(S[0]), inv(S[1]), ONE, inv(S[2])]
    ir = N.pairs()[1]
    xs = [ONE if j == k0 else mul(s[k0], x[j]) for j in range(4)]
    sg = mul(s[k0], s[k0])
    Zs = {}
    for (i, j), r in ir.items():
        d = sub(xs[i], xs[j])
        Zs[i, j] = Zs[j, i] = mul(mul(d, d), r)
    off = lambda f, i: add(add(add(*(ZERO if j == i else f(i, j) for j in (0, 1))), ZERO if i == 2 else f(i, 2)), ZERO if i == 3 else f(i, 3))
    fp = lambda i, j: p[i][j]
    fz = lambda i, j: mul(p[i][j], Zs[i, j])
    fw = lambda i, j: mul(p[i][j], W[i, j])
    dg = [add(ONE, hf(off(fp, i))) for i in range(4)]
    M = []
    for r in range(7):
        i = rI[r]
        row = []
        for c in range(7):
            k = cI[c]
            if c < 3:
                row.append((dg[i] if k == i else neg(hf(p[i][k]))) if r < 4 else th(off(fw, i)) if k == i else neg(th(fw(i, k))))
            elif k == k0:
                row.append(ZERO if r < 4 else ONE)
            elif r < 4:
                row.append(th(off(fz, i)) if k == i else neg(th(fz(i, k))))
            else:
                row.append(mul(sg, dg[i] if k == i else neg(hf(p[i][k]))))
        M.append(row)
    return M
def hnum(Cc, R, om, rhoN, bN, c, S):
    f = (mul(c[3], S[0]), mul(c[4], S[1]), ONE)
    g = (mul(c[0], S[0]), mul(c[1], S[1]), ONE)
    X0 = [up2(*Cc[r][4]) * szD(g[0]) + up2(*Cc[r][5]) * szD(g[1]) + up2(*Cc[r][6]) * SC for r in range(7)]
    F = (szD(f[0]), szD(f[1]), SC)
    return (f, g, X0, sum((F[i] * (sum((R[i][k] * X0[k] for k in range(7))) * (SC - rhoN) + rhoN * rhoN * om[i] * bN) for i in range(3))))
def hcert(N, S, c):
    zw = zpairs(N, S)
    if not zw:
        return None
    best = None
    for k0 in (0, 1, 3):
        M = matN(N, S, *zw, k0)
        Mc = np.array([[cc(d) for d in r] for r in M]) / SC
        try:
            Ci = np.linalg.inv(Mc)
        except np.linalg.LinAlgError:
            continue
        if not np.isfinite(Ci).all() or np.abs(Ci).max() > 1000000000000000.0:
            continue
        t = float(max(np.linalg.eigvals(np.abs(Ci) @ (np.array([[float(d[2]) for d in r] for r in M]) / SC)).real))
        if best is None or t < best[0]:
            best = (t, k0, M, Ci)
    if best is None or best[0] >= 0.97:
        return None
    _, k0, M, Ci = best
    C = [[(round(z.real * SC), round(z.imag * SC)) for z in r] for r in Ci]
    R = resid(C, M)
    T = np.array(R, float) / SC
    ev, V = np.linalg.eig(T)
    i0 = int(np.argmax(ev.real))
    v = np.abs(V[:, i0].real)
    v = v + 1e-12 * v.max()
    if ev[i0].real >= 0.97:
        return None
    om = [max(1, round(float(x / v.max()) * (1 << 60))) for x in v]
    rhoN = max((-(-sum((R[r][k] * om[k] for k in range(7))) // om[r]) for r in range(7)))
    if rhoN >= SC:
        return None
    f, g, X0, _ = hnum(C, R, om, rhoN, 0, c, S)
    bN = max((-(-X0[r] // om[r]) for r in range(7)))
    lhs = hnum(C, R, om, rhoN, bN, c, S)[3]
    ep = -(-lhs // ((SC - rhoN) * SC2 * SC))
    return (k0, C, om, rhoN, bN, ep, tuple((wid(x) for x in lhsL(C, f[0], f[1], g[0], g[1]))))
def hB(N, S, c, h):
    zw = zpairs(N, S)
    if not zw:
        return False
    k0, C, om, rhoN, bN, ep, L = h
    R = resid(C, matN(N, S, *zw, k0))
    f, g, X0, lhs = hnum(C, R, om, rhoN, bN, c, S)
    return all((om[r] > 0 and sum((R[r][k] * om[k] for k in range(7))) <= rhoN * om[r] and (X0[r] <= bN * om[r]) for r in range(7))) and rhoN < SC and (lhs <= ep * (SC - rhoN) * SC2 * SC) and all((leB(a, b) for a, b in zip(lhsL(C, f[0], f[1], g[0], g[1]), L)))
CL4 = np.array([[1, a0, a1, a3] for a0 in (1, -1) for a1 in (1, -1) for a3 in (1, -1)], float)
SG = np.array([[1, S0, S1, S3] for S0 in (1, 0) for S1 in (1, 0) for S3 in (1, 0)], float)
PA = (CL4[:, None, :] * SG[None]).reshape(64, 4)
QA_ = (CL4[:, None, :] * (1 - SG)[None]).reshape(64, 4)
def t1margin(v):
    z = np.array([SC, cc(v[0]), cc(v[1]), cc(v[2])])
    R = v[0][2] + v[1][2] + v[2][2]
    return float((np.abs(np.abs(PA @ z) - np.abs(QA_ @ z)).min() - R) / np.abs(z).sum())
class Stat:
    best = -2.0
def leaf(N, S, info, hok=True):
    c = wv(N, S)
    m = t1margin(c[3:])
    info['m'] = min(info.get('m', 9.0), m)
    if m < -1e-07:
        bad = [1]
    else:
        bad = t1bad(c[3:])
    if not bad:
        return ('t1', c)
    if hok:
        bad = t1bad(c[3:])
    if hok:
        info['nbad'] = max(info.get('nbad', 0), len(bad))
    if not hok or any((not nzB(q, 0) for _, (p, q) in bad)):
        return None
    h = hcert(N, S, c)
    if h is None:
        return None
    info['rho'] = max(info.get('rho', 0.0), h[3] / SC)
    return ('h', c, h) if all((clsB(h[6], h[5], k, *pq) for k, pq in bad)) else None
def rel(d):
    m = abs(cc(d))
    return d[2] / m if m else math.inf
def ext(N, S, info, hok=True):
    if len(S) == 3:
        return leaf(N, (S[0], S[1], S[2]), info, hok)
    best = None
    for y in (0, 1, 2):
        if y in S:
            continue
        for x in S:
            e = lin(N, y, x, S[x])
            if e and rel(e) < 0.9 and (best is None or rel(e) < best[0]):
                best = (rel(e), 'lin', y, x, e)
        q = N.quad(y)
        if q:
            r = ((q[0], q[1], q[8]), (q[2], q[3], q[9]))
            dead = [next((x for x in S if noB(N, x, y, S[x], r[k])), None) for k in (0, 1)]
            if dead[0] is not None and dead[1] is not None:
                return ('quad', y, q, ('no', dead[0], y), ('no', dead[1], y))
            if dead[0] is not None or dead[1] is not None:
                k = 0 if dead[0] is None else 1
                if best is None or rel(r[k]) < best[0]:
                    best = (rel(r[k]), 'quad', y, q, k, dead[1 - k], r[k])
        else:
            o = N.one(y)
            if o:
                d = (o[0], o[1], o[8])
                if rel(d) < 0.9 and (best is None or rel(d) < best[0]):
                    best = (rel(d), 'one', y, o, d)
    if best is None:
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
        t1 = ext(N, {x: (q[0], q[1], q[8])}, i1, hok)
        info['score'] = max(info['score'], min(0.5, i1.get('m', -2.0)) if t1 is None else info['score'])
        if t1 is None:
            continue
        i2 = {}
        t2 = ext(N, {x: (q[2], q[3], q[9])}, i2, hok)
        if t2 is not None:
            return ('quad', x, q, t1, t2)
        info['score'] = max(info['score'], i2.get('m', -2.0))
        info.update({k: v for k, v in i2.items() if k in ('nbad', 'rho')})
    for x in (2, 0, 1):
        o = N.one(x)
        if not o or rel((o[0], o[1], o[8])) >= 0.9:
            continue
        i1 = {}
        t = ext(N, {x: (o[0], o[1], o[8])}, i1, hok)
        if t is not None:
            return ('one', x, o, t)
        info['score'] = max(info['score'], i1.get('m', -2.0))
    return None
def rtB(N, t, S, hok=True):
    k = t[0]
    if k == 'quad':
        _, x, q, a, b = t
        return quadB(N.P[x], N.b[x], N.Q[x], q) and rtB(N, a, {**S, x: (q[0], q[1], q[8])}, hok) and rtB(N, b, {**S, x: (q[2], q[3], q[9])}, hok)
    if k == 'one':
        _, x, q, a = t
        return oneB(N.P[x], N.b[x], N.Q[x], q) and rtB(N, a, {**S, x: (q[0], q[1], q[8])}, hok)
    if k == 'lin':
        _, y, x, e, a = t
        return x in S and linB(N, y, x, S[x], e) and rtB(N, a, {**S, y: e}, hok)
    if k == 'no':
        return t[1] in S and t[2] in S and noB(N, t[1], t[2], S[t[1]], S[t[2]])
    if len(S) < 3:
        return False
    s = (S[0], S[1], S[2])
    c = t[1]
    if not wvB(N, s, c):
        return False
    if k == 't1':
        return not t1bad(c[3:])
    if not hok:
        return False
    return N.pairs() is not None and hB(N, s, c, t[2]) and all((clsB(t[2][6], t[2][5], c_, *psd(c[3:], c_)) for c_ in CLS))
def check(o, A, B, T, t, hok=True):
    N = CD(o, A, B, T)
    return N.ok and rtB(N, t, {}, hok)
def z_(v):
    return '(%d)' % v if v < 0 else '%d' % v
def dl(d):
    return '⟨%d, %d, %d⟩' % d
def lean(t):
    k = t[0]
    if k == 'quad':
        return '.quad %d ⟨%s⟩\n (%s)\n (%s)' % (t[1], ', '.join(('%d' % v for v in t[2])), lean(t[3]), lean(t[4]))
    if k == 'one':
        return '.one %d ⟨%s⟩ (%s)' % (t[1], ', '.join(('%d' % v for v in t[2])), lean(t[3]))
    if k == 'lin':
        return '.lin %d %d %s (%s)' % (t[1], t[2], dl(t[3]), lean(t[4]))
    if k == 'no':
        return '.no %d %d' % (t[1], t[2])
    w = '⟨%s⟩' % ', '.join((dl(d) for d in t[1]))
    if k == 't1':
        return '.t1 %s' % w
    k0, C, om, rhoN, bN, ep, L = t[2]
    return '.h %s\n  ⟨%d, [%s], [%s], %d, %d, %d, ⟨%s⟩⟩' % (w, k0, ',\n   '.join(('[%s]' % ', '.join(('(%d, %d)' % v for v in r)) for r in C)), ', '.join(('%d' % v for v in om)), rhoN, bN, ep, ', '.join((dl(d) for d in L)))
def kinds(t):
    if t[0] in ('t1', 'h', 'no'):
        return [t[0]]
    if t[0] == 'one':
        return ['one'] + kinds(t[3])
    return kinds(t[3]) + kinds(t[4]) if t[0] == 'quad' else kinds(t[4])
