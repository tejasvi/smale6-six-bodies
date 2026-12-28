"""pairtest.py: one test in exact integers, for the end blocks of number 26 in the easy classes (bestP: the best pair of equations on a block and its quotient, below 1 = passed); bodies = (c, h, x, y, r): twice the mass centre, twice its half width, doubled position, radius"""
import math
def isq_up(n):
    if n == 0: s = 1 << 1
    else: s = 1 << ((n.bit_length() - 1) // 2 + 1)
    for _ in range(4): s = (s + (n // s if s else 0)) // 2 + 1
    return s
up = isq_up; lo = lambda n: n // up(n)
class Bd:
    __slots__ = ("c", "h", "x", "y", "r")
    def __init__(s, l, u, x, y, r): s.c, s.h, s.x, s.y, s.r = l + u, max(0, u - l), x, y, r
dn = lambda a, b: (a.x - b.x) ** 2 + (a.y - b.y) ** 2; cu = lambda a, b: up(dn(a, b)); cl = lambda a, b: lo(dn(a, b)); ro = lambda a, b: a.r + b.r; dU = lambda a, b: cu(a, b) + ro(a, b); dL = lambda a, b: max(0, cl(a, b) - ro(a, b)); div = lambda a, b: a // b if b else 0
SS = 1 << 320; er = lambda x, y: abs(x[0]) * y[1] + abs(y[0]) * x[1] + x[1] * y[1]; add = lambda x, y: (x[0] + y[0], x[1] + y[1]); sub = lambda x, y: (x[0] - y[0], x[1] + y[1]); dbl = lambda x: (2 * x[0], 2 * x[1]); sg = lambda b, x: (-x[0], x[1]) if b else x; mul = lambda D, x, y: (x[0] * y[0] // D, 2 + er(x, y) // D)
mV = lambda a: (a.c, a.h); fe = lambda A, B, C, D: 2 + max(0, div(A, B) - div(C, D)); cb = lambda n: n ** 3; sq = lambda n: n * n
def cx(a, b): return a.x - b.x, a.y - b.y
cmul = lambda u, v: (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0]); cj = lambda u: (u[0], -u[1])
def xG(S, a, b, c): return (S * cmul(cx(c, a), cj(cx(b, a)))[0] // dn(b, a), fe(S * dU(c, a), dL(b, a), S * cl(c, a), cu(b, a)))
def gG(S, a, b, i, j): return (S * dn(b, a) * cmul(cx(b, a), cj(cx(i, j)))[0] // sq(dn(i, j)), fe(S * cb(dU(b, a)), cb(dL(i, j)), S * dn(b, a) * cl(b, a), dn(i, j) * cu(i, j)))
def kG(S, a, b, i, j): w = cmul(cx(b, a), cj(cx(i, j))); return (S * cmul(w, w)[0] // sq(dn(i, j)), fe(S * sq(dU(b, a)), sq(dL(i, j)), S * dn(b, a), dn(i, j)))
def dtm(x, y, z, w): """(|value|, error)"""; return abs(x[0] * y[0] - z[0] * w[0]), er(x, y) + er(z, w)
def mB1(D, sab, ma, mb, mc, md, tc, td, gac, gbc, gad, gbd, gcd, kac, kbc, kad, kbd):
    P, Q = mul(D, mc, sub(gbc, gac)), mul(D, md, sub(gbd, gad)); A = sub(add(mul(D, mc, sub(kbc, kac)), mul(D, md, sub(kbd, kad))), sg(sab, add(ma, mb)))
    return dtm(sub(dbl(add(sub(add(mul(D, add(ma, mc), gac), mul(D, mb, gbc)), mul(D, md, gcd)), mul(D, tc, P))), A), sub(dbl(add(sub(add(mul(D, add(ma, md), gad), mul(D, mb, gbd)), mul(D, mc, gcd)), mul(D, td, Q))), A), dbl(add(mul(D, md, add(gcd, gad)), mul(D, tc, Q))), dbl(add(mul(D, mc, add(gcd, gac)), mul(D, td, P))))
def mG(sab, sac, sad, sbc, sbd, scd, a, b, c, d):
    """error / |determinant| (< 1 = passed)"""
    if not (dL(b, a) and dL(c, a) and dL(c, b) and dL(d, a) and dL(d, b) and dL(c, d)): return 1e9
    S = SS; v, e = mB1(S, sab, mV(a), mV(b), mV(c), mV(d), xG(S, a, b, c), xG(S, a, b, d), sg(sac, gG(S, a, b, c, a)), sg(sbc, gG(S, a, b, c, b)), sg(sad, gG(S, a, b, d, a)), sg(sbd, gG(S, a, b, d, b)), sg(scd, gG(S, a, b, c, d)), sg(sac, kG(S, a, b, c, a)), sg(sbc, kG(S, a, b, c, b)), sg(sad, kG(S, a, b, d, a)), sg(sbd, kG(S, a, b, d, b)))
    return 1e9 if v == 0 else float(e / v) if e / v < 1e9 else 1e9
O = 1 << 64; PK = {(0, 1): 0, (0, 2): 1, (0, 3): 2, (1, 2): 3, (1, 3): 4, (2, 3): 5}
def sb(c, i, j): return (c >> 5 - PK[(i, j)]) & 1 == 1 if i < j else not sb(c, j, i)
def bodies(ch, b):
    """seven intervals in the unit 2^-64"""
    nu = lambda x, y: up(x * x + y * y); W = (b[6] + b[7], b[8] + b[9], nu(b[7] - b[6], b[9] - b[8])); V = (b[10] + b[11], b[12] + b[13], nu(b[11] - b[10], b[13] - b[12])); Z = (4 * O, 4 * O, 0); E = (6 * O, 4 * O, 0); P = [Z] + ([E, W, V] if ch == 0 else [W, E, V] if ch == 1 else [W, V, E]); M = [(b[0], b[1]), (b[2], b[3]), (b[4], b[5]), (O, O)]; return [Bd(*M[i], *P[i]) for i in range(4)]
def bestG(cl_, ch, b):
    B = bodies(ch, b); o = []
    for i in range(4):
        for j in range(i + 1, 4): c, d = [k for k in range(4) if k not in (i, j)]; o.append((mG(sb(cl_, i, j), sb(cl_, i, c), sb(cl_, i, d), sb(cl_, j, c), sb(cl_, j, d), sb(cl_, c, d), B[i], B[j], B[c], B[d]), (i, j)))
    return min(o)
# ---- the pair form
CD = [(2, 3), (1, 3), (1, 2), (0, 3), (0, 2), (0, 1)]; ZP = [(y, t) for y in range(6) for t in range(y + 1, 6)]
tV = lambda a, b: (a.x - b.x, ro(a, b))
def gV(D, a, b): n = dn(a, b); return (D ** 4 * (a.x - b.x) // sq(n), 2 + max(0, div(D ** 4, cb(dL(a, b))) - div(D ** 4, n * cu(a, b))))
def kV(D, a, b): n = dn(a, b); w = cmul(cx(a, b), cx(a, b)); return (D ** 3 * w[0] // sq(n), 2 + max(0, div(D ** 3, sq(dL(a, b))) - div(D ** 3, n)))
def rows(D, cl_, ch, B):
    f = ch + 1; un = [i for i in range(1, 4) if i != f]; R = []
    for i in range(4):
        rr = qr = (0, 0); ic = [(0, 0), (0, 0)]; iq = [(0, 0), (0, 0)]
        for j in range(4):
            if j == i: continue
            s = sb(cl_, i, j); m = mV(B[j]); rr = add(rr, sg(s, mul(D, m, kV(D, B[i], B[j])))); qr = add(qr, mul(D, m, tV(B[i], B[j]))); h = dbl(sg(s, mul(D, m, gV(D, B[i], B[j]))))
            for x in range(2):
                if un[x] == i: ic[x] = sub(ic[x], h); iq[x] = add(iq[x], m)
                if un[x] == j: ic[x] = add(ic[x], h); iq[x] = sub(iq[x], m)
        R.append((rr, qr, ic, iq))
    return R
def coef(D, R, u, v, x): U, V = R[u], R[v]; return sub(add(mul(D, U[2][x], V[1]), mul(D, U[0], V[3][x])), add(mul(D, V[2][x], U[1]), mul(D, V[0], U[3][x])))
def bestP(cl_, ch, b, zs=range(15)):
    B = bodies(ch, b); D = 2 * O; o = []
    if any(dL(B[i], B[j]) == 0 for i in range(4) for j in range(i)): return 1e9, None
    R = rows(D, cl_, ch, B)
    for z in zs: (u, v), (p, q) = CD[ZP[z][0]], CD[ZP[z][1]]; val, e = dtm(coef(D, R, u, v, 0), coef(D, R, p, q, 1), coef(D, R, u, v, 1), coef(D, R, p, q, 0)); o.append((float(e / val) if val else 1e9, z))
    return min(o)
