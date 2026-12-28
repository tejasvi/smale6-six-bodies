"""The records of one certificate, all kinds."""
import math
from math import isqrt
from rr_twin_v1 import *
import rec_twin_v1 as V, rec5_twin_v2 as R5
sq = V.sq; z = lambda B, j: rOf(B[j]); U4 = U ** 4
def wP5(kd, tau, vi, pc, h, B, D, v, q, m):
    """K5.wQ"""
    F = R5.frame(kd, tau, vi, pc, h, B, D); P, P2, P3, T, L, vr, u, E = F; A = z(B, 0); X, Q, M = sq(*v), sq(*q), sq(*m)
    if kd == 'C': return mul(u(1), X), X, mul(mul(u(4), Q), X), mul(mul(u(2), Q), X), mul(u(3), X)
    if kd == 'D1': return mul(M, add(mul(L, T), mul(P2, mul(u(1), X)))), X, mul(mul(u(4), mul(Q, Q)), X), mul(u(2), X), mul(u(3), X)
    if kd == 'D2': return mul(mul(M, add(mul(mul(A, T), L), mul(u(1), P2))), X), X, mul(mul(u(4), Q), X), mul(u(2), X), mul(mul(u(3), Q), X)
    if kd == 'B1': return mul(mul(u(1), P3), X), X, mul(mul(mul(u(1), P2), u(4)), X), mul(u(2), X), mul(mul(mul(u(1), P3), u(3)), X)
    return mul(u(1), X), X, mul(u(4), Q), u(2), mul(u(3), X)
kR = lambda B, i, G: add(add(z(B, i), mul(z(B, i + 1), G)), mul(z(B, i + 2), mul(G, G)))
sT = lambda r: (-r, r, -r, r)
def wT(pc, h, B, r, Q, N):
    P = aR(pc, h); P2 = mul(P, P); G = sT(r); q = sq(*Q); m = sq(*N)
    return mul(m, add(mul(add(ONE, P2), neg(ONE)), mul(P2, kR(B, 6, G)))), G, mul(kR(B, 15, G), mul(q, q)), mul(kR(B, 9, G), G), mul(kR(B, 12, G), G)
up = lambda R: isqrt(nI(R)[1] * U) + 1            # hiT holds: nI.2 * U <= n^2
dn = lambda R: isqrt(max(0, nI(R)[0]) * U)         # loT holds: l^2 <= nI.1 * U
def rootr(B):
    nA, nB, nC = up(z(B, 3)), up(z(B, 4)), up(z(B, 5)); f = lambda r: nA * r * r + nB * U * r + nC * U * U <= r ** 3; hi = U
    while not f(hi): hi *= 2
    lo = 0
    while hi - lo > max(1, hi >> 30):
        k = (lo + hi) // 2
        if k > 0 and f(k): hi = k
        else: lo = k
    return nA, nB, nC, hi
from fractions import Fraction as Fr
def rnd_up(x): return -((-x.numerator * U) // x.denominator)      # a rational number as units, upwards
def rnd_dn(x): return (x.numerator * U) // x.denominator
def mulM(X, m, n): return (m[0] * n[0], m[0] * n[1] + m[1] * n[0], m[0] * n[2] + m[1] * n[1] * (X * X) + m[2] * n[0])
def addM(m, n): return (m[0] + n[0], m[1] + n[1], m[2] + n[2])
def JM(X, K4, M2, A4, H, Uu, Vv):
    g2 = (X * X, Fr(2), Fr(1)); c = lambda a: (a, Fr(0), Fr(0)); h2 = mulM(X, c(M2), mulM(X, H, H))
    return addM(mulM(X, mulM(X, Vv, mulM(X, Vv, Vv)), addM(mulM(X, c(K4), g2), h2)), mulM(X, mulM(X, Uu, mulM(X, Uu, Uu)), mulM(X, h2, addM(c(Fr(1)), mulM(X, c(A4), g2)))))
def tripN(pc, h, B, nA, nB):
    """the 28 numbers of C2J.C1.TripN, or a reason; every inequality of TripQ.ok is tested exactly"""
    P = aR(pc, h); P2 = mul(P, P); M = sub(ONE, P2); L = add(ONE, P2); X = min(-(-nA // 3), isqrt(nB * U // 3) + 1); X = X if nA <= 3 * X or nB * U <= 3 * X * X else X + 1; G = sT(X)
    hR = add(neg(L), mul(P2, kR(B, 6, G))); LA = mul(L, z(B, 0)); W = sub(mul(LA, LA), mul(M, M)); D1 = add(z(B, 16), mul(add(z(B, 17), z(B, 17)), G)); kD = kR(B, 15, G)
    n = [X, up(P), dn(z(B, 0)), up(z(B, 0)), dn(M), up(M), dn(L), up(L), dn(z(B, 1)), up(z(B, 1)), dn(z(B, 2)), up(z(B, 2)), dn(hR), up(hR), dn(kD), up(kD), up(kR(B, 9, G)), up(kR(B, 12, G)), up(W), up(D1), up(z(B, 17)), up(z(B, 11)), up(z(B, 14))]
    if any(n[i] <= 0 for i in (2, 4, 6, 8, 10, 12, 14)): return None, 'a lower bound is 0'
    q = lambda v: Fr(v, U); X_, Pp, al, ah, Ml, Mh, Ll, Lh, r2l, r2h, r3l, r3h, hl, hh, Dl, Dh, U0, V0, W_, D1_, D2, U2, V2 = [q(v) for v in n]
    N0h = Mh * Lh ** 2 * (r3h * ah ** 2); N0l = Ml * Ll ** 2 * (r3l * al ** 2); Y = q(rnd_up(N0h * X_ / (r2l * hl ** 2))); Y2 = q(rnd_up((N0h + r2h * hh * Y ** 2 * X_) / (r2l * hl ** 2))); E = q(rnd_dn((N0l - r2h * hh * Y ** 2 * X_) / (r2h * hh)))
    if E <= 0: return None, 'E'
    e = 1 - ah ** 2 * X_ ** 2
    if e <= 0: return None, 'a x'
    Uh = q(rnd_up(U0 * ah ** 2 / e)); Vh = q(rnd_up(V0 * (Lh ** 2 * ah ** 2 * (hh * Y) + V0 ** 2 * W_ * (hh * Y + Lh ** 2 * ah ** 2)) / (Ll ** 2 * al ** 2 * hl ** 2))); J = JM(X_, Lh ** 4 * ah ** 4, Mh ** 2, ah ** 4, (hh, Y, Y2 * X_), (U0, Uh, U2), (V0, Vh, V2))
    l = Dh ** 2 * Pp ** 6 * (J[1] + J[2]) + ah ** 4 * Dh ** 5 * Mh ** 2 * Y ** 2 * X_ + 6 * ah ** 4 * Dh ** 4 * D1_ * Mh ** 2 * hh * Y + 3 * (Dh * D2 + D1_ ** 2) * Pp ** 6 * J[0]; r = 2 * al ** 4 * Dl ** 5 * Ml ** 2 * E
    if not l < r: return None, 'triple root not excluded'
    return n + [int(v * U) for v in (Y, Y2, E, Uh, Vh)], float(r / l)
def triD(pc, h, B):
    bad = [n for n, ok in (('posB', V.posB(B) if hasattr(V, 'posB') else B[1][0] - B[1][2] > 0 and B[2][0] - B[2][2] > 0), ('p', no0(aR(pc, h))), ('box', box1(pc, h))) if not ok]
    if bad: return None, bad
    P = aR(pc, h); P2 = mul(P, P); nA, nB, nC, r = rootr(B); hR = add(neg(add(ONE, P2)), mul(P2, kR(B, 6, sT(r))))
    if not no0(hR): return None, ['d25']
    Q, N = inv(P), inv(sub(ONE, P2)); T, m = tripN(pc, h, B, nA, nB)
    if T is None: return None, [m]
    c0 = no0(z(B, 5)); q9 = add(add(mul(z(B, 9), z(B, 9)), mul(z(B, 9), z(B, 12))), mul(z(B, 12), z(B, 12)))
    if not c0 and not no0(q9): return None, ['Z9^2 + Z9 Z12 + Z12^2']
    return (nA, nB, nC, 1, r, 1) + Q + N, T, c0
def records(typ, kd, tau, vi, pc, h, B):
    if typ == 'single' and kd == 'A1':
        bad = recLA1(pc, h, B)
        if bad: return [], bad
        P = aR(pc, h); return [dict(form='A1loss', k=1, l=1, c='I', EW=(mul(mul(mul(P, P), P), z(B, 3)), z(B, 4), z(B, 7), z(B, 5), z(B, 6)), num=())], []
    if typ == 'single':
        v, bad, stay = V.recB1(pc, h, B)
        if v is None: return [], bad
        P = aR(pc, h); P2 = mul(P, P); P3 = mul(P2, P); X = sq(*v); W = (mul(mul(P3, z(B, 4)), X), X, mul(mul(P2, mul(z(B, 4), z(B, 7))), X), mul(z(B, 5), X), mul(mul(P3, mul(z(B, 4), z(B, 6))), X)); return [dict(form='B1' if stay else 'B1Z', k=1, l=0 if stay else 1, c='-' if stay else 'Z', W=W, num=v)], []
    if typ == 'pair':
        n, bad = R5.two(kd, tau, vi, pc, h, B)
        if bad == ['SIG or kernel']: bad = []
        if not bad: d = n[0]; return [dict(form='two7', k=2, l=0, c='-', W=wP5(kd, tau, vi, pc, h, B, sT(d), n[1:4], n[4:7], n[7:10]), num=n)], []
        out = []; why = list(bad)
        for sg in (1, -1):
            n, b = R5.half(kd, tau, vi, pc, h, B, sg)
            if not b: out.append(dict(form='half6', sg=sg, k=1, l=0, c='-', W=wP5(kd, tau, vi, pc, h, B, sq(n[0], n[1], n[3]), n[4:7], n[7:10], n[10:13]), num=n))
        return out, [] if len(out) == 2 else why
    if tau != -1: return [], ['program Tp']
    n, bad = V.recT(pc, h, B)
    if not bad: return [dict(form='tri', k=3, l=0, c='-', W=wT(pc, h, B, n[4], n[6:9], n[9:12]), num=n)], []
    x = triD(pc, h, B)
    if x[0] is None: return [], bad + x[1]
    n, T, c0 = x; return [dict(form='triN' if c0 else 'triD', k=3, l=0 if c0 else 1, c='-' if c0 else 'D', W=wT(pc, h, B, n[4], n[6:9], n[9:12]), num=n, trip=T)], []
