"""The numbers of the records that the joining files compare."""
from math import isqrt
from rr_twin_v1 import *
nzW = lambda W: no0(W[0]) and no0(W[1])
sq = lambda c1, c2, d: (c1 - d, c1 + d, c2 - d, c2 + d)
z = lambda B, j: rOf(B[j])
def root4(n):
    r = isqrt(isqrt(n))
    while r ** 4 < n: r += 1
    return r
def recB1(pc, h, B):
    bad = [n for n, ok in (('posB', posB(B)), ('e', no0(z(B, 3))), ('box', box1(pc, h))) if not ok]
    v = inv(z(B, 3)) if not bad else None
    if not bad and v is None: bad.append('1/e')
    if bad: return None, bad, False
    P = aR(pc, h); P2 = mul(P, P); P3 = mul(P2, P); V = sq(*v); W = (mul(mul(P3, z(B, 4)), V), V); return v, [], nzW(W)
def recQ(kd, tau, vi, pc, h, B):
    P = aR(pc, h); P2 = mul(P, P); T = ONE if tau == 1 else neg(ONE); n12 = nI(z(B, 12))[1]; dl = root4(n12 * U ** 3); S = (-dl, dl, -dl, dl)
    vr = lambda i: ONE if i == vi else z(B, 8 + i) if i < vi else z(B, 7 + i); u = lambda i: add(z(B, 3 + i), mul(vr(i), S))
    E = add(mul(z(B, 0), T), mul(P2, u(0))) if kd == 'C' else u(0); M = sub(ONE, P2)
    bad = [n for n, ok in (('posB', posB(B)), ('p', no0(P)), ('e', no0(E)), ('1-p2', no0(M)), ('box', box1(pc, h))) if not ok]
    if bad: return None, bad
    V, Q, N = inv(E), inv(P), inv(M)
    if None in (V, Q, N): return None, ['inverse']
    v, q, m = sq(*V), sq(*Q), sq(*N)
    if kd == 'C': W = (mul(u(1), v), v)
    else: W = (mul(m, add(mul(add(ONE, P2), T), mul(P2, mul(u(1), v)))), v)
    nq = sub(mul(vr(1), E), mul(z(B, 4), mul(P2, vr(0)) if kd == 'C' else vr(0)))
    bad = [n for n, ok in (('d25 or d35', nzW(W)), ('two different', no0(vr(0)) or no0(vr(1))), ('SIG or kernel', no0(z(B, 12)) or no0(nq))) if not ok]
    return (dl,) + V + Q + N, bad
def recT(pc, h, B):
    P = aR(pc, h); P2 = mul(P, P); M = sub(ONE, P2)
    bad = [n for n, ok in (('posB', posB(B)), ('p', no0(P)), ('1-p2', no0(M)), ('box', box1(pc, h)), ('C has 0', no0(z(B, 5)))) if not ok]
    if bad: return None, bad
    up = lambda R: isqrt(nI(R)[1] * U) + 1; nA, nB, nC = up(z(B, 3)), up(z(B, 4)), up(z(B, 5)); lC = isqrt(nI(z(B, 5))[0] * U)
    f = lambda r: nA * r * r + nB * U * r + nC * U * U <= r ** 3; lo, hi = 1, U
    while not f(hi): hi *= 2
    while hi - lo > max(1, hi >> 30):
        k = (lo + hi) // 2
        if f(k): hi = k
        else: lo = k
    r = hi; g = lambda d: 2 * nA * d + nB * U <= 3 * d * d; lo, hi = 0, U
    while not g(hi): hi *= 2
    while hi - lo > 1:
        k = (lo + hi) // 2
        if k > 0 and g(k): hi = k
        else: lo = k
    d = hi; Q, N = inv(P), inv(M)
    if None in (Q, N): return None, ['inverse']
    if not d ** 3 + nA * d * d + nB * U * d < lC * U * U: return None, ['double root not excluded']
    G = (-r, r, -r, r); K6 = add(add(z(B, 6), mul(z(B, 7), G)), mul(z(B, 8), mul(G, G))); We = mul(sq(*N), add(mul(add(ONE, P2), neg(ONE)), mul(P2, K6)))
    if lC <= 0 or not no0(We): return None, ['d25']
    return (nA, nB, nC, lC, r, d) + Q + N, []
