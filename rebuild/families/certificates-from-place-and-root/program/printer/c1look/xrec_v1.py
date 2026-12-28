"""The record C2J.C1.XRec of one certificate: chart, box, rectangles."""
from math import isqrt
from rr_twin_v1 import *
import rec_twin_v1 as V, rec5_twin_v2 as R5, rec_all_v2 as RA
z = lambda B, j: rOf(B[j]); sT = RA.sT; kR = RA.kR
pos = lambda B: B[1][0] - B[1][2] > 0 and B[2][0] - B[2][2] > 0
def base(pc, h, B): return [n for n, ok in (('posB', pos(B)), ('box', box1(pc, h))) if not ok]
def tnums(B):
    """the six numbers nA nB nC lC r d of rootB as V.recT takes them, or a reason"""
    up = lambda R: isqrt(nI(R)[1] * U) + 1; nA, nB, nC = up(z(B, 3)), up(z(B, 4)), up(z(B, 5)); lC = isqrt(nI(z(B, 5))[0] * U) if nI(z(B, 5))[0] > 0 else 0
    if lC <= 0: return None
    r = RA.rootr(B)[3]; g = lambda d: 2 * nA * d + nB * U <= 3 * d * d; lo, hi = 0, U
    while not g(hi): hi *= 2
    while hi - lo > 1:
        k = (lo + hi) // 2
        if k > 0 and g(k): hi = k
        else: lo = k
    d = hi; return (nA, nB, nC, lC, r, d) if d ** 3 + nA * d * d + nB * U * d < lC * U * U else None
def xrecords(typ, kd, tau, vi, pc, h, B):
    bad = base(pc, h, B)
    if bad: return [], bad
    Z8 = [z(B, j) for j in range(8)]
    if typ == 'single':
        if kd == 'A1':
            if not no0(Z8[4]): return [], ['f']
            s = no0(Z8[3]); return [dict(form='A1s' if s else 'A1', t='A1', k=1, l=0 if s else 1, c='-' if s else 'I', Z=Z8, num=())], []
        if not no0(Z8[3]): return [], ['e']
        s = no0(Z8[4]); return [dict(form='B1' if s else 'B1Z', t='B1', k=1, l=0 if s else 1, c='-' if s else 'Z', Z=Z8, num=())], []
    if typ == 'pair':
        t = kd if kd in ('A1', 'B1') else kd + ('+' if tau == 1 else '-'); n12 = nI(z(B, 12))[1]; dl = R5.root4(n12 * U ** 3)
        def rec(D, w, form, num, **k):
            F = R5.frame(kd, tau, vi, pc, h, B, D); u = F[6]; w_ = [n for n, ok in (('e', no0(F[7])), ('d25', no0(R5.nz25(kd, F, B)))) if not ok]; return (None if w_ else dict(form=form, t=t, k=w, l=0, c='-', Z=Z8[:3] + [u(i) for i in range(5)], num=num, **k)), w_
        r, w = rec(sT(dl), 2, 'two', (dl,)); vr = R5.frame(kd, tau, vi, pc, h, B, sT(dl))[5]
        if r and not (no0(vr(0)) or no0(vr(1))): r, w = None, ['two different']
        if r: return [r], []
        out = []
        for sg in (1, -1):
            q = R5.root_box(B, sg)
            if q is None: return [], w
            r, _ = rec((q[0] - q[3], q[0] + q[3], q[1] - q[3], q[1] + q[3]), 1, 'half', q, sg=sg)
            if r: out.append(r)
        return out, [] if len(out) == 2 else w
    if tau != -1: return [], ['program Tp']
    P = aR(pc, h); P2 = mul(P, P); r = RA.rootr(B); hh = lambda r_: no0(add(neg(add(ONE, P2)), mul(P2, kR(B, 6, sT(r_))))); G = sT(r[3])
    if not hh(r[3]): return [], ['d25']
    ZT = lambda G: Z8[:3] + [G, kR(B, 6, G), kR(B, 9, G), kR(B, 12, G), kR(B, 15, G)]; n = tnums(B)
    if n: return [dict(form='tri', t='T', k=3, l=0, c='-', Z=ZT(sT(n[4])), num=n + (0,) * 6)], []
    T, m = RA.tripN(pc, h, B, r[0], r[1])
    if T is None: return [], [m]
    N = (r[0], r[1], r[2], 1, r[3], 1) + (0,) * 6
    if no0(z(B, 5)): return [dict(form='triN', t='T', k=3, l=0, c='-', Z=ZT(G), num=N, trip=T)], []
    q9 = add(add(mul(z(B, 9), z(B, 9)), mul(z(B, 9), z(B, 12))), mul(z(B, 12), z(B, 12)))
    return ([dict(form='triD', t='T', k=3, l=1, c='D', Z=ZT(G), num=N, trip=T)], []) if no0(q9) else ([], ['Z9^2 + Z9 Z12 + Z12^2'])
def dat(P, t, Z):
    """eX, fX over the box P of p"""
    P2 = mul(P, P); P3 = mul(P2, P); M = sub(ONE, P2); L = add(ONE, P2); sg = (lambda R: R) if t[-1] == '+' else neg
    if t == 'A1': return mul(P3, Z[3]), mul(M, Z[4])
    if t == 'B1': return Z[3], mul(mul(M, P3), Z[4])
    if t == 'T': return Z[3], sub(mul(P2, Z[4]), L)
    if t[0] == 'C': return add(sg(Z[0]), mul(P2, Z[3])), mul(M, Z[4])
    if t[:2] == 'D2': return Z[3], add(sg(mul(L, Z[0])), mul(P2, Z[4]))
    return Z[3], add(sg(mul(L, Z[3])), mul(P2, Z[4]))
dis = lambda R, S: R[1] < S[0] or S[1] < R[0] or R[3] < S[2] or S[3] < R[2]
def sepX(P, x, y):
    """x, y = (t, Z)"""
    (t, Zx), (t2, Zy) = x, y; e, f = dat(P, t, Zx); e2, f2 = dat(P, t2, Zy)
    if t == t2: return dis(e, e2) or dis(f, f2) or dis(Zx[3], Zy[3]) or dis(Zx[4], Zy[4]) or (any(dis(Zx[j], Zy[j]) for j in (5, 6, 7)) and any(dis(Zx[j], neg(Zy[j])) for j in (5, 6, 7)))
    if t == 'T': return no0(sub(mul(e2, e), ONE)) or no0(sub(mul(f2, e), f))
    if t2 == 'T': return no0(sub(mul(e, e2), ONE)) or no0(sub(mul(f, e2), f2))
    return dis(e, e2) or dis(f, f2)
