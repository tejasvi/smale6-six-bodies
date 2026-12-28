"""The record C2J.C1.YRec of one certificate: XRec and the data of the test between two charts."""
from math import isqrt
from rr_twin_v1 import *
import xrec_v1 as X
z = X.z; sT = X.sT; sq2 = lambda r: r * r // U + 1
def upN(R):
    n = nI(R)[1] * U; m = max(n, 0); x = 1 << ((m.bit_length() - 1 if m else 0) // 2 + 1)
    for _ in range(9): x = (x + m // x) // 2 if x else 0
    x += 1; return x if n <= x * x else 0 if n <= 0 else n
kQ = lambda B, i, r: add(add(z(B, i), mul(z(B, i + 1), sT(r))), mul(z(B, i + 2), sT(sq2(r))))
def hQ(pc, h, B, r): P2 = mul(aR(pc, h), aR(pc, h)); return add(neg(add(ONE, P2)), mul(P2, kQ(B, 6, r)))
def den5(B, r): A = mul(z(B, 0), z(B, 0)); return A, upN(sub(A, ONE)) * (U * U + upN(A) * sq2(r))
def den6(pc, h, B, r):
    P2 = mul(aR(pc, h), aR(pc, h)); L = mul(add(ONE, P2), z(B, 0)); A = mul(L, L); M = sub(ONE, P2); q = hQ(pc, h, B, r); H = mul(q, q); return mul(A, H), upN(sub(A, mul(M, M))) * (upN(H) * U + upN(A) * sq2(r))
def loOK(S, D, m): return 0 <= m and (m * m * D) ** 2 <= nI(S)[0] * U ** 9
def best(S, D):
    m = isqrt(isqrt(max(0, nI(S)[0]) * U ** 9) // max(1, D))
    while m > 0 and not loOK(S, D, m): m -= 1
    return m if loOK(S, D, m) else None
def yrecords(typ, kd, tau, vi, pc, h, B):
    R, bad = X.xrecords(typ, kd, tau, vi, pc, h, B)
    if typ != 'triple' and typ != 'tri' or not R: return R, bad
    out = []
    for d in R:
        r = d['num'][4]
        if not no0(hQ(pc, h, B, r)): return [], ['d25 (V2)']
        m5, m6 = best(*den5(B, r)), best(*den6(pc, h, B, r))
        if m5 is None or m6 is None: return [], ['lower bound']
        out.append(dict(d, Z=[z(B, 0), z(B, 1), z(B, 2), sT(r)] + [kQ(B, i, r) for i in (6, 9, 12, 15)], C=[z(B, i) for i in range(9, 15)], m5=m5, m6=m6, rg=r))
    return out, bad
def smB(f, C, D, j, rg, m): return upN(f(C[j], D[j])) * (U * U) + upN(f(C[j + 1], D[j + 1])) * (rg * U) + upN(f(C[j + 2], D[j + 2])) * (rg * rg) < 2 * m * (U * U)
def crossT(x, y):
    rg = min(x['rg'], y['rg']); m5 = max(x['m5'], y['m5']); m6 = max(x['m6'], y['m6']); zx, zy = x['Z'][7], y['Z'][7]; C, D = x['C'], y['C']
    return (X.dis(zx, zy) or smB(add, C, D, 0, rg, m5) or smB(add, C, D, 3, rg, m6)) and (X.dis(zx, neg(zy)) or smB(sub, C, D, 0, rg, m5) or smB(sub, C, D, 3, rg, m6))
def sepY(P, x, y): return X.sepX(P, (x['t'], x['Z']), (y['t'], y['Z'])) or (x['t'] == 'T' and y['t'] == 'T' and crossT(x, y))
