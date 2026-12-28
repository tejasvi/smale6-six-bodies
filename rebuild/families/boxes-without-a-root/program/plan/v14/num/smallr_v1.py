import cmath
from twin_v2 import *
def sr2(B, r, r3, x2, y2, H2, R, Q):
    T = add(B.b2, mul(B.kap, add(mul(B.nu, R), Q)))
    if nz(sub(mul(H2, sub(T, y2)), mul(add(ONE, B.nu), R))): return True
    return nz(sub(mul(H2, sub(B.a2, x2)), mul(r, R))) or nz(add(sub(mul(add(ONE, B.nu), sub(x2, B.a2)), mul(x2, r3)), mul(r, T)))
def sr4(B, r, r3, x2, y2, H2, S, Q):
    nS, nQ = neg(S), neg(Q)
    return sr2(B, r, r3, x2, y2, H2, add(S, Q), Q) and sr2(B, r, r3, x2, y2, H2, add(nS, Q), Q) and sr2(B, r, r3, x2, y2, H2, add(S, nQ), nQ) and sr2(B, r, r3, x2, y2, H2, add(nS, nQ), nQ)
def root(dp, dq):
    if lo(dp) < 1: return None
    s = wenc(cmath.sqrt(cen(dq) / cen(dp)))
    if s is None: return None
    R = rootR(dp, dq, s[1]); return (s[0], (s[1][0], s[1][1], R)) if rootOK(dp, dq, s[1], R) else None
def srdata(B, cx, cy, h):
    r = (cx, cy, sqR(h)); r2 = mul(r, r); r3 = mul(r2, r); dp = sub(add(ONE, B.nu), cube(r)); dk = mul(B.f1, add(r2, B.f))
    if lo(dp) < 1 or lo(B.nu) < 1: return None
    s = wenc((cen(B.nu) / cen(dp)) ** (1 / 3)); kw = root(dk, B.f)
    if s is None or kw is None: return None
    ok, R = cbAll(dp, B.nu, s[1])
    if not ok: return None
    Q = mul(cube(kw[1]), sub(mul(B.a2, r2), B.b2)); x0 = (s[1][0], s[1][1], R); c = s[0][0] | s[0][1] << 24 | kw[0][0] << 48 | kw[0][1] << 72
    for i, x in enumerate((x0, mul(OM1, x0), mul(OM2, x0))):
        x2 = mul(x, x); y2 = mul(r2, x2); g2 = root(sub(x2, B.a), B.qa); g3 = root(sub(y2, B.b), B.qb)
        if g2 is None or g3 is None: return None
        H2 = cube(g2[1]); S = mul(cube(g3[1]), sub(B.b2, y2))
        if not (sr4(B, r, r3, x2, y2, H2, S, Q) and sr4(B, r, r3, x2, y2, neg(H2), S, Q)): return None
        c |= (g2[0][0] | g2[0][1] << 24 | g3[0][0] << 48 | g3[0][1] << 72) << (96 + 96 * i)
    return c
