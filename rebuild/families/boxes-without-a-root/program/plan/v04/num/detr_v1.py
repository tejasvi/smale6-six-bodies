import cmath
from twin_v2 import *
from smallr_v1 import root
def sg8(T, u, v, w):
    nu_, nv, nw = neg(u), neg(v), neg(w)
    return T(u, v, w) and T(u, v, nw) and T(u, nv, w) and T(u, nv, nw) and T(nu_, v, w) and T(nu_, v, nw) and T(nu_, nv, w) and T(nu_, nv, nw)
def m5T(F3, t2, t3, tk): return nray(mul(sub(mul(F3, add(t3, tk)), t2), conj(sub(F3, ONE))))
def exok(B, r2):
    w = wenc(1 / cen(B.f1))
    if w is None: return None
    if nz(sub(r2, mul(B.f, B.f))): return w[0]
    if lo(B.f1) < 1: return None
    F = cube(B.f); A3 = cube(B.a); ja = sub(B.qa, ONE); jb = sub(B.qb, ONE); jf = quo(B.f1, ONE, w[1]); t2 = mul(ja, ja); t3 = mul(jb, jb); tk = mul(B.a, mul(jf, jf))
    for F3 in (F, neg(F)):
        nA = neg(A3)
        if nz(sub(mul(A3, sub(F3, ONE)), mul(B.nu, sub(A3, ONE)))) and nz(sub(mul(nA, sub(F3, ONE)), mul(B.nu, sub(nA, ONE)))): continue
        if not sg8(lambda p, q, s: m5T(F3, p, q, s), t2, t3, tk): return None
    return w[0]
def dtdata(B, cx, cy, h):
    r = (cx, cy, sqR(h)); r2 = mul(r, r); r3 = mul(r2, r); dp = sub(add(ONE, B.nu), cube(r)); dk = mul(B.f1, add(r2, B.f))
    if lo(dp) < 1 or lo(B.nu) < 1: return None
    s = wenc((cen(B.nu) / cen(dp)) ** (1 / 3)); kw = root(dk, B.f)
    if s is None or kw is None: return None
    ok, R = cbAll(dp, B.nu, s[1])
    if not ok: return None
    we = exok(B, r2)
    if we is None: return None
    K3 = cube(kw[1]); x0 = (s[1][0], s[1][1], R); c = s[0][0] | s[0][1] << 24 | kw[0][0] << 48 | kw[0][1] << 72 | we[0] << 96 | we[1] << 120; o1 = add(ONE, B.nu)
    for i, x in enumerate((x0, mul(OM1, x0), mul(OM2, x0))):
        x2 = mul(x, x); y2 = mul(r2, x2); g2 = root(sub(x2, B.a), B.qa); g3 = root(sub(y2, B.b), B.qb)
        if g2 is None or g3 is None: return None
        al = sub(B.a2, x2); be = sub(B.b2, y2)
        def T(H2, H3, k3):
            q = mul(r3, k3); p4 = sub(add(ONE, mul(B.kap, mul(B.nu, H3))), mul(B.kap, mul(o1, k3))); p1 = sub(H2, q); p3 = mul(o1, sub(mul(B.kap, q), ONE)); p2 = sub(k3, H3)
            if nz(sub(mul(p4, p1), mul(p3, p2))): return True
            if m5T(r3, mul(H2, B.am), mul(H3, B.bm), mul(k3, B.ab)): return True
            return nz(add(mul(p1, al), mul(mul(r, p2), be))) or nz(add(mul(p3, al), mul(mul(r, p4), be)))
        if not sg8(T, cube(g2[1]), cube(g3[1]), K3): return None
        c |= (g2[0][0] | g2[0][1] << 24 | g3[0][0] << 48 | g3[0][1] << 72) << (144 + 96 * i)
    return c
