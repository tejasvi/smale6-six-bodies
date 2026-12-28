import cmath
from twin_v2 import *
from smallr_v1 import root
from detr_v1 import sg8, m5T, exok
from hoel_v1 import hs, MH
def swapW(W):
    if not hasattr(W, 'swapped'):
        V = MH(); V.m1, V.m2, V.m3, V.m12, V.m13, V.m23, V.iqa, V.iqb, V.kh, V.ok = W.m1, W.m3, W.m2, W.m13, W.m12, W.m23, W.iqb, W.iqa, W.kh, W.ok; W.swapped = V
    return W.swapped
def dhdata(B, W, cx, cy, h):
    r = (cx, cy, sqR(h)); r2 = mul(r, r); r3 = mul(r2, r); dp = sub(add(ONE, B.nu), cube(r)); dk = mul(B.f1, add(r2, B.f))
    if lo(dp) < 1 or lo(B.nu) < 1: return None
    s = wenc((cen(B.nu) / cen(dp)) ** (1 / 3)); kw = root(dk, B.f)
    if s is None or kw is None: return None
    ok, R = cbAll(dp, B.nu, s[1])
    if not ok: return None
    we = exok(B, r2)
    ex = we is not None
    if not ex: we = (0, 0)
    gk = kw[1]; x0 = (s[1][0], s[1][1], R); c = s[0][0] | s[0][1] << 24 | kw[0][0] << 48 | kw[0][1] << 72 | we[0] << 96 | we[1] << 120; o1 = add(ONE, B.nu); used = [0]
    for i, x in enumerate((x0, mul(OM1, x0), mul(OM2, x0))):
        x2 = mul(x, x); y2 = mul(r2, x2); g2 = root(sub(x2, B.a), B.qa); g3 = root(sub(y2, B.b), B.qb)
        if g2 is None or g3 is None: return None
        al = sub(B.a2, x2); be = sub(B.b2, y2); x3 = cube(x); nb = mul(B.b, sub(x3, ONE)); xw = mul(x3, conj(nb))
        def T(u, v, w):
            H2 = cube(u); H3 = cube(v); k3 = cube(w); q = mul(r3, k3); p4 = sub(add(ONE, mul(B.kap, mul(B.nu, H3))), mul(B.kap, mul(o1, k3))); p1 = sub(H2, q); p3 = mul(o1, sub(mul(B.kap, q), ONE)); p2 = sub(k3, H3)
            if ex and nz(sub(mul(p4, p1), mul(p3, p2))): return True
            if m5T(r3, mul(H2, B.am), mul(H3, B.bm), mul(k3, B.ab)): return True
            if nz(add(mul(p1, al), mul(mul(r, p2), be))) or nz(add(mul(p3, al), mul(mul(r, p4), be))): return True
            if not hs(W, x, x3, r, r2, mul(w, r), H2, mul(r, H3), u, v, nb, mul(sub(mul(r3, add(mul(H3, B.bm), mul(k3, B.ab))), mul(H2, B.am)), xw)): return False
            used[0] += 1; return True
        if not sg8(T, g2[1], g3[1], gk): return None
        c |= (g2[0][0] | g2[0][1] << 24 | g3[0][0] << 48 | g3[0][1] << 72) << (144 + 96 * i)
    return c, used[0] + (0 if ex else 100)
