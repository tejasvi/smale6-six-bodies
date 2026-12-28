"""squares4.py: squares2 with the tests G, Y2, Y3 (OpsV5)."""
from plain import root
import os
import squares2 as V
from squares2 import *
def neg(B): return (B[1], B[0], B[3], B[2], B[4])
def cadd(A, B): a, b, c, d = A[0] + B[0], A[1] + B[1], A[2] + B[2], A[3] + B[3]; return (max(a - b, 0), max(b - a, 0), max(c - d, 0), max(d - c, 0), A[4] + B[4])
def sgn(b, B): return neg(B) if b else B
def gtm(c, j):
    """Taylor models of GT, same order of operations as gtS / gtW"""
    b = c.b; mul, sq, cu, sub, add, ng = c.o.mul, c.o.sq, c.o.cu, C.sub, C.add, C.neg; one = C.cst(1)
    if isinstance(c, CellS):
        v = c.v0 if j == 0 else mul(G.tk_omg() if j == 1 else G.tk_omg2(), c.v0); v2 = sq(v); s, m, as3, a33, c3 = c.s, c.m, mul(cu(b["a2"]), c.s3), cu(b["a3"]), C.sub(c.s3, one); q1, q2 = sub(mul(c.A22, c.s2), v2), sub(c.A32, v2)
        t12, t13, t23 = ng(mul(c.o2, sub(mul(b["A2"], c.s2), v2))), ng(mul(c.o3, sub(b["A3"], v2))), mul(c.e, c.n)
    else:
        r = c.r0 if j == 0 else mul(G.tk_omg() if j == 1 else G.tk_omg2(), c.r0); r2 = sq(r); s = mul(b["kap"], r); v, v2 = mul(b["a3"], c.w), c.v2; a33 = cu(b["a3"]); as3 = mul(a33, c.R); A3 = b["A3"]
        q1, q2, m = mul(A3, add(mul(b["A2"], r2), c.w2)), mul(A3, add(A3, c.w2)), mul(A3, sub(A3, mul(b["A2"], r2))); c3 = sub(c.k3R, one)
        t12, t13, t23 = ng(mul(mul(c.o2, A3), add(r2, c.w2))), ng(mul(mul(c.o3, A3), add(one, c.w2))), mul(c.e, mul(A3, sub(one, r2)))
    v3 = mul(v, v2); w1, w2, w3 = b["w1"], b["w2"], b["w3"]
    return dict(E1=mul(s, m), E2=mul(mul(mul(v, b["a3"]), s), q1), E3=ng(mul(mul(v, b["a2"]), q2)), N1=ng(mul(mul(w1, c.e), mul(as3, a33))), N2=ng(mul(mul(mul(w1, b["A3"]), c.o2), mul(v3, as3))), N3=mul(mul(mul(w1, b["A2"]), c.o3), mul(v3, a33)),
        Z2=mul(mul(w2, c.o2), as3), Z3=mul(mul(w3, c.o3), a33), G=ng(mul(mul(b["A2"], b["A3"]), c3)), t12=t12, t13=t13, t23=t23)
def tcb(c, f): return TK.tk_toCB(P, c.D, f)
def killY(c, n, g):
    t = T; dn, up = rM, rP; N = type("N", (), n); u12, u13 = C.cb_up(tcb(c, g["t12"])), C.cb_up(tcb(c, g["t13"])); l12, l13, l23 = dn(N.L12), dn(N.L13), dn(isq(C.cb_lo2(tcb(c, g["t23"]))))
    if l23 <= 0: return None
    UR = up(cub(t, l23)); k1 = C.cb_up(tcb(c, g["E1"])) * UR
    for ty, ut, lo_, a, b in (("Y2", u12, l13, "E2", "E3"), ("Y3", u13, l12, "E3", "E2")):
        if ut <= 0 or lo_ <= 0: continue
        z = dn(isq(t ** 5 // ut ** 3)); lk = dn(isq(C.cb_lo2(tcb(c, g[a])))); UX = up(cub(t, lo_))
        if k1 + C.cb_up(tcb(c, g[b])) * UX < lk * z: return ("s", ty, [z, lk, l23, UR, lo_, UX])
    return None
def cz(B): return complex(B[0] - B[1], B[2] - B[3]) / T
def killG(c, n, g):
    t = T; dn, up = rM, rP; N = type("N", (), n); mul, sq, cu = c.o.mul, c.o.sq, c.o.cu; ps = []
    for k in ("t12", "t13", "t23"):
        t0 = cv(TK.cen(g[k]))
        if abs(t0) < 1e-9: return None
        q = 1 / (t0 * root(t0))
        if abs(q) > 2 ** 28: return None
        p = rco((max(int(q.real * T), 0), max(-int(q.real * T), 0), max(int(q.imag * T), 0), max(-int(q.imag * T), 0))); et = up(C.cb_up(tcb(c, C.sub(mul(sq(TK.tk_ofPt(p)), cu(g[k])), C.cst(1)))))
        if 4 * et > t: return None
        ps.append((p, et))
    def tb(k, i):
        p, et = ps[i]; B = tcb(c, mul(g[k], TK.tk_ofPt(p))); return tuple(B[:4]) + (B[4] + C.cb_up(B) * et // t + 1,)
    G0 = tcb(c, g["G"]); lG = dn(isq(C.cb_lo2(G0))); sl = dn(N.LS)
    if min(lG, sl) <= 0: return None
    if not hasattr(c, "lw23"): c.lw23 = (c.lo(c.b["w2"]), c.lo(c.b["w3"]))
    w1l, w2l, w3l = dn(N.Lw1), dn(c.lw23[0]), dn(c.lw23[1]); W = dn((w1l * w2l + w1l * w3l + w2l * w3l) // t); Cb = up(cdiv(N.uC1 * t * t, sl * sl)); C3 = Cb ** 3
    E1, E2, E3, N1, N2, N3, Z2, Z3 = tb("E1", 2), tb("E2", 0), tb("E3", 1), tb("N1", 2), tb("N2", 0), tb("N3", 1), tb("Z2", 0), tb("Z3", 1); gc = cz(G0); uG = C.cb_up(G0); out = []
    for b2 in (0, 1):
        for b3 in (0, 1):
            for b1 in (0, 1):
                E = cadd(cadd(sgn(b2, E2), sgn(b3, E3)), sgn(b1, E1))
                if E[4] ** 2 < (E[0] - E[1]) ** 2 + (E[2] - E[3]) ** 2: out.append(("e",)); continue
                Nn = cadd(cadd(sgn(b2, N2), sgn(b3, N3)), sgn(b1, N1)); a, b, a2, b2_ = Nn[0] - Nn[1], Nn[2] - Nn[3], G0[0] - G0[1], G0[2] - G0[3]; er = Nn[4] * uG + C.cb_up(Nn) * G0[4]
                if abs(b * a2 - a * b2_) > er or a * a2 + b * b2_ + er < 0: out.append(("d",)); continue
                q = cz(Nn) / gc; d0 = max(0, (int(q.real * T) + UNIT // 2) // UNIT * UNIT); lin = (Nn[0] * t + d0 * G0[1], Nn[1] * t + d0 * G0[0], Nn[2] * t + d0 * G0[3], Nn[3] * t + d0 * G0[2], Nn[4] * t + d0 * G0[4]); rho = up(cdiv(C.cb_up(lin), lG))
                a_ = up(C.cb_up(cadd(cadd(sgn(b2, Z2), sgn(b3, Z3)), (d0, 0, 0, 0, rho)))); dl = max(0, d0 - rho)
                if C3 * (t + 9 * (d0 + rho)) * a_ ** 2 < (W * t + 9 * dl * t + 24 * dl * dl) ** 3: out.append(("h", d0, rho, a_)); continue
                return None
    return ("s", "G", (ps, [lG, Cb, sl, w1l, w2l, w3l, W], out))
old3 = V.kill3
def kill3(c, j):
    k = old3(c, j)
    if k: return k
    n = c.nums(j); g = gtm(c, j); return killY(c, n, g) or killG(c, n, g)
V.kill3 = kill3
