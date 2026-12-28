"""squares7.py: one more test of a sign pattern: K = c1^3 z1^2 is real and not negative (OpsV8)."""
import os
import squares5 as V5, squares6 as V6
from squares6 import *
NOK = os.environ.get("XYD_NOK", "0") == "1"
def c1tm(c, j):
    """c1F s^2 = w1 s^2 + w2 v^2 + w3 s^2 v^2 and s, as Taylor models (same order of operations as brNum / brNumW)"""
    b = c.b; mul, sq = c.o.mul, c.o.sq
    if isinstance(c, CellS):
        v = c.v0 if j == 0 else mul(G.tk_omg() if j == 1 else G.tk_omg2(), c.v0); v2 = sq(v); return C.add(C.add(mul(b["w1"], c.s2), mul(b["w2"], v2)), mul(b["w3"], mul(c.s2, v2))), c.s
    r = c.r0 if j == 0 else mul(G.tk_omg() if j == 1 else G.tk_omg2(), c.r0); r2 = sq(r); s2 = mul(c.k2, r2); return C.add(C.add(mul(b["w1"], s2), mul(b["w2"], c.v2)), mul(b["w3"], mul(s2, c.v2))), mul(b["kap"], r)
def offpos0(N, M):
    a, b, a2, b2 = N[0] - N[1], N[2] - N[3], M[0] - M[1], M[2] - M[3]; er = N[4] * C.cb_up(M) + C.cb_up(N) * M[4]; return abs(b * a2 - a * b2) > er or a * a2 + b * b2 + er < 0
def killJ(c, n, g, j):
    t = T; dn, up = rM, rP; N = type("N", (), n); mul, sq, cu = c.o.mul, c.o.sq, c.o.cu; one = C.cst(1); ps = []
    for k in ("t12", "t13", "t23"):
        p = pcand(g[k])
        if p is None: return None
        et = eta2(C.cb_up(tcb(c, C.sub(mul(sq(p), cu(g[k])), one))))
        if et is None or 2 * et > t: return None
        ps.append((p, et))
    tm = lambda k, i: mul(g[k], ps[i][0]); er = lambda f, i: C.cb_up(tcb(c, f)) * ps[i][1] // t + 1
    G0 = tcb(c, g["G"]); lG = dn(isq(C.cb_lo2(G0))); sl = dn(N.LS)
    if min(lG, sl) <= 0: return None
    if not hasattr(c, "lw23"): c.lw23 = (c.lo(c.b["w2"]), c.lo(c.b["w3"]))
    w1l, w2l, w3l = dn(N.Lw1), dn(c.lw23[0]), dn(c.lw23[1]); W = dn((w1l * w2l + w1l * w3l + w2l * w3l) // t); Cb = up(cdiv(N.uC1 * t * t, sl * sl)); C3 = Cb ** 3
    X1, X2, X3 = tm("E1", 2), tm("E2", 0), tm("E3", 1); rE = er(X1, 2) + er(X2, 0) + er(X3, 1); rest = None; kk = None; gc = cz(G0); uG = C.cb_up(G0); out = []; sg = lambda b, f: C.neg(f) if b else f
    for b2 in (0, 1):
        for b3 in (0, 1):
            for b1 in (0, 1):
                E = tcb(c, C.add(C.add(sg(b2, X2), sg(b3, X3)), sg(b1, X1)))
                if (E[4] + rE) ** 2 < (E[0] - E[1]) ** 2 + (E[2] - E[3]) ** 2: out.append(("e",)); continue
                if rest is None: Y1, Y2, Y3, Z2, Z3 = tm("N1", 2), tm("N2", 0), tm("N3", 1), tm("Z2", 0), tm("Z3", 1); rest = Y1, Y2, Y3, Z2, Z3, er(Y1, 2) + er(Y2, 0) + er(Y3, 1), er(Z2, 0) + er(Z3, 1)
                Y1, Y2, Y3, Z2, Z3, rN, rZ = rest; NT = C.add(C.add(sg(b2, Y2), sg(b3, Y3)), sg(b1, Y1)); Nn = tcb(c, NT); Nn = tuple(Nn[:4]) + (Nn[4] + rN,)
                if offpos0(Nn, G0): out.append(("d",)); continue
                q = cz(Nn) / gc; rd = lambda v: (int(v * T) + UNIT // 2) // UNIT * UNIT; dr, di = max(0, rd(q.real)), rd(q.imag); dc = (dr, 0, max(di, 0), max(-di, 0)); lin = C.cb_up(tcb(c, C.sub(NT, mul(TK.tk_ofPt(dc), g["G"])))) + rN; rho = up(cdiv(lin * t, lG)); zt = C.add(C.add(sg(b2, Z2), sg(b3, Z3)), TK.tk_ofPt((dr, 0, 0, 0))); uz = C.cb_up(tcb(c, zt))
                a_ = up(uz + rZ + rho); dl = max(0, dr - rho)
                if C3 * (t + 9 * (dr + rho)) * a_ ** 2 < (W * t + 9 * dl * t + 24 * dl * dl) ** 3: out.append(("h", dc, rho, a_)); continue
                if NOK: return None
                if kk is None: C1, sT = c1tm(c, j); c3 = cu(C1); kk = c3, C.cb_up(tcb(c, c3)), tcb(c, cu(sq(sT)))
                c3, uc, M6 = kk; rz = rZ + rho; NK = tcb(c, mul(c3, sq(zt))); NK = tuple(NK[:4]) + (NK[4] + uc * (rz * (2 * uz + rz) // t + 1) // t + 1,)
                if offpos0(NK, M6): out.append(("k", dc, rho)); continue
                return None
    return ("s", "J", (ps, [lG, Cb, sl, w1l, w2l, w3l, W], out))
def kill7(c, j):
    k = V5.V_kill3(c, j)
    if k: return k
    n = c.nums(j); g = gtm(c, j); return killY(c, n, g) or killJ(c, n, g, j)
V5.kill5 = kill7
