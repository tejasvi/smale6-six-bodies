"""squares6.py: the cubes of the reciprocal square roots as Taylor models (OpsV7)."""
from plain import root
import os
import squares5 as V5
from squares5 import *
def pcand(f):
    """candidate Taylor model (order 1) of f^(-3/2), coefficients multiples of 2^32"""
    c0 = cv(TK.cen(f)); co = f[0]; lin = [cv(p) for p in co[1]] if len(co) > 1 else []; ls = [cv(p) for p in f[1]]
    if abs(c0) < 1e-9: return None
    p0 = 1 / (c0 * root(c0))
    if abs(p0) > 2 ** 26: return None
    def q(z): return rco((max(int(z.real * T), 0), max(-int(z.real * T), 0), max(int(z.imag * T), 0), max(-int(z.imag * T), 0)))
    lin += [0j] * (2 - len(lin)); k = -1.5 * p0 / c0; m = [k * z for z in lin[:2]]; s = [k * z for z in ls[:1]] or [0j]
    if max(abs(z) for z in m + s) > 2 ** 28: return None
    return ([[q(p0)], [q(z) for z in m]], [q(s[0])], 0)
def killG3(c, n, g):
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
    X1, X2, X3 = tm("E1", 2), tm("E2", 0), tm("E3", 1); rE = er(X1, 2) + er(X2, 0) + er(X3, 1); rest = None; gc = cz(G0); uG = C.cb_up(G0); out = []; sg = lambda b, f: C.neg(f) if b else f
    for b2 in (0, 1):
        for b3 in (0, 1):
            for b1 in (0, 1):
                E = tcb(c, C.add(C.add(sg(b2, X2), sg(b3, X3)), sg(b1, X1)))
                if (E[4] + rE) ** 2 < (E[0] - E[1]) ** 2 + (E[2] - E[3]) ** 2: out.append(("e",)); continue
                if rest is None: Y1, Y2, Y3, Z2, Z3 = tm("N1", 2), tm("N2", 0), tm("N3", 1), tm("Z2", 0), tm("Z3", 1); rest = Y1, Y2, Y3, Z2, Z3, er(Y1, 2) + er(Y2, 0) + er(Y3, 1), er(Z2, 0) + er(Z3, 1)
                Y1, Y2, Y3, Z2, Z3, rN, rZ = rest; NT = C.add(C.add(sg(b2, Y2), sg(b3, Y3)), sg(b1, Y1)); Nn = tcb(c, NT); Nn = tuple(Nn[:4]) + (Nn[4] + rN,)
                a, b, a2, b2_ = Nn[0] - Nn[1], Nn[2] - Nn[3], G0[0] - G0[1], G0[2] - G0[3]; e_ = Nn[4] * uG + C.cb_up(Nn) * G0[4]
                if abs(b * a2 - a * b2_) > e_ or a * a2 + b * b2_ + e_ < 0: out.append(("d",)); continue
                q = cz(Nn) / gc; rd = lambda v: (int(v * T) + UNIT // 2) // UNIT * UNIT; dr, di = max(0, rd(q.real)), rd(q.imag); dc = (dr, 0, max(di, 0), max(-di, 0)); lin = C.cb_up(tcb(c, C.sub(NT, mul(TK.tk_ofPt(dc), g["G"])))) + rN; rho = up(cdiv(lin * t, lG))
                a_ = up(C.cb_up(tcb(c, C.add(C.add(sg(b2, Z2), sg(b3, Z3)), TK.tk_ofPt((dr, 0, 0, 0))))) + rZ + rho); dl = max(0, dr - rho)
                if C3 * (t + 9 * (dr + rho)) * a_ ** 2 < (W * t + 9 * dl * t + 24 * dl * dl) ** 3: out.append(("h", dc, rho, a_)); continue
                return None
    return ("s", "J", (ps, [lG, Cb, sl, w1l, w2l, w3l, W], out))
def kill6(c, j):
    k = V5.V_kill3(c, j)
    if k: return k
    n = c.nums(j); g = gtm(c, j); return killY(c, n, g) or killG3(c, n, g)
V5.kill5 = kill6
