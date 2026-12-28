"""squares5.py: test G with half the radius; squares on the real axis in which every solution is real (OpsV6)."""
from plain import root
import os
import squares2 as V
from squares2 import *
from squares4 import neg, cadd, sgn, gtm, tcb, killY, cz
NOR = os.environ.get("XYD_NOR", "0") == "1"
def eta2(m):
    """smallest e (multiple of 2^32) with e (2 t - e) (t - m) >= m t^2, e <= t; None if there is none"""
    t = T
    if m >= t: return None
    k = cdiv(m * t * t, t - m)                      # e (2 t - e) >= k
    if k > t * t: return None
    e = rP(t - isq(t * t - k))
    while e <= t and e * (2 * t - e) * (t - m) < m * t * t: e += UNIT
    return e if e <= t else None
def killG2(c, n, g):
    t = T; dn, up = rM, rP; N = type("N", (), n); mul, sq, cu = c.o.mul, c.o.sq, c.o.cu; ps = []
    for k in ("t12", "t13", "t23"):
        t0 = cv(TK.cen(g[k]))
        if abs(t0) < 1e-9: return None
        q = 1 / (t0 * root(t0))
        if abs(q) > 2 ** 28: return None
        p = rco((max(int(q.real * T), 0), max(-int(q.real * T), 0), max(int(q.imag * T), 0), max(-int(q.imag * T), 0))); et = eta2(C.cb_up(tcb(c, C.sub(mul(sq(TK.tk_ofPt(p)), cu(g[k])), C.cst(1)))))
        if et is None or 2 * et > t: return None
        ps.append((p, et))
    def tb(k, i):
        p, et = ps[i]; B = tcb(c, mul(g[k], TK.tk_ofPt(p))); return tuple(B[:4]) + (B[4] + C.cb_up(B) * et // t + 1,)
    G0 = tcb(c, g["G"]); lG = dn(isq(C.cb_lo2(G0))); sl = dn(N.LS)
    if min(lG, sl) <= 0: return None
    if not hasattr(c, "lw23"): c.lw23 = (c.lo(c.b["w2"]), c.lo(c.b["w3"]))
    w1l, w2l, w3l = dn(N.Lw1), dn(c.lw23[0]), dn(c.lw23[1]); W = dn((w1l * w2l + w1l * w3l + w2l * w3l) // t); Cb = up(cdiv(N.uC1 * t * t, sl * sl)); C3 = Cb ** 3
    E1, E2, E3 = tb("E1", 2), tb("E2", 0), tb("E3", 1); rest = None; gc = cz(G0); uG = C.cb_up(G0); out = []
    for b2 in (0, 1):
        for b3 in (0, 1):
            for b1 in (0, 1):
                E = cadd(cadd(sgn(b2, E2), sgn(b3, E3)), sgn(b1, E1))
                if E[4] ** 2 < (E[0] - E[1]) ** 2 + (E[2] - E[3]) ** 2: out.append(("e",)); continue
                if rest is None: rest = tb("N1", 2), tb("N2", 0), tb("N3", 1), tb("Z2", 0), tb("Z3", 1)
                N1, N2, N3, Z2, Z3 = rest
                Nn = cadd(cadd(sgn(b2, N2), sgn(b3, N3)), sgn(b1, N1)); a, b, a2, b2_ = Nn[0] - Nn[1], Nn[2] - Nn[3], G0[0] - G0[1], G0[2] - G0[3]; er = Nn[4] * uG + C.cb_up(Nn) * G0[4]
                if abs(b * a2 - a * b2_) > er or a * a2 + b * b2_ + er < 0: out.append(("d",)); continue
                q = cz(Nn) / gc; d0 = max(0, (int(q.real * T) + UNIT // 2) // UNIT * UNIT); lin = (Nn[0] * t + d0 * G0[1], Nn[1] * t + d0 * G0[0], Nn[2] * t + d0 * G0[3], Nn[3] * t + d0 * G0[2], Nn[4] * t + d0 * G0[4]); rho = up(cdiv(C.cb_up(lin), lG))
                a_ = up(C.cb_up(cadd(cadd(sgn(b2, Z2), sgn(b3, Z3)), (d0, 0, 0, 0, rho)))); dl = max(0, d0 - rho)
                if C3 * (t + 9 * (d0 + rho)) * a_ ** 2 < (W * t + 9 * dl * t + 24 * dl * dl) ** 3: out.append(("h", d0, rho, a_)); continue
                return None
    return ("s", "G", (ps, [lG, Cb, sl, w1l, w2l, w3l, W], out))
def rz2(c, x, y, h):
    """leaf R: (case, [U2, l12, U3, l13, cv, Vp, VV, P2, P3, Bu, Bp, ku, tu, Kp, lA2, lA3]) in units, or None"""
    t = T; b = c.b; be = tcb(c, c.e); up, dn = rP, rM
    if not be[0] + be[4] <= be[1]: return None
    N = type("N", (), dict(c.nums(0), uo2=c.up(c.o2), LA3=c.lo(b["A3"]))); vb = tcb(c, c.v0); rl = max(0, vb[0] - vb[1] - vb[4]); im = abs(vb[2] - vb[3]) + vb[4]; l12, l13 = dn(N.L12), dn(N.L13); R0 = N.uS
    if min(l12, l13, rl) <= 0: return None
    U2, U3 = up(cub(t, l12)), up(cub(t, l13)); cv_ = dn((3 * rl * rl - im * im) // t) if 3 * rl * rl > im * im else 0
    if cv_ <= 0 or N.uA2 * R0 ** 2 + im ** 2 * t > rl ** 2 * t: return None
    Vp = up(cdiv(3 * R0 ** 2, cv_)); VV = up(cdiv(N.uv * Vp, t)); P2 = up(cdiv(3 * U2 * N.uo2 * (N.uA2 * R0 + VV * t), l12 * t * t)); P3 = up(cdiv(3 * U3 * (t + N.uA3) * VV, l13 * t))
    Bu = up(cdiv(N.ua3 * R0 * U2 * N.uq1 + N.ua2 * U3 * N.uq2 * t, t ** 3)); Bp = up(cdiv(N.ua3 * (U2 * N.uq1 * t ** 2 + R0 * P2 * N.uq1 * t + R0 * U2 * 2 * (N.uA22 * R0 + VV * t)) + N.ua2 * (P3 * N.uq2 + 2 * U3 * VV) * t ** 2, t ** 4))
    ku = up(isq(cdiv(N.u23 ** 3, t)) + 1); tu = up(isq(N.u23 * t) + 1); Kp = up(cdiv(3 * tu * N.ue * N.uA2 * R0, t ** 3)); lA3, lA2 = dn(N.LA3), dn(N.LA2)
    if N.uA2 * R0 ** 2 > lA3 * t * t: return None
    L_ = Vp * Bu * ku + N.uv * Bp * ku + N.uv * Bu * Kp; X2u, X2l, Y2u = (abs(x) + h) ** 2, max(0, abs(x) - h) ** 2, (abs(y) + h) ** 2; q = [U2, l12, U3, l13, cv_, Vp, VV, P2, P3, Bu, Bp, ku, tu, Kp, lA2, lA3]
    if L_ + 3 * N.uA22 * X2u < lA3 ** 2 * t: return (False, q)
    if (L_ + N.uA32 * t * t) * t < lA2 ** 2 * max(0, 3 * X2l - Y2u): return (True, q)
    return None
def kill5(c, j):
    k = V_kill3(c, j)
    if k: return k
    n = c.nums(j); g = gtm(c, j); return killY(c, n, g) or killG2(c, n, g)
import importlib.util, sys
_s = importlib.util.spec_from_file_location("squares2_plain", V.__file__); V0 = importlib.util.module_from_spec(_s); _s.loader.exec_module(V0)      # v4 has replaced kill3 in V: the plain one from a fresh copy
def V_kill3(c, j):
    n = c.nums(j)
    for f in (lambda u: V0.killC(n, u), lambda u: V0.killH(c, n, u)):
        for u in (UNIT, 1):
            k = f(u)
            if k: return ("s" if u == UNIT else "r",) + k
    return V0.kill2(n) or c.phase2(j, n)
def leaves(t): return sum(leaves(x) for x in t[-1]) if t[0] in ("B", "S") else (1 if t[0] in ("br", "V", "leaf", "rz") else 0)
class Search(V.Search):
    def run(s, box, z, h, db=0, ds=0):
        x, y = z; ax, ay = max(abs(x) - h, 0), max(abs(y) - h, 0)
        if ax * ax + ay * ay >= (s.R1 + 1) ** 2: s.cnt("s:out"); return ("out",)
        if (abs(x) + h) ** 2 + (abs(y) + h) ** 2 <= s.R0 ** 2: s.cnt("s:skip"); return ("skip",)
        why = "size"; sp = "S"
        if h <= T // 8:
            q = s.bx.getD(box, s.sw); s.cnt("s:tried")
            if q is None: sp = "B"; why = "base"
            else:
                c = CellS(Kd, q[0], (max(x, 0), max(-x, 0), max(y, 0), max(-y, 0)), h); v = c.vtype()
                if v: s.cnt("s:V" + v[2][1]); s.cnt("s:leaf"); return v
                r = None
                if c.root():
                    r = [kill5(c, j) for j in range(3)]
                    if all(r): s.cnt("s:" + "".join(k[1][0] for k in r)); s.cnt("s:leaf"); return ("br", c.vC, r)
                    if r[1] and r[2] and not NOR:
                        z_ = rz2(c, x, y, h)
                        if z_: s.cnt("s:R" + "".join(k[1][0] for k in r[1:])); s.cnt("s:leaf"); return ("rz", c.vC, z_, r[1:])
                sp, why = s.pick(c, c.v0 if r else c.rho, r)
                if c.n0["LS"] == 0: sp = "S"
        return s.split(s.run, box, z, h, db, ds, sp, why, "s:", s.maxs)
    def runw(s, box, z, h, db=0, ds=0):
        x, y = z; m = max(abs(x) - h, abs(y) - h, 0); why = "size"; sp = "S"
        if h <= T // 4 or h * 4 <= m:
            q = s.bx.getW(box, s.sw); s.cnt("w:tried")
            if q is None: sp = "B"; why = "base"
            else:
                c = CellW(Kd, q[0], (max(x, 0), max(-x, 0), max(y, 0), max(-y, 0)), h)
                if c.lo2(c.k3R) > T * T: s.cnt("w:out"); return ("out",)
                if c.up(c.k3R) * T * T <= s.R1 ** 3: s.cnt("w:inn"); return ("inn",)
                r = None
                if c.root():
                    c.common(); r = [kill5(c, j) for j in range(3)]
                    if all(r): s.cnt("w:" + "".join(k[1][0] for k in r)); s.cnt("w:leaf"); return ("br", c.vC, r)
                sp, why = s.pick(c, c.r0 if r else c.R, r)
        return s.split(s.runw, box, z, h, db, ds, sp, why, "w:", s.maxs + 4)
