"""squares13.py: squares12 with candidates to second order in x and y and larger limits."""
from plain import root, size
import os
import squares5 as V5, squares6 as V6
from squares6 import *
from squares7 import c1tm, offpos0
def imlow(c, f):
    """lower bound (units 1/t, floor) of |Im| of a value of f for real X, Y; shapes [[c],[a,b]] or [[c],[a,b],[p,q,r]], one slot; 0 for any other shape"""
    t = T; co = f[0]; sh = tuple(len(r) for r in co)
    if sh not in ((1, 2), (1, 2, 3)) or len(f[1]) != 1: return 0
    a = lambda p: abs(p[2] - p[3]); m = lambda p: abs(p[0] - p[1]) + abs(p[2] - p[3]); dx, dy = c.D[0], c.D[1]
    r = f[2] + a(co[1][0]) * dx // t + 1 + a(co[1][1]) * dy // t + 1 + m(f[1][0]) * c.D[2][0] // t + 1
    if len(co) == 3: r += a(co[2][0]) * dx * dx // (t * t) + 1 + a(co[2][1]) * dx * dy // (t * t) + 1 + a(co[2][2]) * dy * dy // (t * t) + 1
    return max(0, a(co[0][0]) - r)
def pcand(f):
    """candidate Taylor model of f^(-3/2) (order Kd in x, y; first order in the slot), coefficients multiples of 2^32"""
    c0 = cv(TK.cen(f)); co = f[0]; g1 = ([cv(p) for p in co[1]] if len(co) > 1 else []); g1 += [0j] * (2 - len(g1)); g2 = ([cv(p) for p in co[2]] if len(co) > 2 else []); g2 += [0j] * (3 - len(g2)); ls = [cv(p) for p in f[1]]
    if abs(c0) < 1e-12: return None
    p0 = 1 / (c0 * root(c0))
    if abs(p0) > 2 ** 40: return None
    def q(z): return rco((max(int(z.real * T), 0), max(-int(z.real * T), 0), max(int(z.imag * T), 0), max(-int(z.imag * T), 0)))
    k = -1.5 * p0 / c0; m = [k * z for z in g1]; s = [k * z for z in ls[:1]] or [0j]; k2 = 1.875 * p0 / (c0 * c0)
    if max(abs(z) for z in m + s) > 2 ** 56: return None
    rows = [[q(p0)], [q(z) for z in m]]
    if Kd >= 2: rows.append([q(k * g2[0] + k2 * g1[0] ** 2), q(k * g2[1] + 2 * k2 * g1[0] * g1[1]), q(k * g2[2] + k2 * g1[1] ** 2)])
    return (rows, [q(s[0])], 0)
NOF = os.environ.get("XYD_NOF", "0") == "1"
def phw(f):
    """constant w (multiple of 2^32, |w| about 1) that makes the larger box coefficient of f real"""
    if len(f[0]) < 2 or len(f[0][1]) < 2: return None
    a, b = cv(f[0][1][0]), cv(f[0][1][1]); z = a if size(a) >= size(b) else b
    if size(z) < 1e-12: return None
    w = z.conjugate() / size(z); return rco((max(int(w.real * T), 0), max(-int(w.real * T), 0), max(int(w.imag * T), 0), max(-int(w.imag * T), 0)))
def inv(c, f):
    cand = rtk(G.make_inv_cand(c.K, c.D, f)); r = G.cert_inv(c.K, c.D, f, cand); return (cand, r) if r is not None else None
def slot(c, f): return (abs(f[1][0][0] - f[1][0][1]) + abs(f[1][0][2] - f[1][0][3])) * c.D[2][0] // T if f[1] else 0
def boxl(c, f): return sum(size(cv(a)) for a in f[0][1]) * c.D[0] if len(f[0]) > 1 else 0
def hint(c, B): c.hint = "B" if B else "S"
def killL(c, n, g, j):
    t = T; dn, up = rM, rP; N = type("N", (), n); mul, sq, cu = c.o.mul, c.o.sq, c.o.cu; one = C.cst(1); ps = []
    for k in ("t12", "t13", "t23"):
        p = pcand(g[k])
        if p is None: return None
        et = eta2(C.cb_up(tcb(c, C.sub(mul(sq(p), cu(g[k])), one))))
        if et is None or 2 * et > t: hint(c, boxl(c, g[k]) > slot(c, g[k])); return None
        ps.append((p, et))
    tm = lambda k, i: mul(g[k], ps[i][0]); er = lambda f, i: C.cb_up(tcb(c, f)) * ps[i][1] // t + 1
    G0 = tcb(c, g["G"]); lG = dn(isq(C.cb_lo2(G0))); sl = dn(N.LS)
    if min(lG, sl) <= 0: return None
    if not hasattr(c, "lw23"): c.lw23 = (c.lo(c.b["w2"]), c.lo(c.b["w3"]))
    w1l, w2l, w3l = dn(N.Lw1), dn(c.lw23[0]), dn(c.lw23[1]); W = dn((w1l * w2l + w1l * w3l + w2l * w3l) // t); Cb = up(cdiv(N.uC1 * t * t, sl * sl)); C3 = Cb ** 3
    X1, X2, X3 = tm("E1", 2), tm("E2", 0), tm("E3", 1); rE = er(X1, 2) + er(X2, 0) + er(X3, 1); rest = None; ex = None; gc = cz(G0); out = []; sg = lambda b, f: C.neg(f) if b else f
    for b2 in (0, 1):
        for b3 in (0, 1):
            for b1 in (0, 1):
                ET = C.add(C.add(sg(b2, X2), sg(b3, X3)), sg(b1, X1)); E = tcb(c, ET)
                if (E[4] + rE) ** 2 < (E[0] - E[1]) ** 2 + (E[2] - E[3]) ** 2: out.append(("e",)); continue
                if not NOF:
                    w = phw(ET)
                    if w is not None and imlow(c, mul(TK.tk_ofPt(w), ET)) > (abs(w[0] - w[1]) + abs(w[2] - w[3])) * rE // t + 1: out.append(("f", w)); continue
                if rest is None: Y1, Y2, Y3, Z2, Z3 = tm("N1", 2), tm("N2", 0), tm("N3", 1), tm("Z2", 0), tm("Z3", 1); rest = Y1, Y2, Y3, Z2, Z3, er(Y1, 2) + er(Y2, 0) + er(Y3, 1), er(Z2, 0) + er(Z3, 1)
                Y1, Y2, Y3, Z2, Z3, rN, rZ = rest; NT = C.add(C.add(sg(b2, Y2), sg(b3, Y3)), sg(b1, Y1)); Nn = tcb(c, NT); Nn = tuple(Nn[:4]) + (Nn[4] + rN,)
                if offpos0(Nn, G0): out.append(("d",)); continue
                q = cz(Nn) / gc; rd = lambda v: (int(v * T) + UNIT // 2) // UNIT * UNIT; dr, di = max(0, rd(q.real)), rd(q.imag); dc = (dr, 0, max(di, 0), max(-di, 0)); lin = C.cb_up(tcb(c, C.sub(NT, mul(TK.tk_ofPt(dc), g["G"])))) + rN; rho = up(cdiv(lin * t, lG)); ZT = C.add(sg(b2, Z2), sg(b3, Z3)); uz = C.cb_up(tcb(c, C.add(ZT, TK.tk_ofPt((dr, 0, 0, 0)))))
                a_ = up(uz + rZ + rho); dl = max(0, dr - rho)
                if C3 * (t + 9 * (dr + rho)) * a_ ** 2 < (W * t + 9 * dl * t + 24 * dl * dl) ** 3: out.append(("h", dc, rho, a_)); continue
                if ex is None:
                    iG = inv(c, g["G"]); C1, sT = c1tm(c, j); iS = inv(c, sT)
                    if iG is None or iS is None: return None
                    c3 = cu(mul(C1, sq(iS[1]))); ex = iG, iS, c3, C.cb_up(tcb(c, c3))
                iG, iS, c3, uc = ex; DT = mul(NT, iG[1]); rD = rN * C.cb_up(tcb(c, iG[1])) // t + 1
                if imlow(c, DT) > rD: out.append(("i",)); continue
                zt = C.add(ZT, DT); u2 = C.cb_up(tcb(c, zt)); rz = rZ + rD
                KT = mul(c3, sq(zt)); rK = uc * (rz * (2 * u2 + rz) // t + 1) // t + 1
                if imlow(c, KT) > rK: out.append(("k",)); continue
                # what stands in the way: remainder (second order in the box) or the width of the square
                w = phw(ET); fE = mul(TK.tk_ofPt(w), ET) if w is not None else ET; cand = []
                for f, r in ((DT, rD), (KT, rK), (fE, rE)): im = abs(cv(f[0][0][0]).imag) * T; cand.append(((im - f[2] - r - slot(c, f)) / max(1.0, im + f[2] + r + slot(c, f)), f[2] + r > slot(c, f)))
                hint(c, max(cand)[1]); return None
    return ("s", "L", (ps, [lG, Cb, sl, w1l, w2l, w3l, W], out, (ex[0][0], ex[1][0]) if ex else None))
def kill8(c, j):
    k = V5.V_kill3(c, j)
    if k: return k
    n = c.nums(j); g = gtm(c, j); return killY(c, n, g) or killL(c, n, g, j)
V5.kill5 = kill8
_pick = V5.Search.pick
CellS, CellW, rz2, NOR, TN = V5.CellS, V5.CellW, V5.rz2, V5.NOR, int(os.environ.get("XYD_TINY", "8"))
class Search(V5.Search):
    def tiny(s, kind, q0, zt, h, x, y):
        """does the square with the same centre and h / TN close?"""
        h2 = max(h // TN, 1); c = (CellS if kind == "s" else CellW)(Kd, q0, zt, h2); s.cnt(kind + ":tiny")
        if kind == "s" and c.vtype(): return True
        if not c.root(): return False
        if kind == "w": c.common()
        r = [kill8(c, j) for j in (1, 2)]
        return all(r) and bool(kill8(c, 0) or (kind == "s" and not NOR and rz2(c, x, y, h2)))
    def run(s, box, z, h, db=0, ds=0):
        x, y = z; ax, ay = max(abs(x) - h, 0), max(abs(y) - h, 0)
        if ax * ax + ay * ay >= (s.R1 + 1) ** 2: s.cnt("s:out"); return ("out",)
        if (abs(x) + h) ** 2 + (abs(y) + h) ** 2 <= s.R0 ** 2: s.cnt("s:skip"); return ("skip",)
        why = "size"; sp = "S"
        if h <= T // 8:
            q = s.bx.getD(box, s.sw); s.cnt("s:tried")
            if q is None: sp = "B"; why = "base"
            else:
                zt = (max(x, 0), max(-x, 0), max(y, 0), max(-y, 0)); c = CellS(Kd, q[0], zt, h); v = c.vtype()
                if v: s.cnt("s:V" + v[2][1]); s.cnt("s:leaf"); return v
                r = None
                if c.root():
                    r = [kill8(c, j) for j in range(3)]
                    if all(r): s.cnt("s:" + "".join(k[1][0] for k in r)); s.cnt("s:leaf"); return ("br", c.vC, r)
                    if r[1] and r[2] and not NOR:
                        z_ = rz2(c, x, y, h)
                        if z_: s.cnt("s:R" + "".join(k[1][0] for k in r[1:])); s.cnt("s:leaf"); return ("rz", c.vC, z_, r[1:])
                why = "".join(k[1][0] if k else "-" for k in r) if r else "cbrt"; sp = "S" if c.n0["LS"] == 0 or s.tiny("s", q[0], zt, h, x, y) else "B"
        return s.split(s.run, box, z, h, db, ds, sp, why, "s:", s.maxs)
    def runw(s, box, z, h, db=0, ds=0):
        x, y = z; m = max(abs(x) - h, abs(y) - h, 0); why = "size"; sp = "S"
        if h <= T // 4 or h * 4 <= m:
            q = s.bx.getW(box, s.sw); s.cnt("w:tried")
            if q is None: sp = "B"; why = "base"
            else:
                zt = (max(x, 0), max(-x, 0), max(y, 0), max(-y, 0)); c = CellW(Kd, q[0], zt, h)
                if c.lo2(c.k3R) > T * T: s.cnt("w:out"); return ("out",)
                if c.up(c.k3R) * T * T <= s.R1 ** 3: s.cnt("w:inn"); return ("inn",)
                r = None
                if c.root():
                    c.common(); r = [kill8(c, j) for j in range(3)]
                    if all(r): s.cnt("w:" + "".join(k[1][0] for k in r)); s.cnt("w:leaf"); return ("br", c.vC, r)
                sp, why = _pick(s, c, c.r0 if r else c.R, r)
        return s.split(s.runw, box, z, h, db, ds, sp, why, "w:", s.maxs + 4)
