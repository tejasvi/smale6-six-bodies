"""squares16.py: one cube root eliminated by the equation (tests S and M, OpsV9), squares on the real axis where the solution is real for another reason (D)."""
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
RULE = int(os.environ.get("XYD_RULE", "0"))
ORD = (((0, "t12", "E2", "N2", "Z2"), (1, "t13", "E3", "N3", "Z3"), (2, "t23", "E1", "N1", None)), ((1, "t13", "E3", "N3", "Z3"), (0, "t12", "E2", "N2", "Z2"), (2, "t23", "E1", "N1", None)), ((2, "t23", "E1", "N1", None), (0, "t12", "E2", "N2", "Z2"), (1, "t13", "E3", "N3", "Z3")))
def mulu(a, b): return a * b // T + 1
def vary(c, f):
    """relative variation of f over the box and the square"""
    return (boxl(c, f) + slot(c, f) + f[2]) / max(1.0, size(cv(TK.cen(f))))
def killM(c, n, g, j):
    t = T; dn, up = rM, rP; N = type("N", (), n); mul, sq, cu = c.o.mul, c.o.sq, c.o.cu; one = C.cst(1)
    G0 = tcb(c, g["G"]); lG = dn(isq(C.cb_lo2(G0))); sl = dn(N.LS)
    if min(lG, sl) <= 0: return None
    if not hasattr(c, "lw23"): c.lw23 = (c.lo(c.b["w2"]), c.lo(c.b["w3"]))
    w1l, w2l, w3l = dn(N.Lw1), dn(c.lw23[0]), dn(c.lw23[1]); W = dn((w1l * w2l + w1l * w3l + w2l * w3l) // t); Cb = up(cdiv(N.uC1 * t * t, sl * sl)); C3 = Cb ** 3; head = [lG, Cb, sl, w1l, w2l, w3l, W]; gc = cz(G0); sg = lambda b, f: C.neg(f) if b else f
    roots = {}; upc = lambda f: C.cb_up(tcb(c, f)); z0 = TK.tk_ofPt((0, 0, 0, 0)); ex = {}
    def root(k):
        if k not in roots:
            f = g[("t12", "t13", "t23")[k]]; p = pcand(f); et = eta2(upc(C.sub(mul(sq(p), cu(f)), one))) if p is not None else None; roots[k] = None if et is None or 2 * et > t else (p, et)
        return roots[k]
    def inverses():
        if "x" not in ex:
            iG = inv(c, g["G"]); C1, sT = c1tm(c, j); iS = inv(c, sT); ex["x"] = None if iG is None or iS is None else (iG, iS) + (lambda c3: (c3, upc(c3)))(cu(mul(C1, sq(iS[1]))))
        return ex["x"]
    def teste(ET, rE):
        E = tcb(c, ET)
        if (E[4] + rE) ** 2 < (E[0] - E[1]) ** 2 + (E[2] - E[3]) ** 2: return ("e",)
        w = phw(ET)
        if w is not None and imlow(c, mul(TK.tk_ofPt(w), ET)) > mulu(abs(w[0] - w[1]) + abs(w[2] - w[3]), rE): return ("f", w)
        return None
    def testn(NT, rN, ZT, rZ):
        Nn = tcb(c, NT); Nn = tuple(Nn[:4]) + (Nn[4] + rN,)
        if offpos0(Nn, G0): return ("d",)
        q = cz(Nn) / gc; rd = lambda v: (int(v * T) + UNIT // 2) // UNIT * UNIT; dr, di = max(0, rd(q.real)), rd(q.imag); dc = (dr, 0, max(di, 0), max(-di, 0)); lin = upc(C.sub(NT, mul(TK.tk_ofPt(dc), g["G"]))) + rN; rho = up(cdiv(lin * t, lG))
        a_ = up(upc(C.add(ZT, TK.tk_ofPt((dr, 0, 0, 0)))) + rZ + rho); dl = max(0, dr - rho)
        if C3 * (t + 9 * (dr + rho)) * a_ ** 2 < (W * t + 9 * dl * t + 24 * dl * dl) ** 3: return ("h", dc, rho, a_)
        x = inverses()
        if x is None: return None
        iG, iS, c3, uc = x; DT = mul(NT, iG[1]); rD = mulu(rN, upc(iG[1]))
        if imlow(c, DT) > rD: return ("i",)
        zt = C.add(ZT, DT); rz = rZ + rD; KT = mul(c3, sq(zt)); rK = mulu(uc, mulu(rz, 2 * upc(zt) + rz))
        if imlow(c, KT) > rK: return ("k",)
        return None
    er = lambda f, e: upc(f) * e // t + 1; el = lambda m, a, b: C.sub(a, mul(m, b)); gz = lambda q: g[q[4]] if q[4] else z0; prod = {}
    def Xp(q):
        if q[0] not in prod: p = root(q[0]); f = mul(g[q[2]], p[0]); prod[q[0]] = (f, er(f, p[1]))
        return prod[q[0]]
    for je in sorted(range(3), key=lambda k: -vary(c, g[("t12", "t13", "t23")[k]])):
        J, A, B = ORD[je]; pa, pb = root(A[0]), root(B[0])
        if pa is None or pb is None: continue
        iE = inv(c, g[J[2]])
        if iE is None: continue
        iv = iE[1]; pj = root(J[0]); (Xk, xk), (Xl, xl) = Xp(A), Xp(B); mm = {}; nz = {}
        def NZ(bk, bl):
            if not mm:
                mN, mZ = mul(g[J[3]], iv), mul(gz(J), iv); mm["Y"] = mul(el(mN, g[A[3]], g[A[2]]), pa[0]), mul(el(mN, g[B[3]], g[B[2]]), pb[0]); mm["Z"] = mul(el(mZ, gz(A), g[A[2]]), pa[0]), mul(el(mZ, gz(B), g[B[2]]), pb[0])
                mm["r"] = er(mm["Y"][0], pa[1]) + er(mm["Y"][1], pb[1]), er(mm["Z"][0], pa[1]) + er(mm["Z"][1], pb[1])
            if (bk, bl) not in nz: (Yk, Yl), (Zk, Zl), (rN, rZ) = mm["Y"], mm["Z"], mm["r"]; nz[(bk, bl)] = testn(C.add(sg(bk, Yk), sg(bl, Yl)), rN, C.add(sg(bk, Zk), sg(bl, Zl)), rZ)
            return nz[(bk, bl)]
        def fin(out, ty, pre):
            x = ex.get("x"); return ("s", ty, pre + (head, out, (x[0][0], x[1][0]) if x and any(r[0] in "ik" for r in out) else None))
        if pj is not None:
            Xj, xj = Xp(J); rE = xk + xl + xj; out = []
            for bk, bl, bj in ((a, b, d) for a in (0, 1) for b in (0, 1) for d in (0, 1)):
                r = teste(C.add(C.add(sg(bk, Xk), sg(bl, Xl)), sg(bj, Xj)), rE) or NZ(bk, bl)
                if r is None: break
                out.append(r)
            else: return fin(out, "S", (je, iE[0], pj, pa, pb))
        T3 = cu(g[J[1]]); u3 = upc(T3); ui = upc(iv); rp = mulu(xk + xl, ui); out = []
        for bk, bl in ((0, 0), (0, 1), (1, 0), (1, 1)):
            Q = mul(C.add(sg(bk, Xk), sg(bl, Xl)), iv); r = teste(C.sub(mul(T3, sq(Q)), one), mulu(u3, mulu(rp, 2 * upc(Q) + rp))) or NZ(bk, bl)
            if r is None: break
            out.append(r)
        else: return fin(out, "M", (je, iE[0], pa, pb))
    return None
def rd2(c, x, y, h):
    """leaf D: ([U2, l12, U3, l13, cv, Vp, VV, P2, P3, 0, 0, ku, tu, Kp, 0, lA3] in units, [l23, R3, lG, dm, a, b, Q, M, ln1, ls]) or None"""
    t = T; b = c.b; be = tcb(c, c.e); up, dn = rP, rM
    if not be[0] + be[4] <= be[1]: return None
    N = type("N", (), dict(c.nums(0), uo2=c.up(c.o2), LA3=c.lo(b["A3"]))); vb = tcb(c, c.v0); rl = max(0, vb[0] - vb[1] - vb[4]); im = abs(vb[2] - vb[3]) + vb[4]; l12, l13 = dn(N.L12), dn(N.L13); R0 = N.uS
    if min(l12, l13, rl) <= 0: return None
    U2, U3 = up(cub(t, l12)), up(cub(t, l13)); cv_ = dn((3 * rl * rl - im * im) // t) if 3 * rl * rl > im * im else 0
    if cv_ <= 0 or N.uA2 * R0 ** 2 + im ** 2 * t > rl ** 2 * t: return None
    Vp = up(cdiv(3 * R0 ** 2, cv_)); VV = up(cdiv(N.uv * Vp, t)); P2 = up(cdiv(3 * U2 * N.uo2 * (N.uA2 * R0 + VV * t), l12 * t * t)); P3 = up(cdiv(3 * U3 * (t + N.uA3) * VV, l13 * t))
    ku = up(isq(cdiv(N.u23 ** 3, t)) + 1); tu = up(isq(N.u23 * t) + 1); Kp = up(cdiv(3 * tu * N.ue * N.uA2 * R0, t ** 3)); lA3 = dn(N.LA3)
    if N.uA2 * R0 ** 2 > lA3 * t * t: return None
    g = gtm(c, 0); uf = lambda k: C.cb_up(tcb(c, g[k])); lf = lambda k: isq(C.cb_lo2(tcb(c, g[k]))); uN1, uN2, uN3, uG = uf("N1"), uf("N2"), uf("N3"), uf("G"); ln1, lG, l23, ls = lf("N1"), lf("G"), lf("t23"), N.LS
    if min(ln1, lG, l23, ls) <= 0: return None
    R3 = cub(t, l23); S = uN1 * R3 + uN2 * U2 + uN3 * U3; dm = cdiv(S, lG); a, b_ = cdiv(3 * R0 ** 2 * t ** 2, rl ** 3), cdiv(3 * R0 ** 2 * t ** 2, ls ** 3); Q = cdiv(dm * uG + uN2 * U2 + uN3 * U3, t)
    M = cdiv(dm * N.uA2 * N.uA3 * 3 * R0 ** 2 + t ** 2 * (uN2 * (U2 * (a + b_) + P2 * t) + uN3 * (U3 * a + P3 * t)), t ** 4); X2l, Y2u = max(0, abs(x) - h) ** 2, (abs(y) + h) ** 2
    if (Kp * Q + ku * M) * R0 ** 3 < ln1 * max(0, 3 * X2l - Y2u) * t ** 2: return ([U2, l12, U3, l13, cv_, Vp, VV, P2, P3, 0, 0, ku, tu, Kp, 0, lA3], [l23, R3, lG, dm, a, b_, Q, M, ln1, ls])
    return None
def kill8(c, j):
    k = V5.V_kill3(c, j)
    if k: return k
    n = c.nums(j); g = gtm(c, j); return killY(c, n, g) or killM(c, n, g, j)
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
        return all(r) and bool(kill8(c, 0) or (kind == "s" and not NOR and (rz2(c, x, y, h2) or rd2(c, x, y, h2))))
    def small(s, kind, q0, zt, h, x, y):
        if RULE == 0: return s.tiny(kind, q0, zt, h, x, y)
        h2 = h // 2
        for a in (-1, 1):
            for b in (-1, 1):
                x2, y2 = x + a * h2, y + b * h2
                if s.tiny(kind, q0, (max(x2, 0), max(-x2, 0), max(y2, 0), max(-y2, 0)), h2, x2, y2): return True
        return False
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
                        z_ = rd2(c, x, y, h)
                        if z_: s.cnt("s:D" + "".join(k[1][0] for k in r[1:])); s.cnt("s:leaf"); return ("rd", c.vC, z_, r[1:])
                why = "".join(k[1][0] if k else "-" for k in r) if r else "cbrt"; sp = "S" if c.n0["LS"] == 0 or s.small("s", q[0], zt, h, x, y) else "B"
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
                sp, why = _pick(s, c, c.r0 if r else c.R, r); sp = sp if RULE == 0 else "S" if s.small("w", q[0], zt, h, x, y) else "B"
        return s.split(s.runw, box, z, h, db, ds, sp, why, "w:", s.maxs + 4)

def leaves(t): return sum(leaves(x) for x in t[-1]) if t[0] in ("B", "S") else (1 if t[0] in ("br", "V", "leaf", "rz", "rd") else 0)
