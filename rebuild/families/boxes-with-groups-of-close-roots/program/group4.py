"""group4.py: group3 with the two sign tests that need no conjugation (Lean SgKill.e3 / SgKill.hol, OpsV2.cellK / cellG): linear in s, no ball for the slot."""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
from group3 import *
import group1 as V1


def cellK(k, Kv, D, bm, s, v, a, b, c, i3):
    """K = C1^3 (Z1 / N3)^2, at a true point e^3 / S^5"""
    mul, add, sub, sq, cu, neg = k.ops(Kv, D); one = k.one; s2 = sq(s); v2 = sq(v); x3 = cu(bm["x"]); ua = mul(x3, cu(a)); oA = sub(one, bm["A2"])
    C1 = add(add(mul(bm["w1"], s2), mul(bm["w2"], v2)), mul(mul(bm["t2"], bm["w3h"]), mul(s2, v2)))
    Z = add(add(mul(mul(k.g["eval_N3_xt"](Kv, D, bm, s, v), mul(bm["w2"], oA)), ua), mul(mul(bm["w3h"], oA), mul(cu(v), ua))),
            mul(mul(bm["w3h"], bm["t3"]), sub(mul(mul(bm["A2"], add(one, bm["t2"])), cu(b)), mul(add(one, mul(bm["A2"], bm["t2"])), mul(x3, cu(c))))))
    return mul(cu(C1), sq(mul(Z, i3)))


def cellG(k, Kv, D, bm, kT, q):
    """K (1 + 9 l) - (uM + 9 l + 24 l^2)^3, l = w3h N5 / N3"""
    mul, add, sub, sq, cu, neg = k.ops(Kv, D); cst = lambda n: k.TK.tk_cst(k.P, False, n); l = mul(bm["w3h"], q); l9 = mul(cst(9), l); w3 = mul(bm["t2"], bm["w3h"])
    uM = add(add(mul(bm["w1"], bm["w2"]), mul(bm["w1"], w3)), mul(bm["w2"], w3))
    return sub(mul(kT, add(cst(1), l9)), cu(add(add(uM, l9), mul(cst(24), sq(l)))))


def cell_try(k, Kv, D0, bmD, z, h, k3=False):
    """as group2.cell_try, with big12 / big13 / big23 where a reciprocal square root has no certificate. br: negSV | pats | big12 c13 | big13 c12 | big23 c12 c13; c23 = None if T23 has none"""
    G = k.G; TK = k.TK; mp = k.mp; D = cellDev(D0, h); mul, add, sub, sq, cu, neg = k.ops(Kv, D); g = k.g; T = mp.mpf(2) ** k.P; one = k.one
    val = lambda f: (lambda c: mp.mpc(c[0] - c[1], c[2] - c[3]) / T)(TK.cen(f)); s = ([[z]], [(1 << k.P, 0, 0, 0)], 0)
    def rs(TT):
        v = val(TT)
        if v == 0: return None, None
        c = G.make_rsqrt_cand(Kv, TT, 1 / mp.sqrt(v)); return c, G.cert_rsqrt(Kv, D, TT, c)
    rho = g["eval_rho_xt"](Kv, D, bmD, s)
    if val(rho) == 0: return None, "v"
    vC = G.make_cbrt_cand(Kv, rho, mp.cbrt(val(rho))); v0 = G.cert_cbrt(Kv, D, rho, vC)
    if v0 is None: return None, "v"
    T23 = g["eval_T23_xt"](Kv, D, bmD, s); c23, u23 = rs(T23)
    if u23 is None: c23 = None
    A = V1.er_parts(k, Kv, D, bmD, s, u23) if u23 is not None else None; brs = []; stat = []; x4 = None
    def x4f():
        nonlocal x4
        if x4 is None: x4 = G.tk_pow4(Kv, D, bmD["x"])
        return x4
    for m, om in enumerate((None, k.omg, k.omg2)):
        v = v0 if om is None else mul(om, v0); ivc = G.make_inv_cand(Kv, D, v); iv = G.cert_inv(Kv, D, v, ivc)
        if iv is not None and g["cb_im_neg"](tcb(k, D, mul(s, iv))): brs.append(("negSV", ivc)); stat.append("n"); continue
        T12 = g["eval_T12_xt"](Kv, D, bmD, s, v); T13 = g["eval_T13_xt"](Kv, D, bmD, v); (c12, u12), (c13, u13) = rs(T12), rs(T13)
        if u23 is None or u12 is None or u13 is None:
            if [u23, u12, u13].count(None) > 1: return None, "two_m%d" % m
            if u23 is None:
                a0 = mul(mul(s, bmD["t3"]), sub(one, mul(mul(x4f(), bmD["t4"]), sq(s))))
                if not bigOK(k, D, V1.er_b(k, Kv, D, bmD, s, v, u12), V1.er_c(k, Kv, D, bmD, v, u13), a0, T23): return None, "big23_m%d" % m
                brs.append(("big23", c12, c13))
            elif u12 is None:
                b0 = mul(mul(v, s), sub(mul(x4f(), sq(s)), sq(v)))
                if not bigOK(k, D, A, V1.er_c(k, Kv, D, bmD, v, u13), b0, T12): return None, "big12_m%d" % m
                brs.append(("big12", c13))
            else:
                c0 = mul(mul(v, mul(bmD["x"], bmD["t3"])), sub(one, mul(bmD["t4"], sq(v))))
                if not bigOK(k, D, A, V1.er_b(k, Kv, D, bmD, s, v, u12), c0, T13): return None, "big13_m%d" % m
                brs.append(("big13", c12))
            stat.append("B"); continue
        B = V1.er_b(k, Kv, D, bmD, s, v, u12); C = V1.er_c(k, Kv, D, bmD, v, u13); ks = []; inv3 = None; i3 = None
        for t12, t13 in ((1, 1), (1, -1), (-1, 1), (-1, -1)):
            e = add(A, B if t12 > 0 else neg(B)); e = sub(e, C) if t13 > 0 else add(e, C)
            if G.cb_nz(tcb(k, D, e)): ks.append(("ew",)); stat.append("e"); continue
            a, b = (u12 if t12 > 0 else neg(u12)), (u13 if t13 > 0 else neg(u13))
            if inv3 is None:
                n3 = g["eval_N3_xt"](Kv, D, bmD, s, v)
                if val(n3) == 0: inv3 = ([[(0, 0, 0, 0)]], [], 0)
                else: inv3 = G.make_inv_cand(Kv, D, n3); i3 = G.cert_inv(Kv, D, n3, inv3)
            q = None
            if i3 is not None:
                q = mul(g["eval_N5_xt"](Kv, D, bmD, s, v, a, b, u23), i3)
                if G.cb_imNz(tcb(k, D, q)): ks.append(("im",)); stat.append("i"); continue
            kk = []; kT = None; kbad = False; D1 = (D0[0], D0[1], []); sd = drop0(k, D, s); vd = drop0(k, D, v)
            for sg in (1, -1):
                r = None
                if q is not None and G.cb_reNeg(tcb(k, D, q if sg > 0 else neg(q))): r = ("reNeg",)
                if r is None and i3 is not None:
                    if kT is None: kT = cellK(k, Kv, D, bmD, s, v, a, b, u23, i3); kbad = G.cb_notNonnegReal(tcb(k, D, kT))
                    if kbad: r = ("e3",)
                    elif G.cb_notNonnegReal(tcb(k, D, cellG(k, Kv, D, bmD, kT, q if sg > 0 else neg(q)))): r = ("hol",)
                if r is None:
                    aa, bb, cc = [drop0(k, D, f if sg > 0 else neg(f)) for f in (a, b, u23)]; cbx = lambda f: g["to_cb_xy"](k.P, D1, f)
                    if G.cb_notNonnegReal(cbx(g["eval_E3dRed_xt"](Kv, D1, bmD, sd, vd, aa, bb, cc))): r = ("k2_e3dRed",)
                    elif G.cb_reNeg(cbx(g["eval_PolyHolder_xt"](Kv, D1, bmD, sd, vd, aa, bb, cc))): r = ("k4_holder",)
                    elif k3:
                        M = g["eval_J5Mat_xt"](Kv, D1, bmD, sd, vd, aa, bb, cc); Q = g["make_poly_Q_from_M"](Kv, D1, M) if M is not None else None
                        r = ("k3_j5xt", Q) if Q is not None else None
                if r is None: return None, "pat m%d (%d,%d) sg%d" % (m, t12, t13, sg)
                kk.append(r)
            ks.append(("sg", kk[0], kk[1])); stat.append("s:" + kk[0][0][:5] + "/" + kk[1][0][:5])
        brs.append(("pats", c12, c13, inv3, ks))
    return dict(vC=vC, c23=c23, br=brs, stat=stat), None


def cell_tree(k, Kv, D, bmD, g0, R, z, h, depth, maxdep, k3from=99, budget=None, cl=None):
    dx = (z[0] - z[1]) - (g0[0] - g0[1]); dy = (z[2] - z[3]) - (g0[2] - g0[3]); ax = max(abs(dx) - h, 0); ay = max(abs(dy) - h, 0)
    if ax * ax + ay * ay >= R * R: return ("out",)
    if cl is not None and outQ(k, Kv, D, cl, z, h): return ("outQ",)
    if budget is not None:
        budget[0] -= 1
        if budget[0] < 0: return ("FAIL", "budget", z, h)
    c, why = cell_try(k, Kv, D, bmD, z, h, k3=depth >= k3from)
    if c is not None: return ("kill", c)
    if depth >= maxdep: return ("FAIL", why, z, h)
    h2 = h // 2; ch = []
    for sx in (-1, 1):
        for sy in (-1, 1):
            re = z[0] - z[1] + sx * h2; im = z[2] - z[3] + sy * h2
            t = cell_tree(k, Kv, D, bmD, g0, R, (max(re, 0), max(-re, 0), max(im, 0), max(-im, 0)), h2, depth + 1, maxdep, k3from, budget, cl)
            if t[0] == "FAIL": return t
            ch.append(t)
    return ("split", ch)


