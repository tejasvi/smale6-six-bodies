"""group6.py: the checks TTRFar1.CL3: the origin moves with the box, s = ctr(x, t) + zeta. Nodes, centres of the factors, discs and squares live in the zeta plane;
the product P = prod w_i (z - s_i) carries normalisers nu_l(x, t), so that every partial product varies little. Everything else as in group4."""
import os, sys, math
HERE = os.path.dirname(os.path.abspath(__file__))
from group4 import *
import group1 as V1


def at(k, ctr, z):
    """s = ctr + z as a Taylor model"""
    return k.TK.tk_add(ctr, k.TK.tk_ofPt(z))


def nodeN5(k, D, bm, zT, vCand):
    mul = k.ops(k.K, D)[0]; v = k.G.cert_cbrt(k.K, D, k.g["eval_rho_xt"](k.K, D, bm, zT), vCand)
    if v is None: return None
    return mul(mul(mainXT(k, k.K, D, bm, zT, v), mainXT(k, k.K, D, bm, zT, mul(k.omg, v))), mainXT(k, k.K, D, bm, zT, mul(k.omg2, v)))


def nodeP5(k, D, zT, cls, wts, nus):
    """nus[i] = None or a Taylor model that multiplies the product after class i"""
    mul, add, sub, *_ = k.ops(k.K, D); acc = k.one
    for c, w, nu in zip(cls, wts, nus):
        acc = mul(acc, mul(k.TK.tk_ofPt(w), sub(zT, (c["sC"][0], c["sC"][1], c["sC"][2] + c["radS"]))))
        if nu is not None: acc = mul(acc, nu)
    return acc


def fit_poly(k, r1, r2, vals):
    G = k.G; c = G.PINV * k.mp.matrix(vals); rows = []; n = 0
    for d in range(k.K + 1):
        row = []
        for j in range(d + 1): row.append(G.ptc(c[n] / (r1 ** (d - j) * r2 ** j))); n += 1
        rows.append(row)
    return (rows, [], 0)


def dist6(k, D, a, b):
    """upper bound g and lower bound l of |a - b| for two exact polynomials"""
    f = k.TK.tk_sub(a, b); return k.up(D, f), math.isqrt(k.lo2(D, f))


def locOK6(k, D, nodes, dls, facs, Rv):
    """facs: g = origin of the disc (Taylor model without remainder), c = centre, d; nodes = Taylor models without remainder"""
    P = k.P; rhs = k.ONE; flat = []
    for f, R in zip(facs, Rv):
        mu = k.up(D, k.TK.tk_sub(f["c"], f["g"]))
        if not mu < R: return False, None, None
        if f["two"]:
            d = k.up(D, f["d"])
            if not (d << P) < (R - mu) ** 2: return False, None, None
            rhs = rhs * ((R - mu) ** 2 - (d << P)) // (R * R); flat += [(f, R), (f, R)]
        else: rhs = rhs * (R - mu) // R; flat += [(f, R)]
    lhs = 0; dc = {}
    def ds(a, b, ka, kb):
        if (ka, kb) not in dc: dc[(ka, kb)] = dist6(k, D, a, b)
        return dc[(ka, kb)]
    for j, z in enumerate(nodes):
        lam = k.ONE; others = [i for i in range(len(nodes)) if i != j]
        for (f, R), i in zip(flat, others):
            g, _ = ds(f["g"], nodes[i], id(f), i); _, l = ds(z, nodes[i], "n%d" % j, i)
            if l == 0: return False, None, None
            lam = ((lam * (R + g)) << P) // (R * l) + 1
        lhs += ((dls[j] * lam) >> P) + 1
    return lhs < rhs, lhs, rhs


def nodeW6(k, D, zT, facs):
    mul, add, sub, sq, cu, neg = k.ops(k.K, D); acc = k.one
    for f in facs: acc = mul(acc, sub(sq(sub(zT, f["c"])), f["d"]) if f["two"] else sub(zT, f["c"]))
    return acc


def nodeRow6(k, D, zT, N, PP, nT, facs, inv):
    mul, add, sub, *_ = k.ops(k.K, D); PI = mul(PP, inv); W = nodeW6(k, D, zT, facs); NN = mulAll(k, D, nT, N); U = k.up(D, sub(mul(NN, inv), mul(PI, W))); L = k.lo2(D, PI)
    if not L > 0: return None
    q = ((U << k.P) ** 2 + L - 1) // L; dl = math.isqrt(q); dl += (dl * dl < q); return dl


def fit6(k, c1, c2, r1, r2, cls, wts, near, rad0, blk, moving):
    """as fit_moving, every factor with its own origin: g = centre polynomial (moving) or its constant term (fixed)"""
    mp = k.mp; GR = k.G.GRID; nk = sum(2 if t else 1 for t, _ in near); w = mp.exp(2j * mp.pi / 3); wv = [mp.mpc(a[0] - a[1], a[2] - a[3]) / mp.mpf(2) ** k.P for a in wts]; per = []
    def solve(x, t, ss, cen, rad):
        nod = []
        for n, ((two, _), c) in enumerate(zip(near, cen)): nod += [c + rad[n] * w ** i for i in range((2 if two else 1) + (1 if n == 0 else 0))]
        o = cen[0]; q = []
        for z in nod:
            p = mp.mpf(1)
            for s, wi in zip(ss, wv): p *= wi * (z - s)
            q.append(nx_num(k, x, t, z) / p)
        co = mp.lu_solve(mp.matrix([[(z - o) ** (nk - i) for i in range(nk + 1)] for z in nod]), mp.matrix(q)); a = co[0]
        left = [o + z for z in (mp.polyroots([co[i] / a for i in range(nk + 1)], maxsteps=400, extraprec=120) if nk > 1 else [-co[1] / a])]; cs = []; ds = []
        for (two, _), c in zip(near, cen):
            left.sort(key=lambda z: abs(z - c)); p = left[:2 if two else 1]; left = left[len(p):]
            cs.append((p[0] + p[1]) / 2 if two else p[0]); ds.append(((p[0] - p[1]) / 2) ** 2 if two else mp.mpf(0))
        return a, cs, ds
    for u, vv in GR:
        X, Y = r1 * u, r2 * vv; x, t = c1 + X, c2 + Y; ss = [poly_at(k, c["sC"], X, Y) for c in cls]
        a, cs, ds = solve(x, t, ss, [c for _, c in near], rad0); a, cs, ds = solve(x, t, ss, cs, [max(2 * mp.sqrt(abs(d)), mp.mpf("1e-3") * (1 + abs(c))) for c, d in zip(cs, ds)]); per.append((a, cs, ds, ss))
    fit = lambda v: fit_poly(k, r1, r2, v); m = len(near); n = len(cls); nus = [None] * n; tot = [mp.mpf(1)] * len(per); cons, sc = scale_consts(k, per[0][0] * mp.mpf(1)); facs = []
    for i, (two, _) in enumerate(near):
        c = fit([p[1][i] for p in per]); d = fit([p[2][i] for p in per]); g = c if moving else ([[c[0][0][0]]], [], 0); facs.append(dict(two=two, c=c, d=d, g=g))
    ref = [p[1][0] if moving else per[0][1][0] for p in per]
    for l in range(0, n, blk):
        hi = min(n, l + blk); v = []
        for j, p in enumerate(per):
            q = mp.mpf(1)
            for i in range(l, hi): q *= wv[i] * (ref[j] - p[3][i])
            v.append(1 / q); tot[j] *= q
        nus[hi - 1] = v
    nus[n - 1] = [v * p[0] * sc * q for v, p, q in zip(nus[n - 1], per, tot)]; sp = lambda v: max(abs(z / v[0] - 1) for z in v)
    info = dict(a=sp([p[0] for p in per]), Nc=sp([p[0] * q for p, q in zip(per, tot)])); return facs, [None if v is None else fit(v) for v in nus], cons, info


def shift(k, g, z): return k.TK.tk_add(g, k.TK.tk_ofPt(z))


def slotS(k, ctrC, z):
    """s = ctr + z + slot on a square"""
    s = k.TK.tk_add(ctrC, k.TK.tk_ofPt(z)); return (s[0], [(1 << k.P, 0, 0, 0)], s[2])


def cell_try5(k, Kv, D0, bmD, z, h, k3=False):
    """as group2.cell_try, with big12 / big13 / big23 where a reciprocal square root has no certificate. br: negSV | pats | big12 c13 | big13 c12 | big23 c12 c13; c23 = None if T23 has none"""
    G = k.G; TK = k.TK; mp = k.mp; D = cellDev(D0, h); mul, add, sub, sq, cu, neg = k.ops(Kv, D); g = k.g; T = mp.mpf(2) ** k.P; one = k.one
    val = lambda f: (lambda c: mp.mpc(c[0] - c[1], c[2] - c[3]) / T)(TK.cen(f)); s = slotS(k, bmD["org"], z)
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


def outQ6(k, Kv, D0, cl, org, z, h):
    from tra1_mirror import cb_lo2, cb_up
    D = cellDev(D0, h); mul, add, sub, sq, *_ = k.ops(Kv, D); s = slotS(k, org, z); dr = lambda f: k.G.drop_order(Kv, D, f); acc = k.one
    for f in cl["facs"]: e = sub(s, dr(f["c"])); acc = mul(acc, sub(sq(e), dr(f["d"])) if f["two"] else e)
    tot = 0; nodes = cl["nodes"]; up = [cb_up(tcb(k, D, sub(s, dr(w)))) for w in nodes]
    for j in range(len(nodes)):
        lam = k.ONE
        for i, l in zip([i for i in range(len(nodes)) if i != j], cl["lss"][j]): lam = lam * up[i] // l + 1
        tot += ((cl["dls"][j] * lam) >> k.P) + 1
    return tot * tot < cb_lo2(tcb(k, D, acc))


def cell_tree6(k, Kv, D, bmD, R, z, h, depth, maxdep, k3from=99, budget=None, cl=None):
    """disc |zeta| < R around the origin bmD["org"]"""
    dx = z[0] - z[1]; dy = z[2] - z[3]; ax = max(abs(dx) - h, 0); ay = max(abs(dy) - h, 0)
    if ax * ax + ay * ay >= R * R: return ("out",)
    if cl is not None and outQ6(k, Kv, D, cl, bmD["org"], z, h): return ("outQ",)
    if budget is not None:
        budget[0] -= 1
        if budget[0] < 0: return ("FAIL", "budget", z, h)
    c, why = cell_try5(k, Kv, D, bmD, z, h, k3=depth >= k3from)
    if c is not None: return ("kill", c)
    if depth >= maxdep: return ("FAIL", why, z, h)
    h2 = h // 2; ch = []
    for sx in (-1, 1):
        for sy in (-1, 1):
            re = dx + sx * h2; im = dy + sy * h2; t = cell_tree6(k, Kv, D, bmD, R, (max(re, 0), max(-re, 0), max(im, 0), max(-im, 0)), h2, depth + 1, maxdep, k3from, budget, cl)
            if t[0] == "FAIL": return t
            ch.append(t)
    return ("split", ch)
