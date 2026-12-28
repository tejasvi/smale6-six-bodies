"""group1.py: the same integers as the Lean checks of a group of roots (TTRFar1.CL.*), chart (x, t), in the same order of operations.
The functions at the end only propose numbers; the checks decide.
  mainXT     t^56 * main(s, v)                       nodeRow   N_j, scaled product P_j, W_j and the test for delta_j
  locOK      location inequality for one radii vector (nearest factor c)     cellOK  one square of the s-plane"""
import os, sys, fractions, itertools
HERE = os.path.dirname(os.path.abspath(__file__))
import boxes
F = fractions.Fraction


class Kit:
    def __init__(s):
        s.g = vars(boxes); s.mp = s.g["mp"]; s.G = s.g["G"]; s.E = s.g["E"]; s.TK = s.g["TK"]; s.K = s.g["K"]; s.P = s.g["P"]; s.ONE = 1 << s.P
        s.cb = lambda D, f: s.g["to_cb_xy"](s.P, D, f)
        from tra1_mirror import cb_up, cb_lo2
        s.up = lambda D, f: cb_up(s.cb(D, f)); s.lo2 = lambda D, f: cb_lo2(s.cb(D, f))
        s.one = s.TK.tk_cst(s.P, False, 1); s.two = s.TK.tk_cst(s.P, False, 2)
        s.omg = s.G.tk_omg(); s.omg2 = s.G.tk_omg2()

    def ops(s, Kv, D):
        TK = s.TK; P = s.P
        mul = lambda a, b: TK.tk_mul(P, Kv, D, a, b)
        return mul, TK.tk_add, TK.tk_sub, (lambda a: mul(a, a)), (lambda a: mul(a, mul(a, a))), TK.tk_neg


def mainXT(k, Kv, D, bm, s, v):
    mul, add, sub, sq, cu, neg = k.ops(Kv, D); one = k.one
    A2, t2, t4, mu2, mu3h = bm["A2"], bm["t2"], bm["t4"], bm["mu2"], bm["mu3h"]
    t6 = sq(bm["t3"]); s2 = sq(s); v2 = sq(v); A22 = sq(A2); ot = add(one, t2); at = mul(A2, t2); oa = add(one, at)
    k1 = mul(cu(mul(sub(mul(A2, s2), v2), sub(one, A2))), sq(mu3h))
    k2 = mul(cu(mul(add(one, mul(t2, v2)), A2)), mul(ot, sq(mu2)))
    k3 = mul(cu(add(one, mul(at, s2))), oa)
    t4v2 = mul(t4, v2)
    e1 = mul(mul(ot, mu2), sub(one, mul(mul(t4, A22), s2)))
    e2 = mul(A2, sub(sub(mul(ot, sub(mul(mu3h, t4v2), one)), mul(mul(ot, mul(mu2, A2)), t4v2)),
                     mul(add(add(one, mu2), mul(t2, mu3h)), sub(t4v2, one))))
    e3 = mul(mul(mul(mu2, mu3h), mul(oa, ot)), sub(mul(A22, s2), v2))
    B = mul(mul(k1, k3), sq(mul(mul(mu2, A2), e2))); A = mul(mul(k1, k2), sq(e1)); C = mul(mul(k2, k3), sq(e3))
    tB = mul(t6, B); tA = mul(t6, A); vC = mul(v2, C)
    return add(sub(sq(mul(v2, tB)), mul(mul(k.two, mul(s2, v2)), mul(tB, add(tA, vC)))), sq(mul(s2, sub(tA, vC))))


def nodeN(k, D, bm, z, vCand):
    """t^168 NX(z): product of mainXT over the three cube roots of rho(z)"""
    mul, add, sub, sq, cu, neg = k.ops(k.K, D); zT = k.TK.tk_ofPt(z)
    v = k.G.cert_cbrt(k.K, D, k.g["eval_rho_xt"](k.K, D, bm, zT), vCand)
    if v is None: return None
    return mul(mul(mainXT(k, k.K, D, bm, zT, v), mainXT(k, k.K, D, bm, zT, mul(k.omg, v))), mainXT(k, k.K, D, bm, zT, mul(k.omg2, v)))


def nodeP(k, D, z, cls, wts):
    """prod_i w_i (z - s_i), s_i the ball of class i, w_i constants"""
    mul, add, sub, sq, cu, neg = k.ops(k.K, D); zT = k.TK.tk_ofPt(z); acc = k.one
    for c, w in zip(cls, wts):
        acc = mul(acc, mul(k.TK.tk_ofPt(w), sub(zT, (c["sC"][0], c["sC"][1], c["sC"][2] + c["radS"]))))
    return acc


def nodeW(k, D, z, aT, facs):
    mul, add, sub, sq, cu, neg = k.ops(k.K, D); zT = k.TK.tk_ofPt(z); acc = aT
    for f in facs: acc = mul(acc, sub(sq(sub(zT, f["c"])), f["d"]))
    return acc


def nodeRow(k, D, bm, z, vCand, cls, wts, aT, facs):
    """smallest dl with |Q(z) - W(z)| <= dl / 2^P by the check (U 2^P)^2 <= dl^2 L"""
    N = nodeN(k, D, bm, z, vCand)
    if N is None: return None
    PP = nodeP(k, D, z, cls, wts); W = nodeW(k, D, z, aT, facs); mul, add, sub, *_ = k.ops(k.K, D)
    U = k.up(D, sub(N, mul(PP, W))); L = k.lo2(D, PP)
    if not L > 0: return None
    import math
    q = ((U << k.P) ** 2 + L - 1) // L; dl = math.isqrt(q); dl += (dl * dl < q)
    return dl, U, L, N, PP, W


def pt_dist(k, a, b):
    """upper bound g of |a - b| and lower bound l (certificate: l^2 <= lo2) in units 2^-P"""
    import math
    from tra1_mirror import cb_up, cb_lo2
    D0 = (0, 0, []); f = k.TK.tk_sub(k.TK.tk_ofPt(a), k.TK.tk_ofPt(b)); return k.up(D0, f), math.isqrt(k.lo2(D0, f))


def locOK(k, D, nodes, dls, aT, facs, Rv):
    """location for radii vector Rv (one per factor): sum_j dl_j prod_t (R_t + g) / (R_t l) < amin prod_f ((R_f - mu_f)^2 - d_f) / R_f^2"""
    import math
    amin = math.isqrt(k.lo2(D, aT)); P = k.P; rhs = k.ONE
    for f, R in zip(facs, Rv):
        mu = k.up(D, k.TK.tk_sub(f["c"], k.TK.tk_ofPt(f["g"]))); d = k.up(D, f["d"])
        if not (mu < R and (d << P) < (R - mu) ** 2): return False, None, None
        rhs = rhs * ((R - mu) ** 2 - (d << P)) // (R * R)
    rhs = (amin * rhs) >> P
    flat = [(f, R) for f, R in zip(facs, Rv) for _ in (0, 1)]; lhs = 0
    for j, z in enumerate(nodes):
        lam = k.ONE
        for (f, R), w in zip(flat, nodes[:j] + nodes[j + 1:]):
            g, _ = pt_dist(k, f["g"], w); _, l = pt_dist(k, z, w); lam = lam * (R + g) * k.ONE // (R * l) + 1
        lhs += ((dls[j] * lam) >> P) + 1
    return lhs < rhs, lhs, rhs


def cellBall(z, h): return ([[z]], [], (1449 * h) // 1024 + 1)


def er_parts(k, Kv, D, bm, s, u23):
    mul, add, sub, sq, cu, neg = k.ops(Kv, D)
    return mul(mul(s, mul(bm["t3"], cu(u23))), sub(k.one, mul(mul(k.G.tk_pow4(Kv, D, bm["x"]), bm["t4"]), sq(s))))


def er_b(k, Kv, D, bm, s, v, u12):
    mul, add, sub, sq, cu, neg = k.ops(Kv, D)
    return mul(mul(mul(v, s), cu(u12)), sub(mul(k.G.tk_pow4(Kv, D, bm["x"]), sq(s)), sq(v)))


def er_c(k, Kv, D, bm, v, u13):
    mul, add, sub, sq, cu, neg = k.ops(Kv, D)
    return mul(mul(mul(v, mul(bm["x"], bm["t3"])), cu(u13)), sub(k.one, mul(bm["t4"], sq(v))))


def cell_try(k, Kv, D, bmD, z, h, k3=False):
    """build + check one square; returns (certificate, None) or (None, reason)"""
    G = k.G; TK = k.TK; mp = k.mp; mul, add, sub, sq, cu, neg = k.ops(Kv, D); g = k.g; cb = lambda f: k.cb(D, f); T = mp.mpf(2) ** k.P
    val = lambda f: (lambda c: mp.mpc(c[0] - c[1], c[2] - c[3]) / T)(TK.cen(f)); sB = cellBall(z, h)
    rho = g["eval_rho_xt"](Kv, D, bmD, sB); vC = G.make_cbrt_cand(Kv, rho, mp.cbrt(val(rho))); vB = G.cert_cbrt(Kv, D, rho, vC)
    if vB is None: return None, "v"
    T23 = g["eval_T23_xt"](Kv, D, bmD, sB); c23 = G.make_rsqrt_cand(Kv, T23, 1 / mp.sqrt(val(T23))); u23 = G.cert_rsqrt(Kv, D, T23, c23)
    if u23 is None: return None, "u23"
    A = None; brs = []; stat = []
    for m, om in enumerate((None, k.omg, k.omg2)):
        vm = vB if om is None else mul(om, vB); ivc = G.make_inv_cand(Kv, D, vm); iv = G.cert_inv(Kv, D, vm, ivc)
        if iv is not None and g["cb_im_neg"](cb(mul(sB, iv))): brs.append(("negSV", ivc)); stat.append("n"); continue
        T12 = g["eval_T12_xt"](Kv, D, bmD, sB, vm); T13 = g["eval_T13_xt"](Kv, D, bmD, vm)
        c12 = G.make_rsqrt_cand(Kv, T12, 1 / mp.sqrt(val(T12))); c13 = G.make_rsqrt_cand(Kv, T13, 1 / mp.sqrt(val(T13)))
        u12 = G.cert_rsqrt(Kv, D, T12, c12); u13 = G.cert_rsqrt(Kv, D, T13, c13)
        if u12 is None or u13 is None: return None, "u_m%d" % m
        if A is None: A = er_parts(k, Kv, D, bmD, sB, u23)
        B = er_b(k, Kv, D, bmD, sB, vm, u12); C = er_c(k, Kv, D, bmD, vm, u13); ks = []; n3c = None
        for t12, t13 in ((1, 1), (1, -1), (-1, 1), (-1, -1)):
            e = add(A, B if t12 > 0 else neg(B)); e = sub(e, C) if t13 > 0 else add(e, C)
            if G.cb_nz(cb(e)): ks.append(("ew",)); stat.append("e"); continue
            a, b = (u12 if t12 > 0 else neg(u12)), (u13 if t13 > 0 else neg(u13))
            if n3c is None: n3c = G.tk_conj(g["eval_N3_xt"](Kv, D, bmD, sB, vm))
            n53 = mul(g["eval_N5_xt"](Kv, D, bmD, sB, vm, a, b, u23), n3c)
            if G.cb_imNz(cb(n53)): ks.append(("im",)); stat.append("i"); continue
            kk = []
            for sg in (1, -1):
                aa, bb, cc, nn = (a, b, u23, n53) if sg > 0 else (neg(a), neg(b), neg(u23), neg(n53)); r = None
                if G.cb_reNeg(cb(nn)): r = ("reNegN5N3",)
                elif G.cb_notNonnegReal(cb(g["eval_E3dRed_xt"](Kv, D, bmD, sB, vm, aa, bb, cc))): r = ("k2_e3dRed",)
                elif G.cb_reNeg(cb(g["eval_PolyHolder_xt"](Kv, D, bmD, sB, vm, aa, bb, cc))): r = ("k4_holder",)
                elif k3:
                    Q = g["make_poly_Q_from_M"](Kv, D, g["eval_J5Mat_xt"](Kv, D, bmD, sB, vm, aa, bb, cc)); r = ("k3_j5xt", Q) if Q is not None else None
                if r is None: return None, "pat m%d (%d,%d) sg%d" % (m, t12, t13, sg)
                kk.append(r)
            ks.append(("sg", kk[0], kk[1])); stat.append("s:" + kk[0][0][:5] + "/" + kk[1][0][:5])
        brs.append(("pats", c12, c13, ks))
    return dict(vC=vC, c23=c23, br=brs, stat=stat), None


def cell_tree(k, Kv, D, bmD, g0, R, z, h, depth, maxdep, k3from=99):
    """quad tree of the square (z, h) for the disc |s - g0| < R: ("out",), ("kill", cert), ("split", [4]) or None"""
    G = k.G; dx = (z[0] - z[1]) - (g0[0] - g0[1]); dy = (z[2] - z[3]) - (g0[2] - g0[3])
    ax = max(abs(dx) - h, 0); ay = max(abs(dy) - h, 0)
    if ax * ax + ay * ay >= R * R: return ("out",)
    c, why = cell_try(k, Kv, D, bmD, z, h, k3=depth >= k3from)
    if c is not None: return ("kill", c)
    if depth >= maxdep: return ("FAIL", why, z, h)
    h2 = h // 2; ch = []
    for sx in (-1, 1):
        for sy in (-1, 1):
            re = z[0] - z[1] + sx * h2; im = z[2] - z[3] + sy * h2
            ch.append(cell_tree(k, Kv, D, bmD, g0, R, (max(re, 0), max(-re, 0), max(im, 0), max(-im, 0)), h2, depth + 1, maxdep, k3from))
    return ("split", ch)


def tree_stat(t, st=None):
    st = {} if st is None else st
    if t[0] == "split":
        for c in t[1]: tree_stat(c, st)
    elif t[0] == "kill":
        st["kill"] = st.get("kill", 0) + 1
        for q in t[1]["stat"]: st[q] = st.get(q, 0) + 1
    else:
        st[t[0]] = st.get(t[0], 0) + 1
        if t[0] == "FAIL": st.setdefault("first", (t[1], t[2], t[3]))
    return st
