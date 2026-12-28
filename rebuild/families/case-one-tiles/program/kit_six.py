import kit_first as C1
from collections import Counter
import common as E
import quantities as G
import mpmath as mp
import time

TK = G.TK
P = G.P
K = G.K
ONE = G.ONE
W1C = G.W1C
def eval_base_c1xy_v6(Kv, Dc, x0_pt, y0_pt, bn):

    one = TK.tk_cst(P, False, 1)
    x = TK.tk_add(TK.tk_ofPt(x0_pt), G.tk_varX())
    y = TK.tk_add(TK.tk_ofPt(y0_pt), G.tk_varY())
    x2 = G.tk_sq(Kv, Dc, x); y2 = G.tk_sq(Kv, Dc, y)
    x3 = G.tk_cube(Kv, Dc, x); y3 = G.tk_cube(Kv, Dc, y)
    A2 = TK.tk_neg(x2); A3 = TK.tk_neg(y2)
    den = TK.tk_sub(y3, x3)
    invDen = G.make_inv_cand(Kv, Dc, den)
    invX = G.make_inv_cand(Kv, Dc, x)
    iDen = G.cert_inv(Kv, Dc, den, invDen)
    iX = G.cert_inv(Kv, Dc, x, invX)
    if iDen is None or iX is None:
        return None, None
    mu2 = TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, TK.tk_neg(x), TK.tk_add(one, y3)), iDen)
    mu3 = TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, y, TK.tk_add(one, x3)), iDen)
    S = TK.tk_add(TK.tk_add(one, mu2), mu3)
    invS = G.make_inv_cand(Kv, Dc, S)
    iS = G.cert_inv(Kv, Dc, S, invS)
    if iS is None:
        return None, None
    w1 = iS
    w2 = TK.tk_mul(P, Kv, Dc, mu2, iS)
    w3 = TK.tk_mul(P, Kv, Dc, mu3, iS)
    a3a2 = TK.tk_mul(P, Kv, Dc, y, iX)
    if not G.cb_reNeg(C1.to_cb_xy(P, Dc, TK.tk_neg(y))):
        return None, None
    checks = [x, y, A2, A3, TK.tk_sub(one, A2), TK.tk_sub(one, A3), TK.tk_sub(A2, A3), mu2, mu3]
    for item in checks:
        if not G.cb_nz(C1.to_cb_xy(P, Dc, item)):
            return None, None
    bm = dict(sg3=True, a2=x, a3=y, A2=A2, A3=A3, w1=w1, w2=w2, w3=w3, mu2=mu2, mu3=mu3, a3a2=a3a2)
    bc = dict(invDen=invDen, invS=invS, invX=invX)
    return bm, bc
def check_degen4_xy_v6(Kd, Dc, bmD):

    A2_2 = G.tk_sq(Kd, Dc, bmD["A2"])
    A3_2 = G.tk_sq(Kd, Dc, bmD["A3"])
    t0 = TK.tk_mul(P, Kd, Dc, A2_2, A3_2)
    t2 = TK.tk_mul(P, Kd, Dc, bmD["mu2"], A3_2)
    t3 = TK.tk_mul(P, Kd, Dc, bmD["mu3"], A2_2)
    return (G.cb_nz(C1.to_cb_xy(P, Dc, TK.tk_sub(TK.tk_add(t0, t2), t3))) and
            G.cb_nz(C1.to_cb_xy(P, Dc, TK.tk_add(TK.tk_sub(t0, t2), t3))))
def _check_degen9_pair_xy_v6(Kv, Dc, bm, omX, omY, p12h, p13h, p23h):
    one = TK.tk_cst(P, False, 1)
    q12h = G.tk_cube(Kv, Dc, p12h)
    q13h = G.tk_cube(Kv, Dc, p13h)
    q23h = G.tk_cube(Kv, Dc, p23h)
    A2_2 = G.tk_sq(Kv, Dc, bm["A2"])
    A3_2 = G.tk_sq(Kv, Dc, bm["A3"])
    f2 = TK.tk_sub(A2_2, omX)
    f3 = TK.tk_sub(A3_2, omY)
    mul = lambda a, b: TK.tk_mul(P, Kv, Dc, a, b)
    t12 = mul(bm["a3"], q12h)
    t13 = mul(bm["a2"], q13h)
    A32q23 = mul(A3_2, q23h)
    A22q23 = mul(A2_2, q23h)
    n12 = mul(mul(bm["a2"], TK.tk_sub(one, bm["A2"])), q12h)
    n13 = mul(mul(bm["a3"], TK.tk_sub(one, bm["A3"])), q13h)
    n23 = mul(mul(mul(bm["a2"], bm["a3"]), TK.tk_sub(bm["A3"], bm["A2"])), q23h)
    for sg12 in (1, -1):
        for sg13 in (1, -1):
            a12 = t12 if sg12 == 1 else TK.tk_neg(t12)
            a13 = t13 if sg13 == 1 else TK.tk_neg(t13)
            b12 = n12 if sg12 == 1 else TK.tk_neg(n12)
            b13 = n13 if sg13 == 1 else TK.tk_neg(n13)
            ewR = TK.tk_sub(mul(TK.tk_sub(a12, A32q23), f2), mul(TK.tk_sub(a13, A22q23), f3))
            n5R = TK.tk_add(TK.tk_sub(b12, b13), n23)
            if not (G.cb_nz(C1.to_cb_xy(P, Dc, ewR)) or G.cb_nz(C1.to_cb_xy(P, Dc, n5R))):
                return False
    return True
def build_degen9_xy_v6(Kv, Dc, bm, bn):

    one = TK.tk_cst(P, False, 1)
    omgT, omg2T = G.tk_omg(), G.tk_omg2()
    oms = [one, omgT, omg2T]
    om_ns = [mp.mpc(1), W1C, W1C * W1C]
    omA2 = TK.tk_sub(one, bm["A2"])
    omA3 = TK.tk_sub(one, bm["A3"])
    dA = TK.tk_sub(bm["A2"], bm["A3"])
    A2n, A3n = bn["A2"], bn["A3"]

    inv1mA2 = G.make_inv_cand(Kv, Dc, omA2)
    inv1mA3 = G.make_inv_cand(Kv, Dc, omA3)
    invA2mA3 = G.make_inv_cand(Kv, Dc, dA)
    p12_0 = G.cert_inv(Kv, Dc, omA2, inv1mA2)
    p13_0 = G.cert_inv(Kv, Dc, omA3, inv1mA3)
    iDA = G.cert_inv(Kv, Dc, dA, invA2mA3)
    if None in (p12_0, p13_0, iDA):
        return None

    r12_1 = TK.tk_mul(P, Kv, Dc, omA2, TK.tk_sub(omgT, bm["A2"]))
    r12_2 = TK.tk_mul(P, Kv, Dc, omA2, TK.tk_sub(omg2T, bm["A2"]))
    r13_1 = TK.tk_mul(P, Kv, Dc, omA3, TK.tk_sub(omgT, bm["A3"]))
    r13_2 = TK.tk_mul(P, Kv, Dc, omA3, TK.tk_sub(omg2T, bm["A3"]))
    c12_1 = G.make_rsqrt_cand(Kv, r12_1, 1 / mp.sqrt((1 - A2n) * (om_ns[1] - A2n)))
    c12_2 = G.make_rsqrt_cand(Kv, r12_2, 1 / mp.sqrt((1 - A2n) * (om_ns[2] - A2n)))
    c13_1 = G.make_rsqrt_cand(Kv, r13_1, 1 / mp.sqrt((1 - A3n) * (om_ns[1] - A3n)))
    c13_2 = G.make_rsqrt_cand(Kv, r13_2, 1 / mp.sqrt((1 - A3n) * (om_ns[2] - A3n)))
    p12_1 = G.cert_rsqrt(Kv, Dc, r12_1, c12_1)
    p12_2 = G.cert_rsqrt(Kv, Dc, r12_2, c12_2)
    p13_1 = G.cert_rsqrt(Kv, Dc, r13_1, c13_1)
    p13_2 = G.cert_rsqrt(Kv, Dc, r13_2, c13_2)
    if None in (p12_1, p12_2, p13_1, p13_2):
        return None

    p12s = [p12_0, p12_1, p12_2]
    p13s = [p13_0, p13_1, p13_2]
    tkI = TK.tk_ofPt((0, 0, ONE, 0))
    p23_00 = TK.tk_mul(P, Kv, Dc, tkI, iDA)
    if not _check_degen9_pair_xy_v6(Kv, Dc, bm, one, one, p12_0, p13_0, p23_00):
        return None

    p23_cands = []
    for ix in range(3):
        for iy in range(3):
            if ix == 0 and iy == 0:
                continue
            r23 = TK.tk_mul(P, Kv, Dc, dA, TK.tk_sub(TK.tk_mul(P, Kv, Dc, oms[ix], bm["A3"]),
                                                     TK.tk_mul(P, Kv, Dc, oms[iy], bm["A2"])))
            r23n = (A2n - A3n) * (om_ns[ix] * A3n - om_ns[iy] * A2n)
            c23 = G.make_rsqrt_cand(Kv, r23, 1 / mp.sqrt(r23n))
            p23 = G.cert_rsqrt(Kv, Dc, r23, c23)
            if p23 is None:
                return None
            if not _check_degen9_pair_xy_v6(Kv, Dc, bm, oms[ix], oms[iy], p12s[ix], p13s[iy], p23):
                return None
            p23_cands.append(c23)

    return dict(inv1mA2=inv1mA2, inv1mA3=inv1mA3, invA2mA3=invA2mA3,
                p12h1=c12_1, p12h2=c12_2, p13h1=c13_1, p13h2=c13_2, p23h=p23_cands)
def fmt_d9_xy_v6(dc):
    p23s = "[" + ", ".join(E.fmt_tk_c(t) for t in dc["p23h"]) + "]"
    return (f"Degen9XYV6Cert.mk {E.fmt_tk_c(dc['inv1mA2'])} {E.fmt_tk_c(dc['inv1mA3'])} {E.fmt_tk_c(dc['invA2mA3'])} "
            f"{E.fmt_tk_c(dc['p12h1'])} {E.fmt_tk_c(dc['p12h2'])} {E.fmt_tk_c(dc['p13h1'])} {E.fmt_tk_c(dc['p13h2'])} {p23s}")
def continue_120_roots_xy_v6(c1_from, c2_from, c1_to, c2_to, parent_rts):

    with mp.workdps(60):
        dc1 = c1_to - c1_from
        dc2 = c2_to - c2_from
        if dc1 == 0 and dc2 == 0:
            return parent_rts
        nsteps = 4
        h_eps = mp.mpf("1e-7")
        out = []
        for rt in parent_rts:
            cur = rt
            c1_cur, c2_cur = c1_from, c2_from
            for k in range(1, nsteps + 1):
                c1_nxt = c1_from + (dc1 * k) / nsteps
                c2_nxt = c2_from + (dc2 * k) / nsteps
                step1 = c1_nxt - c1_cur
                step2 = c2_nxt - c2_cur

                bn_cur = C1.base_num_c1("XY", c1_cur, c2_cur)
                bn_eps = C1.base_num_c1("XY", c1_cur + h_eps * step1, c2_cur + h_eps * step2)
                s_c, v_c, u12_c, u13_c, u23_c = cur
                v_e, u12_e, u13_e, u23_e = C1.cont_root_branch("XY", bn_eps, s_c, v_c, u12_c, u13_c, u23_c)
                f_eps = C1.eval_ew_num("XY", bn_eps, s_c, v_e, u12_e, u13_e, u23_e)
                df_ds = C1.eval_ew_deriv_num("XY", bn_cur, s_c, v_c, u12_c, u13_c, u23_c)
                if df_ds != 0:
                    ds_pred = -(f_eps / h_eps) / df_ds
                    cap = mp.mpf("0.15") * (1 + abs(s_c))
                    if abs(ds_pred) > cap:
                        ds_pred = ds_pred * (cap / abs(ds_pred))
                    s_p = s_c + ds_pred
                else:
                    s_p = s_c
                bn_nxt = C1.base_num_c1("XY", c1_nxt, c2_nxt)
                cur = C1.polish_root_c1("XY", bn_nxt, (s_p, v_c, u12_c, u13_c, u23_c), steps=5)
                c1_cur, c2_cur = c1_nxt, c2_nxt
            bn_to = C1.base_num_c1("XY", c1_to, c2_to)
            rp = C1.polish_root_c1("XY", bn_to, cur, steps=5)
            if abs(C1.eval_ew_num("XY", bn_to, *rp)) > mp.mpf("1e-30"):
                return None
            out.append(rp)

        for i in range(120):
            s1, v1 = out[i][0], out[i][1]
            for j in range(i + 1, 120):
                s2, v2 = out[j][0], out[j][1]
                if max(abs(s1 - s2), abs(v1 - v2)) < mp.mpf("1e-18"):
                    return None
        return out
def fit_sC_xy_v6_newton(bm, rt):

    D0 = (0, 0, [])
    sC = TK.tk_ofPt(E.pt_of_mpc(rt[0]))
    v0, u12_0, u13_0, u23_0 = rt[1], rt[2], rt[3], rt[4]
    bm0 = {k: (v if not isinstance(v, tuple) else (v[0], [], 0)) for k, v in bm.items()}
    for deg in (1, 2, 4, K):
        if deg > K:
            deg = K
        bm_d = {k: (v if not isinstance(v, tuple) else (v[0][:deg + 1], [], 0)) for k, v in bm0.items()}
        s_d = (sC[0][:deg + 1], [], 0)
        vC = G.make_cbrt_cand(deg, G.eval_rhoS(deg, D0, bm_d, s_d), v0)
        u12C = G.make_rsqrt_cand(deg, C1.eval_T12_c1xy(deg, D0, bm_d, s_d, vC), u12_0)
        u13C = G.make_rsqrt_cand(deg, C1.eval_T13_c1xy(deg, D0, bm_d, vC), u13_0)
        u23C = G.make_rsqrt_cand(deg, C1.eval_T23_c1xy(deg, D0, bm_d, s_d), u23_0)
        ewC = G.eval_EwClean(deg, D0, bm_d, s_d, vC, u12C, u13C, u23C)
        dEw = C1.eval_EwSlope_c1xy(deg, D0, bm_d, s_d, vC, u12C, u13C, u23C)
        if dEw is None:
            return None
        aInv = G.make_inv_cand(deg, D0, dEw)
        step = TK.tk_mul(P, deg, D0, aInv, ewC)
        sC = (TK.tk_sub(s_d, step)[0], [], 0)
    return sC
def try_certify_c1_xy_v6_box(args):
    c1_f, c2_f, r1_f, r2_f, Kd, parent_info = args
    with mp.workdps(60):
        c1 = mp.mpf(c1_f.numerator) / c1_f.denominator
        c2 = mp.mpf(c2_f.numerator) / c2_f.denominator
        r1 = mp.mpf(r1_f.numerator) / r1_f.denominator
        r2 = mp.mpf(r2_f.numerator) / r2_f.denominator
        x0_pt = E.pt_of_mpf(c1)
        y0_pt = E.pt_of_mpf(c2)
        dx = G.fx(r1); dy = G.fx(r2)
        Dc = (dx, dy, [])
        bn0 = C1.base_num_c1("XY", c1, c2)
        bm, bc = eval_base_c1xy_v6(K, Dc, x0_pt, y0_pt, bn0)
        if bm is None:
            return None, "baseXYv6", None
        bmD = C1.drop_base_c1xy(Kd, Dc, bm)
        if not check_degen4_xy_v6(Kd, Dc, bmD):
            return None, "degen4XYv6", None
        dc = build_degen9_xy_v6(K, Dc, bm, bn0)
        if dc is None:
            return None, "degen9XYv6", None

        c1_fl, c2_fl, r1_fl, r2_fl = float(c1), float(c2), float(r1), float(r2)
        bf_grid = [C1._base_f_c1("XY", c1_fl + gx * r1_fl, c2_fl + gy * r2_fl) for (gx, gy) in C1.GRID_F]
        rts = None
        if parent_info is not None:
            pc1, pc2, prts = parent_info
            rts = continue_120_roots_xy_v6(pc1, pc2, c1, c2, prts)
        if rts is None:
            rts = C1.find_all_120_roots_c1("XY", c1, c2)
        rts_pack = (c1, c2, rts)

        _orig_fit = C1.fit_sC_c1
        def _fast_fit(chart, _c1, _c2, _r1, _r2, rt, _bfg):
            res = fit_sC_xy_v6_newton(bm, rt)
            return res if res is not None else _orig_fit(chart, _c1, _c2, _r1, _r2, rt, _bfg)
        C1.fit_sC_c1 = _fast_fit
        try:
            classes = []
            for idx, rt in enumerate(rts):
                cc, why = C1.build_c1_class_cert("XY", Kd, Dc, bm, bmD, c1, c2, r1, r2, rt, bn0, bf_grid)
                if cc is None:
                    return None, f"cls{idx}_{why}", rts_pack
                classes.append(cc)
        finally:
            C1.fit_sC_c1 = _orig_fit

        for i in range(120):
            b1 = classes[i]["_sBox"]
            v1 = classes[i]["_vB"]
            for j in range(i + 1, 120):
                b2 = classes[j]["_sBox"]
                if not G.cb_nz(C1.to_cb_xy(P, Dc, TK.tk_sub(b1, b2))):
                    v2 = classes[j]["_vB"]
                    if not G.cb_nz(C1.to_cb_xy(P, Dc, TK.tk_sub(v1, v2))):
                        return None, f"svDisj({i},{j})", rts_pack
        for c in classes:
            c.pop("_vB", None); c.pop("_sBox", None)
        return dict(chart="XY", c1=c1_f, c2=c2_f, r1=r1_f, r2=r2_f,
                    x0_pt=x0_pt, y0_pt=y0_pt, dx=dx, dy=dy,
                    bc=bc, dc=dc, classes=classes), "ok", rts_pack
def build_c1_xy_v6_tree(c1_f, c2_f, r1_f, r2_f, Kd, workers, max_rounds=16):
    root = dict(c1=c1_f, c2=c2_f, r1=r1_f, r2=r2_f, leaf=None, split=None, children=None, rts_pack=None)
    pending = [root]
    t_start = time.time()
    for rnd in range(max_rounds):
        if not pending:
            break
        t0 = time.time()
        jobs = [(n["c1"], n["c2"], n["r1"], n["r2"], Kd, n.get("rts_pack")) for n in pending]
        if workers <= 1 or len(jobs) == 1:
            results = [try_certify_c1_xy_v6_box(j) for j in jobs]
        else:
            with concurrent.futures.ProcessPoolExecutor(max_workers=min(workers, len(jobs))) as ex:
                results = list(ex.map(try_certify_c1_xy_v6_box, jobs))
        next_pending = []
        fails = Counter()
        ok_cnt = 0
        for node, (cert, why, rts_pack) in zip(pending, results):
            if cert is not None:
                node["leaf"] = cert
                node["rts_pack"] = None
                ok_cnt += 1
            else:
                fails[why] += 1
                rp = rts_pack if rts_pack is not None else node.get("rts_pack")
                node["rts_pack"] = None
                if node["r1"] >= node["r2"]:
                    hr = node["r1"] / 2
                    nL = dict(c1=node["c1"] - hr, c2=node["c2"], r1=hr, r2=node["r2"], leaf=None, split=None, children=None, rts_pack=rp)
                    nR = dict(c1=node["c1"] + hr, c2=node["c2"], r1=hr, r2=node["r2"], leaf=None, split=None, children=None, rts_pack=rp)
                    node["split"] = "x"; node["children"] = (nL, nR)
                else:
                    hr = node["r2"] / 2
                    nL = dict(c1=node["c1"], c2=node["c2"] - hr, r1=node["r1"], r2=hr, leaf=None, split=None, children=None, rts_pack=rp)
                    nR = dict(c1=node["c1"], c2=node["c2"] + hr, r1=node["r1"], r2=hr, leaf=None, split=None, children=None, rts_pack=rp)
                    node["split"] = "y"; node["children"] = (nL, nR)
                next_pending.extend([nL, nR])
        print(f"[C1-XYv6 rnd={rnd}] tried={len(pending)} ok={ok_cnt} fail={len(pending)-ok_cnt} fails={dict(fails.most_common(6))} ({time.time()-t0:.1f}s)", flush=True)
        pending = next_pending
    if pending:
        raise RuntimeError(f"Case 1 XY v6 did not finish in {max_rounds} rounds: {len(pending)} pending")
    print(f"[C1-XYv6 TREE OK] total {time.time()-t_start:.1f}s", flush=True)
    return root
