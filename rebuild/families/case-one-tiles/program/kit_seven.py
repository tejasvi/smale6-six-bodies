import kit_first as C1
from collections import Counter
import common as E
import quantities as G
import kit_six as XY6
import math
import mpmath as mp
import time

TK = G.TK
P = G.P
K = G.K
ONE = G.ONE
W1C = G.W1C
SQRT3_HALF = G.SQRT3_HALF
def _pt_int(re_i, im_i):
    return (re_i if re_i >= 0 else 0, -re_i if re_i < 0 else 0,
            im_i if im_i >= 0 else 0, -im_i if im_i < 0 else 0)
def eval_PolyHolderRed_xy(Kv, Dc, bm, s, v, u12, u13, u23):
    c9 = TK.tk_cst(P, False, 9); c24 = TK.tk_cst(P, False, 24)
    n3 = G.eval_N3h(Kv, Dc, bm, s, v)
    n5 = G.eval_N5h(Kv, Dc, bm, s, v, u12, u13, u23)
    n3c = G.tk_conj(n3)
    Rh = G.tk_normSq(Kv, Dc, n3)
    Qh = G.tk_re(TK.tk_mul(P, Kv, Dc, n5, n3c))
    Sh = G.tk_normSq(Kv, Dc, n5)
    uM = TK.tk_add(TK.tk_add(TK.tk_mul(P, Kv, Dc, bm["w1"], bm["w2"]),
                             TK.tk_mul(P, Kv, Dc, bm["w1"], bm["w3"])),
                   TK.tk_mul(P, Kv, Dc, bm["w2"], bm["w3"]))
    E3r = C1.eval_E3dRed_xy(Kv, Dc, bm, s, v, u12, u13, u23)
    w3Q = TK.tk_mul(P, Kv, Dc, bm["w3"], Qh)
    w32S = TK.tk_mul(P, Kv, Dc, G.tk_sq(Kv, Dc, bm["w3"]), Sh)
    lhs = TK.tk_mul(P, Kv, Dc, G.tk_re(E3r), TK.tk_add(Rh, TK.tk_mul(P, Kv, Dc, c9, w3Q)))
    rhs = G.tk_cube(Kv, Dc, TK.tk_add(TK.tk_add(TK.tk_mul(P, Kv, Dc, uM, Rh),
                                                TK.tk_mul(P, Kv, Dc, c9, w3Q)),
                                      TK.tk_mul(P, Kv, Dc, c24, w32S)))
    return TK.tk_sub(lhs, rhs)
def eval_HoldLargeS_xy(Kv, Dc, bm, s, v, u12, u13, u23):
    ic = G.make_inv_cand(Kv, Dc, s)
    r = G.cert_inv(Kv, Dc, s, ic)
    if r is None:
        return None, None
    mul = lambda a, b: TK.tk_mul(P, Kv, Dc, a, b)
    one = TK.tk_cst(P, False, 1)
    r2 = G.tk_sq(Kv, Dc, r)
    q = mul(v, r); q2 = G.tk_sq(Kv, Dc, q); q3 = G.tk_cube(Kv, Dc, q)
    u12r = mul(s, u12); u13r = mul(s, u13); u23r = mul(s, u23)
    u12r3 = G.tk_cube(Kv, Dc, u12r); u13r3 = G.tk_cube(Kv, Dc, u13r); u23r3 = G.tk_cube(Kv, Dc, u23r)
    a2_3 = G.tk_cube(Kv, Dc, bm["a2"]); a3_3 = G.tk_cube(Kv, Dc, bm["a3"])
    n3r = mul(TK.tk_neg(bm["A2"]), TK.tk_sub(q3, one))
    t12 = mul(mul(q3, a2_3), u12r3)
    t13 = mul(mul(q3, a3_3), G.tk_cube(Kv, Dc, u13))
    t23 = mul(mul(a2_3, a3_3), G.tk_cube(Kv, Dc, u23))
    n5r = TK.tk_add(TK.tk_add(mul(mul(bm["A2"], bm["A3"]), TK.tk_sub(t12, t13)),
                              mul(bm["A2"], TK.tk_sub(t13, t23))),
                    mul(bm["A3"], TK.tk_sub(t23, t12)))
    term1 = mul(TK.tk_neg(mul(bm["A3"], TK.tk_sub(one, bm["A2"]))), mul(a2_3, u12r3))
    term2 = mul(mul(bm["A2"], TK.tk_sub(one, bm["A3"])), mul(a3_3, u13r3))
    term3 = mul(TK.tk_sub(bm["A3"], bm["A2"]), mul(mul(a2_3, a3_3), u23r3))
    z1 = mul(bm["w3"], TK.tk_add(TK.tk_add(term1, term2), term3))
    c1r = TK.tk_add(TK.tk_add(mul(bm["w1"], r2), mul(bm["w2"], mul(q2, r2))), mul(bm["w3"], q2))
    n3rc = G.tk_conj(n3r)
    e3r = mul(G.tk_cube(Kv, Dc, c1r), mul(G.tk_sq(Kv, Dc, z1), G.tk_sq(Kv, Dc, n3rc)))
    Rh = G.tk_normSq(Kv, Dc, n3r)
    Qh = G.tk_re(mul(n5r, n3rc))
    Sh = G.tk_normSq(Kv, Dc, n5r)
    uM = TK.tk_add(TK.tk_add(mul(bm["w1"], bm["w2"]), mul(bm["w1"], bm["w3"])), mul(bm["w2"], bm["w3"]))
    w3Q = mul(bm["w3"], Qh); w32S = mul(G.tk_sq(Kv, Dc, bm["w3"]), Sh)
    lhs = mul(G.tk_re(e3r), TK.tk_add(Rh, mul(TK.tk_cst(P, False, 9), w3Q)))
    rhs = G.tk_cube(Kv, Dc, TK.tk_add(TK.tk_add(mul(uM, Rh), mul(TK.tk_cst(P, False, 9), w3Q)),
                                      mul(TK.tk_cst(P, False, 24), w32S)))
    return TK.tk_sub(lhs, rhs), ic
def pick_sign_kill_v7(Kd, Dc, bmD, sD, vD, u12s, u13s, u23s, n53s, realOK=False):
    if realOK and G.cb_nz(C1.to_cb_xy(P, Dc, C1.eval_SpotNum_xy(Kd, Dc, bmD, sD, vD, u12s, u13s, u23s))):
        return ("base", ("realUnique",))
    if G.cb_imNz(TK.tk_toCB(P, Dc, n53s)):
        return ("base", ("std", ("imNzN5N3",)))
    if G.cb_reNeg(TK.tk_toCB(P, Dc, n53s)):
        return ("base", ("std", ("reNegN5N3",)))
    if G.cb_notNonnegReal(C1.to_cb_xy(P, Dc, C1.eval_E3dRed_xy(Kd, Dc, bmD, sD, vD, u12s, u13s, u23s))):
        return ("base", ("k2_e3dRed",))
    if G.cb_reNeg(C1.to_cb_xy(P, Dc, eval_PolyHolderRed_xy(Kd, Dc, bmD, sD, vD, u12s, u13s, u23s))):
        return ("k4_holderRed",)
    hl, ic = eval_HoldLargeS_xy(Kd, Dc, bmD, sD, vD, u12s, u13s, u23s)
    if hl is not None and G.cb_reNeg(C1.to_cb_xy(P, Dc, hl)):
        return ("k4_holderLargeS", ic)
    if G.cb_reNeg(TK.tk_toCB(P, Dc, G.eval_PolyHolderDF(Kd, Dc, bmD, sD, vD, u12s, u13s, u23s))):
        return ("base", ("std", ("k4_holder",)))
    M_tm = G.eval_J5MatDF(Kd, Dc, bmD, sD, vD, u12s, u13s, u23s)
    Q_tk = C1.make_poly_Q_from_M(Kd, Dc, M_tm)
    if Q_tk is None:
        Q_tk, _ = E.make_poly_Q_compact(Kd, Dc, bmD, sD, vD, u12s, u13s, u23s)
    if Q_tk is not None:
        return ("base", ("std", ("k3_j5df", Q_tk)))
    return None
def pick_branch_kill_v7(Kd, Dc, bmD, sD, vD, u12D, u13D, u23D, n3c):
    if G.cb_nz(C1.to_cb_xy(P, Dc, G.eval_EwClean(Kd, Dc, bmD, sD, vD, u12D, u13D, u23D))):
        return ("ewNz",)
    n5 = G.eval_N5h(Kd, Dc, bmD, sD, vD, u12D, u13D, u23D)
    n53 = TK.tk_mul(P, Kd, Dc, n5, n3c)
    if G.cb_imNz(C1.to_cb_xy(P, Dc, n53)):
        return ("imNz",)
    invVC = G.make_inv_cand(Kd, Dc, vD)
    iv = G.cert_inv(Kd, Dc, vD, invVC)
    if iv is not None and C1.cb_im_neg(C1.to_cb_xy(P, Dc, TK.tk_mul(P, Kd, Dc, sD, iv))):
        k_im = ("base", ("imNegSV", invVC))
        return ("signs", k_im, k_im)
    kp = pick_sign_kill_v7(Kd, Dc, bmD, sD, vD, u12D, u13D, u23D, n53, realOK=False)
    kn = pick_sign_kill_v7(Kd, Dc, bmD, sD, vD, TK.tk_neg(u12D), TK.tk_neg(u13D), TK.tk_neg(u23D), TK.tk_neg(n53), realOK=False)
    if kp is not None and kn is not None:
        return ("signs", kp, kn)
    return None
def build_class_cert_v7(Kd, Dc, bm, bmD, c1, c2, r1, r2, rt, bn0, bf_grid):
    s0, v0, u12_0, u13_0, u23_0 = rt
    is_real_rt = (abs(s0.imag) < mp.mpf("1e-10") and abs(v0.imag) < mp.mpf("1e-10") and
                  abs(u12_0.imag) < mp.mpf("1e-10") and abs(u13_0.imag) < mp.mpf("1e-10") and abs(u23_0.imag) < mp.mpf("1e-10"))
    sC = XY6.fit_sC_xy_v6_newton(bm, rt)
    if sC is None:
        sC = C1.fit_sC_c1("XY", c1, c2, r1, r2, rt, bf_grid)
    if is_real_rt:
        sC = C1.tk_re_only(sC)
    ev_rho = lambda Kv, s: G.eval_rhoS(Kv, Dc, bm if Kv == K else bmD, s)
    ev_T12 = lambda Kv, s, v: C1.eval_T12_c1xy(Kv, Dc, bm if Kv == K else bmD, s, v)
    ev_T13 = lambda Kv, v: C1.eval_T13_c1xy(Kv, Dc, bm if Kv == K else bmD, v)
    ev_T23 = lambda Kv, s: C1.eval_T23_c1xy(Kv, Dc, bm if Kv == K else bmD, s)
    ev_Ew = lambda Kv, s, v, a, b, c: G.eval_EwClean(Kv, Dc, bm if Kv == K else bmD, s, v, a, b, c)
    ev_Sl = lambda Kv, s, v, a, b, c: C1.eval_EwSlope_c1xy(Kv, Dc, bm if Kv == K else bmD, s, v, a, b, c)

    vCand = G.make_cbrt_cand(K, ev_rho(K, sC), v0)
    if is_real_rt: vCand = C1.tk_re_only(vCand)
    vC = G.cert_cbrt(K, Dc, ev_rho(K, sC), vCand)
    if vC is None: return None, "vC"
    u12Cand = G.make_rsqrt_cand(K, ev_T12(K, sC, vC), u12_0)
    u13Cand = G.make_rsqrt_cand(K, ev_T13(K, vC), u13_0)
    u23Cand = G.make_rsqrt_cand(K, ev_T23(K, sC), u23_0)
    if is_real_rt:
        u12Cand = C1.tk_re_only(u12Cand); u13Cand = C1.tk_re_only(u13Cand); u23Cand = C1.tk_re_only(u23Cand)
    u12C = G.cert_rsqrt(K, Dc, ev_T12(K, sC, vC), u12Cand)
    u13C = G.cert_rsqrt(K, Dc, ev_T13(K, vC), u13Cand)
    u23C = G.cert_rsqrt(K, Dc, ev_T23(K, sC), u23Cand)
    if None in (u12C, u13C, u23C): return None, "uC"
    ewC = ev_Ew(K, sC, vC, u12C, u13C, u23C)
    dEw_c = ev_Sl(K, sC, vC, u12C, u13C, u23C)
    if dEw_c is None: return None, "dEw_c"
    aInv_full = G.make_inv_cand(K, Dc, dEw_c)
    aInv = (aInv_full[0][:Kd + 1], [], 0)
    aEw_tr = G.cb_up(TK.tk_toCB(P, Dc, TK.tk_mul(P, K, Dc, aInv, ewC)))
    aEw_fl = G.cb_up(TK.tk_toCB(P, Dc, TK.tk_mul(P, K, Dc, aInv_full, ewC)))
    if aEw_tr > 2 * aEw_fl + 1000: aInv = aInv_full; aEw = aEw_fl
    else: aEw = aEw_tr
    aD = G.drop_order(Kd, Dc, aInv)
    chosen = None
    for mult in (2, 4, 8, 20, 60):
        radS = max(aEw * mult + 100, G.fx(mp.mpf("1e-28")))
        sBox = (sC[0], [], radS)
        vB = G.cert_cbrt(K, Dc, ev_rho(K, sBox), vCand)
        if vB is None: continue
        u12B = G.cert_rsqrt(K, Dc, ev_T12(K, sBox, vB), u12Cand)
        u13B = G.cert_rsqrt(K, Dc, ev_T13(K, vB), u13Cand)
        u23B = G.cert_rsqrt(K, Dc, ev_T23(K, sBox), u23Cand)
        if None in (u12B, u13B, u23B): continue
        sD = G.drop_order(Kd, Dc, sBox); vD = G.drop_order(Kd, Dc, vB)
        u12D = G.drop_order(Kd, Dc, u12B); u13D = G.drop_order(Kd, Dc, u13B); u23D = G.drop_order(Kd, Dc, u23B)
        dEwB = ev_Sl(Kd, sD, vD, u12D, u13D, u23D)
        if dEwB is None: continue
        kLip = G.cb_up(TK.tk_toCB(P, Dc, TK.tk_sub(TK.tk_cst(P, False, 1), TK.tk_mul(P, Kd, Dc, aD, dEwB))))
        if kLip < ONE and aEw + G.cdivP(P, kLip * radS) <= radS:
            chosen = (radS, sBox, vB, sD, vD, u12D, u13D, u23D)
            break
    if chosen is None: return None, "kraw"
    radS, sBox, vB, sD, vD, u12D, u13D, u23D = chosen
    if not G.cb_nz(C1.to_cb_xy(P, Dc, vD)): return None, "okNzV"
    n3 = G.eval_N3h(Kd, Dc, bmD, sD, vD)
    n3c = G.tk_conj(n3)
    n5 = G.eval_N5h(Kd, Dc, bmD, sD, vD, u12D, u13D, u23D)
    n5n3c = TK.tk_mul(P, Kd, Dc, n5, n3c)
    realOK = (C1.tk_all_real(sC) and C1.tk_all_real(vCand) and
              C1.tk_all_real(u12Cand) and C1.tk_all_real(u13Cand) and C1.tk_all_real(u23Cand))
    invVC = G.make_inv_cand(Kd, Dc, vD)
    iv = G.cert_inv(Kd, Dc, vD, invVC)
    if iv is not None and C1.cb_im_neg(C1.to_cb_xy(P, Dc, TK.tk_mul(P, Kd, Dc, sD, iv))):
        kp = ("base", ("imNegSV", invVC)); kn = kp
    else:
        kp = pick_sign_kill_v7(Kd, Dc, bmD, sD, vD, u12D, u13D, u23D, n5n3c, realOK=realOK)
        kn = pick_sign_kill_v7(Kd, Dc, bmD, sD, vD, TK.tk_neg(u12D), TK.tk_neg(u13D), TK.tk_neg(u23D), TK.tk_neg(n5n3c), realOK=realOK)
        if kp is None or kn is None: return None, "kill_main"
    o11_pm = pick_branch_kill_v7(Kd, Dc, bmD, sD, vD, u12D, TK.tk_neg(u13D), u23D, n3c)
    o11_mp = pick_branch_kill_v7(Kd, Dc, bmD, sD, vD, TK.tk_neg(u12D), u13D, u23D, n3c)
    o11_mm = pick_branch_kill_v7(Kd, Dc, bmD, sD, vD, TK.tk_neg(u12D), TK.tk_neg(u13D), u23D, n3c)
    if None in (o11_pm, o11_mp, o11_mm): return None, "o11_m0"
    return dict(
        sC=sC, radS=radS, aInv=aInv, vCand=vCand, u12Cand=u12Cand, u13Cand=u13Cand, u23Cand=u23Cand,
        killPlus=kp, killMinus=kn, o11_pm=o11_pm, o11_mp=o11_mp, o11_mm=o11_mm,
        _sBox=sBox, _vB=vB, _sD=sD, _vD=vD, _u12D=u12D, _u13D=u13D, _u23D=u23D,
    ), "ok"
def check_s0_quad_v7(Kd, Dc, bmD, good_map, ov_list):
    if len(ov_list) != 4: return False
    ov_set = set(ov_list)
    for idx, c in good_map.items():
        if idx in ov_set: continue
        if not G.cb_nz(C1.to_cb_xy(P, Dc, c["_sBox"])): return False
    x4 = G.tk_sq(Kd, Dc, bmD["A2"]); y4 = G.tk_sq(Kd, Dc, bmD["A3"])
    for idx in ov_list:
        c = good_map[idx]
        sD, vD, u12D, u23D = c["_sD"], c["_vD"], c["_u12D"], c["_u23D"]
        x4s2 = TK.tk_mul(P, Kd, Dc, x4, G.tk_sq(Kd, Dc, sD))
        v2 = G.tk_sq(Kd, Dc, vD)
        if not G.cb_nz(C1.to_cb_xy(P, Dc, TK.tk_sub(x4s2, v2))): return False
        if not G.cb_nz(C1.to_cb_xy(P, Dc, TK.tk_sub(y4, x4s2))): return False
        yvu12 = TK.tk_mul(P, Kd, Dc, TK.tk_mul(P, Kd, Dc, bmD["a3"], vD), G.tk_cube(Kd, Dc, u12D))
        u23_3 = G.tk_cube(Kd, Dc, u23D)
        if not G.cb_nz(C1.to_cb_xy(P, Dc, TK.tk_sub(yvu12, u23_3))): return False
        if not G.cb_nz(C1.to_cb_xy(P, Dc, TK.tk_add(yvu12, u23_3))): return False
    for a in range(4):
        ca = good_map[ov_list[a]]
        for b in range(a + 1, 4):
            cb = good_map[ov_list[b]]
            d12 = TK.tk_sub(TK.tk_mul(P, Kd, Dc, ca["_u12D"], cb["_u23D"]), TK.tk_mul(P, Kd, Dc, cb["_u12D"], ca["_u23D"]))
            d13 = TK.tk_sub(TK.tk_mul(P, Kd, Dc, ca["_u13D"], cb["_u23D"]), TK.tk_mul(P, Kd, Dc, cb["_u13D"], ca["_u23D"]))
            if not (G.cb_nz(C1.to_cb_xy(P, Dc, d12)) or G.cb_nz(C1.to_cb_xy(P, Dc, d13))):
                return False
    return True
def build_fold2_cert_v7(Kd, Dc, bmD, good_list, bad_rts, bn0, max_sleaves=64):

    a34 = G.tk_sq(Kd, Dc, G.tk_sq(Kd, Dc, bmD["A3"]))
    m32 = G.tk_sq(Kd, Dc, bmD["mu3"])
    if not G.cb_nz(C1.to_cb_xy(P, Dc, TK.tk_sub(a34, m32))):
        return None, "f2_A34"
    sumSK = TK.tk_cst(P, False, 0); sumI = TK.tk_cst(P, False, 0)
    invAncs = []
    for _, c in good_list:
        zK = c["_sBox"]
        zD = G.drop_order(Kd, Dc, zK)
        ic = G.make_inv_cand(Kd, Dc, zD)
        iz = G.cert_inv(Kd, Dc, zD, ic)
        if iz is None: return None, "f2_invAnc"
        invAncs.append(ic)
        sumSK = TK.tk_add(sumSK, zK)
        sumI = TK.tk_add(sumI, iz)
    S = TK.tk_neg(G.drop_order(Kd, Dc, sumSK))
    I = TK.tk_neg(sumI)
    invI_cand = G.make_inv_cand(Kd, Dc, I)
    invI = G.cert_inv(Kd, Dc, I, invI_cand)
    if invI is None: return None, "f2_invI"
    P_tk = TK.tk_mul(P, Kd, Dc, S, invI)
    half = TK.tk_ofPt((1 << (P - 1), 0, 0, 0))
    sMid = TK.tk_mul(P, Kd, Dc, half, S)
    if sMid[1]: return None, "f2_sMidLs"
    disc = TK.tk_sub(G.tk_sq(Kd, Dc, sMid), P_tk)
    up_d = G.cb_up(C1.to_cb_xy(P, Dc, disc))
    target = up_d << P
    radCl = 1 if target == 0 else math.isqrt(target)
    while radCl * radCl < target: radCl += 1
    radCl += 4
    if radCl > ONE: return None, f"f2_radBig"

    sNoE = (sMid[0], [], 0); baseE = sMid[2]
    s0_n = sum(r[0] for r in bad_rts) / 2
    v0_n = bad_rts[0][1]; u23_0n = bad_rts[0][4]
    A2n, A3n = bn0["A2"], bn0["A3"]
    omgT, omg2T = G.tk_omg(), G.tk_omg2()
    budget = [0]

    def try_leaf(cx, cy, hx, hy):
        rSub = math.isqrt(hx * hx + hy * hy) + 1
        s_off = TK.tk_add(sNoE, TK.tk_ofPt(_pt_int(cx, cy)))
        sD = (s_off[0], [], rSub + baseE)
        s_num = s0_n + mp.mpc(cx, cy) / mp.mpf(ONE)
        rho_num = -(bn0["mu2"] * A2n * s_num**3 + bn0["mu3"] * A3n)
        v_raw = rho_num ** (mp.mpf(1) / 3)
        v_sub = min([v_raw * (W1C ** k) for k in range(3)], key=lambda z: abs(z - v0_n))
        vCand = G.make_cbrt_cand(Kd, G.eval_rhoS(Kd, Dc, bmD, sD), v_sub)
        vD = G.cert_cbrt(Kd, Dc, G.eval_rhoS(Kd, Dc, bmD, sD), vCand)
        if vD is None: return None
        u23_sub = 1 / mp.sqrt((A2n - A3n) * (A3n - A2n * s_num**2))
        if abs(-u23_sub - u23_0n) < abs(u23_sub - u23_0n): u23_sub = -u23_sub
        u23Cand = G.make_rsqrt_cand(Kd, C1.eval_T23_c1xy(Kd, Dc, bmD, sD), u23_sub)
        u23D = G.cert_rsqrt(Kd, Dc, C1.eval_T23_c1xy(Kd, Dc, bmD, sD), u23Cand)
        if u23D is None: return None
        sheets = []
        for m_idx, (omT, omC) in ((0, (TK.tk_cst(P, False, 1), mp.mpc(1))), (1, (omgT, W1C)), (2, (omg2T, W1C * W1C))):
            vm = vD if m_idx == 0 else TK.tk_mul(P, Kd, Dc, omT, vD)
            vm_n = omC * v_sub
            c12 = G.make_rsqrt_cand(Kd, C1.eval_T12_c1xy(Kd, Dc, bmD, sD, vm), 1 / mp.sqrt(-(1 - A2n) * (A2n * s_num**2 - vm_n**2)))
            c13 = G.make_rsqrt_cand(Kd, C1.eval_T13_c1xy(Kd, Dc, bmD, vm), 1 / mp.sqrt(-(1 - A3n) * (A3n - vm_n**2)))
            a12 = G.cert_rsqrt(Kd, Dc, C1.eval_T12_c1xy(Kd, Dc, bmD, sD, vm), c12)
            a13 = G.cert_rsqrt(Kd, Dc, C1.eval_T13_c1xy(Kd, Dc, bmD, vm), c13)
            if a12 is None or a13 is None: return None
            n3c = G.tk_conj(G.eval_N3h(Kd, Dc, bmD, sD, vm))
            kpp = pick_branch_kill_v7(Kd, Dc, bmD, sD, vm, a12, a13, u23D, n3c)
            kpm = pick_branch_kill_v7(Kd, Dc, bmD, sD, vm, a12, TK.tk_neg(a13), u23D, n3c)
            kmp = pick_branch_kill_v7(Kd, Dc, bmD, sD, vm, TK.tk_neg(a12), a13, u23D, n3c)
            kmm = pick_branch_kill_v7(Kd, Dc, bmD, sD, vm, TK.tk_neg(a12), TK.tk_neg(a13), u23D, n3c)
            if None in (kpp, kpm, kmp, kmm): return None
            sheets.append((c12, c13, kpp, kpm, kmp, kmm))
        return dict(vCand=vCand, u23Cand=u23Cand, sheets=sheets)

    def solve_s(cx, cy, hx, hy, depth=0):
        dx_m = max(0, abs(cx) - hx); dy_m = max(0, abs(cy) - hy)
        if dx_m * dx_m + dy_m * dy_m > radCl * radCl:
            return ("pruneOutside",)
        if budget[0] >= max_sleaves: return None
        lf = try_leaf(cx, cy, hx, hy)
        if lf is not None:
            budget[0] += 1
            return ("leaf", lf)
        if depth >= 8: return None
        if hx >= hy:
            h2 = (hx + 1) // 2
            l = solve_s(cx - h2, cy, h2, hy, depth + 1)
            if l is None: return None
            r = solve_s(cx + h2, cy, h2, hy, depth + 1)
            if r is None: return None
            return ("splitRe", l, r)
        else:
            h2 = (hy + 1) // 2
            l = solve_s(cx, cy - h2, hx, h2, depth + 1)
            if l is None: return None
            r = solve_s(cx, cy + h2, hx, h2, depth + 1)
            if r is None: return None
            return ("splitIm", l, r)

    stree = solve_s(0, 0, radCl, radCl)
    if stree is None: return None, "f2_sCap"
    return dict(invAncs=invAncs, invI=invI_cand, radCl=radCl, stree=stree, n_sleaves=budget[0]), "ok"
def try_certify_c1_xy_v7_box(args):
    c1_f, c2_f, r1_f, r2_f, Kd, parent_info = args
    with mp.workdps(60):
        c1 = mp.mpf(c1_f.numerator) / c1_f.denominator
        c2 = mp.mpf(c2_f.numerator) / c2_f.denominator
        r1 = mp.mpf(r1_f.numerator) / r1_f.denominator
        r2 = mp.mpf(r2_f.numerator) / r2_f.denominator
        x0_pt = E.pt_of_mpf(c1); y0_pt = E.pt_of_mpf(c2)
        dx = G.fx(r1); dy = G.fx(r2); Dc = (dx, dy, [])
        bn0 = C1.base_num_c1("XY", c1, c2)
        bm, bc = XY6.eval_base_c1xy_v6(K, Dc, x0_pt, y0_pt, bn0)
        if bm is None: return None, "baseXYv7", None
        bmD = C1.drop_base_c1xy(Kd, Dc, bm)
        if not XY6.check_degen4_xy_v6(Kd, Dc, bmD): return None, "degen4", None
        dc = XY6.build_degen9_xy_v6(K, Dc, bm, bn0)
        if dc is None: return None, "degen9", None
        bf_grid = [C1._base_f_c1("XY", float(c1) + gx * float(r1), float(c2) + gy * float(r2)) for (gx, gy) in C1.GRID_F]
        rts = None
        if parent_info is not None:
            rts = XY6.continue_120_roots_xy_v6(parent_info[0], parent_info[1], c1, c2, parent_info[2])
        if rts is None:
            for d_off in ((0, 0), ("1e-5", "1.3e-5"), ("-1.7e-5", "2.1e-5")):
                try:
                    if d_off == (0, 0):
                        rts = C1.find_all_120_roots_c1("XY", c1, c2)
                    else:
                        c1b = c1 + mp.mpf(d_off[0]); c2b = c2 + mp.mpf(d_off[1])
                        rts_nb = C1.find_all_120_roots_c1("XY", c1b, c2b)
                        rts = XY6.continue_120_roots_xy_v6(c1b, c2b, c1, c2, rts_nb)
                    if rts is not None: break
                except Exception:
                    rts = None
            if rts is None: return None, "root_fail", None
        rp = (c1, c2, rts)
        good_map = {}; bad = []
        for idx, rt in enumerate(rts):
            cc, why = build_class_cert_v7(Kd, Dc, bm, bmD, c1, c2, r1, r2, rt, bn0, bf_grid)
            if cc is None:
                bad.append((idx, why))
                if len(bad) > 2:
                    return None, f"cls{bad[0][0]}_{bad[0][1]}(>2)", rp
            else:
                good_map[idx] = cc
        good_items = sorted(good_map.items())
        ov_pairs = []
        for a in range(len(good_items)):
            ia, ca = good_items[a]
            b1, v1 = ca["_sBox"], ca["_vB"]
            for b in range(a + 1, len(good_items)):
                ib, cb = good_items[b]
                if not G.cb_nz(C1.to_cb_xy(P, Dc, TK.tk_sub(b1, cb["_sBox"]))):
                    if not G.cb_nz(C1.to_cb_xy(P, Dc, TK.tk_sub(v1, cb["_vB"]))):
                        ov_pairs.append((ia, ib))
        ov_set = sorted({i for pr in ov_pairs for i in pr})
        def strip_cls(c):
            return {k: v for k, v in c.items() if not k.startswith("_")}
        if not bad:
            if not ov_set:
                return dict(kind="S120", c1=c1_f, c2=c2_f, r1=r1_f, r2=r2_f, x0_pt=x0_pt, y0_pt=y0_pt,
                            dx=dx, dy=dy, bc=bc, dc=dc, classes=[strip_cls(c) for _, c in good_items]), "ok_S120", rp
            if len(ov_set) == 4 and check_s0_quad_v7(Kd, Dc, bmD, good_map, ov_set):
                q_list = [strip_cls(good_map[i]) for i in ov_set]
                o_list = [strip_cls(c) for i, c in good_items if i not in ov_set]
                return dict(kind="S120Q", c1=c1_f, c2=c2_f, r1=r1_f, r2=r2_f, x0_pt=x0_pt, y0_pt=y0_pt,
                            dx=dx, dy=dy, bc=bc, dc=dc, quad=q_list, other=o_list), "ok_S120Q", rp
            if len(ov_set) == 2:
                g118 = [(i, c) for (i, c) in good_items if i not in ov_set]
                fc, why = build_fold2_cert_v7(Kd, Dc, bmD, g118, [rts[i] for i in ov_set], bn0)
                if fc is not None:
                    return dict(kind="F2", c1=c1_f, c2=c2_f, r1=r1_f, r2=r2_f, x0_pt=x0_pt, y0_pt=y0_pt,
                                dx=dx, dy=dy, bc=bc, dc=dc, classes=[strip_cls(c) for _, c in g118], fc=fc), "ok_F2", rp
                return None, why, rp
            return None, f"svOv({len(ov_set)})", rp
        if len(bad) == 1 and not ov_set:
            b_idx = bad[0][0]
            sb = rts[b_idx][0]
            near_j = min((i for i, _ in good_items), key=lambda i: abs(rts[i][0] - sb))
            g118 = [(i, c) for (i, c) in good_items if i != near_j]
            fc, why = build_fold2_cert_v7(Kd, Dc, bmD, g118, [rts[b_idx], rts[near_j]], bn0)
            if fc is not None:
                return dict(kind="F2", c1=c1_f, c2=c2_f, r1=r1_f, r2=r2_f, x0_pt=x0_pt, y0_pt=y0_pt,
                            dx=dx, dy=dy, bc=bc, dc=dc, classes=[strip_cls(c) for _, c in g118], fc=fc), "ok_F2", rp
            return None, why, rp
        if len(bad) == 2 and not ov_set:
            fc, why = build_fold2_cert_v7(Kd, Dc, bmD, good_items, [rts[i] for i, _ in bad], bn0)
            if fc is not None:
                return dict(kind="F2", c1=c1_f, c2=c2_f, r1=r1_f, r2=r2_f, x0_pt=x0_pt, y0_pt=y0_pt,
                            dx=dx, dy=dy, bc=bc, dc=dc, classes=[strip_cls(c) for _, c in good_items], fc=fc), "ok_F2", rp
            return None, why, rp
        return None, f"bad={len(bad)},ov={len(ov_set)}", rp
def fmt_sign_kill_v7(sk):
    tag = sk[0]
    if tag == "base":
        return f"(C1SignKillV7.base {C1.fmt_c1_sk('XY', sk[1])})"
    if tag == "k4_holderRed":
        return "C1SignKillV7.k4_holderRed"
    if tag == "k4_holderLargeS":
        return f"(C1SignKillV7.k4_holderLargeS {E.fmt_tk_c(sk[1])})"
    raise ValueError(sk)
def fmt_branch_kill_v7(bk):
    tag = bk[0]
    if tag == "ewNz": return "BranchKillV7.ewNz"
    if tag == "imNz": return "BranchKillV7.imNz"
    if tag == "signs": return f"(BranchKillV7.signs {fmt_sign_kill_v7(bk[1])} {fmt_sign_kill_v7(bk[2])})"
    raise ValueError(bk)
def fmt_cls_v7(c):
    return (f"C1ClassCertV7.mk {E.fmt_tk_c(c['sC'])} {c['radS']} {E.fmt_tk_c(c['aInv'])} "
            f"{E.fmt_tk_c(c['vCand'])} {E.fmt_tk_c(c['u12Cand'])} {E.fmt_tk_c(c['u13Cand'])} {E.fmt_tk_c(c['u23Cand'])} "
            f"{fmt_sign_kill_v7(c['killPlus'])} {fmt_sign_kill_v7(c['killMinus'])} "
            f"{fmt_branch_kill_v7(c['o11_pm'])} {fmt_branch_kill_v7(c['o11_mp'])} {fmt_branch_kill_v7(c['o11_mm'])}")
def fmt_sbox_leaf_v7(lf):
    sh = lf["sheets"]
    parts = [E.fmt_tk_c(lf["vCand"]), E.fmt_tk_c(lf["u23Cand"])]
    for (c12, c13, kpp, kpm, kmp, kmm) in sh:
        parts.extend([E.fmt_tk_c(c12), E.fmt_tk_c(c13),
                      fmt_branch_kill_v7(kpp), fmt_branch_kill_v7(kpm),
                      fmt_branch_kill_v7(kmp), fmt_branch_kill_v7(kmm)])
    return "(SBoxLeafV7.mk " + " ".join(parts) + ")"
def fmt_sbox_tree_v7(tr, leaf_defs):
    tag = tr[0]
    if tag == "pruneOutside": return "SBoxTreeV7.pruneOutside"
    if tag == "leaf":
        lid = len(leaf_defs)
        leaf_defs.append(f"noncomputable def slf{lid} : SBoxLeafV7 := {fmt_sbox_leaf_v7(tr[1])}")
        return f"(SBoxTreeV7.leaf slf{lid})"
    if tag == "splitRe":
        return f"(SBoxTreeV7.splitRe {fmt_sbox_tree_v7(tr[1], leaf_defs)} {fmt_sbox_tree_v7(tr[2], leaf_defs)})"
    if tag == "splitIm":
        return f"(SBoxTreeV7.splitIm {fmt_sbox_tree_v7(tr[1], leaf_defs)} {fmt_sbox_tree_v7(tr[2], leaf_defs)})"
    raise ValueError(tag)
def build_c1_xy_v7_tree(c1_f, c2_f, r1_f, r2_f, Kd, workers, max_rounds=12):
    root = dict(c1=c1_f, c2=c2_f, r1=r1_f, r2=r2_f, leaf=None, split=None, children=None, rts_pack=None)
    pending = [root]
    t_start = time.time()
    kinds = Counter()
    for rnd in range(max_rounds):
        if not pending: break
        t0 = time.time()
        jobs = [(n["c1"], n["c2"], n["r1"], n["r2"], Kd, n.get("rts_pack")) for n in pending]
        if workers <= 1 or len(jobs) == 1:
            results = [try_certify_c1_xy_v7_box(j) for j in jobs]
        else:
            with concurrent.futures.ProcessPoolExecutor(max_workers=min(workers, len(jobs))) as ex:
                results = list(ex.map(try_certify_c1_xy_v7_box, jobs))
        next_pending = []; fails = Counter(); ok_cnt = 0
        for node, (cert, why, rp) in zip(pending, results):
            if cert is not None:
                node["leaf"] = cert; node["rts_pack"] = None; ok_cnt += 1; kinds[cert["kind"]] += 1
            else:
                fails[why] += 1
                rp2 = rp if rp is not None else node.get("rts_pack")
                node["rts_pack"] = None
                if node["r1"] >= node["r2"]:
                    hr = node["r1"] / 2
                    nL = dict(c1=node["c1"] - hr, c2=node["c2"], r1=hr, r2=node["r2"], leaf=None, split=None, children=None, rts_pack=rp2)
                    nR = dict(c1=node["c1"] + hr, c2=node["c2"], r1=hr, r2=node["r2"], leaf=None, split=None, children=None, rts_pack=rp2)
                    node["split"] = "x"; node["children"] = (nL, nR)
                else:
                    hr = node["r2"] / 2
                    nL = dict(c1=node["c1"], c2=node["c2"] - hr, r1=node["r1"], r2=hr, leaf=None, split=None, children=None, rts_pack=rp2)
                    nR = dict(c1=node["c1"], c2=node["c2"] + hr, r1=node["r1"], r2=hr, leaf=None, split=None, children=None, rts_pack=rp2)
                    node["split"] = "y"; node["children"] = (nL, nR)
                next_pending.extend([nL, nR])
        print(f"[C1-XYv7 rnd={rnd}] tried={len(pending)} ok={ok_cnt} fail={len(pending)-ok_cnt} kinds={dict(kinds)} fails={dict(fails.most_common(4))} ({time.time()-t0:.1f}s)", flush=True)
        pending = next_pending
    if pending:
        raise RuntimeError(f"Case 1 XY v7 did not finish in {max_rounds} rounds: {len(pending)} pending")
    print(f"[C1-XYv7 TREE OK] kinds={dict(kinds)} total {time.time()-t_start:.1f}s", flush=True)
    return root
