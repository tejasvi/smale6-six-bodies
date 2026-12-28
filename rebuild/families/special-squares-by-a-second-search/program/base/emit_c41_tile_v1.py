#!/usr/bin/env python3
"""program text"""
import argparse, cmath, fractions, json, math, os, sys, time
from collections import Counter
import mpmath as mp

pass
import gen_c41_canary as G
TK = G.TK

# Default production parameters: P = 128, K = 6, Kd = 3
G.Kd = 3
W1_F = complex(-0.5, math.sqrt(3.0) / 2.0)

# ---------------------------------------------------------------------------
# 1. Exact Universal Root Finder (BOTH PP 108 and PM 120!)
# ---------------------------------------------------------------------------
def main_homog_val(A2, A3, mu2, mu3, s, v):
    """Exact homogenized `main_s` valid for BOTH PP (`A2=a2^2, A3=a3^2`) and PM (`A2=a2^2, A3=-a3^2`)!"""
    s2 = s * s; v2 = v * v
    k1s = (A2 * s2 - v2) ** 3 * (A3 ** 3 * mu3 ** 2 * (1 - A2) ** 3)
    k2s = (A3 - v2) ** 3 * (A2 ** 3 * mu2 ** 2 * (1 - A3))
    k3s = (A3 - A2 * s2) ** 3 * (A2 - A3)
    E1s = ((1 - A3) * mu2) * (A3 * A3 - A2 * A2 * s2)
    E2s = ((-(1 - A3) * mu2 * A2 * A2) * v2 +
           (A3 * A2 * (1 + mu2 + mu3)) * (v2 - A3 * A3)) - \
          (A3 * (1 - A3) * A2) * (A3 + mu3 * v2)
    E3s = (mu2 * mu3 * A3 * (A2 - A3) * (A3 - 1)) * (A2 * A2 * s2 - v2)
    Tb = (k1s * k3s) * ((mu2 * A2) ** 2 * (E2s * E2s))
    Ta = (k1s * k2s) * (E1s * E1s)
    Tc = (A3 * A3) * ((k2s * k3s) * (E3s * E3s))
    return (v2 * v2) * (Tb * Tb) - (2 * (s2 * v2)) * (Tb * (Ta + v2 * Tc)) + (s2 * s2) * ((Ta - v2 * Tc) ** 2)


def _polyroots_at_bn(bn, use_tv=False):
    """Run high-precision FFT + polyroots at `bn` across multiple radii; returns list of complex roots."""
    sg3 = bn["sg3"]
    exp_n = 120 if sg3 else 108
    with mp.workdps(240):
        if use_tv:
            bn_hp = G.base_tv_num(mp.mpf(bn["t"]), mp.mpf(bn["v"]), sg3)
        else:
            bn_hp = G.base_uv_num(mp.mpf(bn["u"]), mp.mpf(bn["v"]), sg3)
        mu2, mu3, a2, a3, A2, A3 = bn_hp["mu2"], bn_hp["mu3"], bn_hp["a2"], bn_hp["a3"], bn_hp["A2"], bn_hp["A3"]
        w1 = mp.exp(2j * mp.pi / 3)
        Nfft = 128
        last_err = None
        for R_str in ("1.0", "0.83", "1.17", "0.67"):
            R = mp.mpf(R_str)
            vals = []; pts = []
            for k in range(Nfft):
                sk = R * mp.exp(2j * mp.pi * k / Nfft)
                pts.append(sk)
                rho = -(mu2 * A2 * sk ** 3 + mu3 * A3)
                v0 = mp.cbrt(rho)
                nv = (main_homog_val(A2, A3, mu2, mu3, sk, v0) *
                      main_homog_val(A2, A3, mu2, mu3, sk, w1 * v0) *
                      main_homog_val(A2, A3, mu2, mu3, sk, w1 * w1 * v0))
                vals.append(nv)
            coeffs = []
            for j in range(121):
                acc = mp.mpc(0)
                for k in range(Nfft):
                    acc += vals[k] * (pts[k] ** (-j))
                coeffs.append(acc / Nfft)
            p_desc = list(reversed(coeffs))
            if not sg3:
                r0 = a3 / a2
                for step in range(12):
                    q = [p_desc[0]]
                    for c in p_desc[1:]:
                        q.append(c + q[-1] * r0)
                    rem = q.pop()
                    assert abs(rem) < mp.mpf("1e-80") * max(abs(x) for x in p_desc), f"PP12 div step {step} rem={abs(rem)}"
                    p_desc = q
            assert len(p_desc) == exp_n + 1
            try:
                return mp.polyroots(p_desc, maxsteps=2500, extraprec=180)
            except mp.libmp.libhyper.NoConvergence as e:
                last_err = e
                continue
        raise last_err


def find_all_roots_universal(bn, use_tv=False):
    """Find all 108 (PP) or 120 (PM) Pfaffian roots at center `bn` to 55-digit accuracy (with shifted-center fallback)."""
    sg3 = bn["sg3"]
    exp_n = 120 if sg3 else 108
    sg3s = -1 if sg3 else 1
    try:
        raw_roots = _polyroots_at_bn(bn, use_tv=use_tv)
    except Exception:
        # Shifted-center fallback: move slightly away from any exact double root / cluster, then continue back!
        x0 = mp.mpf(bn["t"] if use_tv else bn["u"])
        y0 = mp.mpf(bn["v"])
        bn_sh = base_mode_num(x0 + mp.mpf("1.3e-5"), y0 - mp.mpf("1.7e-5"), sg3, use_tv)
        sh_roots = find_all_roots_universal(bn_sh, use_tv=use_tv)
        return refine_roots_cont(x0 + mp.mpf("1.3e-5"), y0 - mp.mpf("1.7e-5"), x0, y0, sg3, use_tv, sh_roots)

    out = []
    for sr in raw_roots:
        s = mp.mpc(sr)
        rho = -(bn["mu2"] * bn["A2"] * s ** 3 + bn["mu3"] * bn["A3"])
        vbase = mp.cbrt(rho)
        best = None
        for m in range(3):
            vm = vbase * (G.W1C ** m)
            T12 = (1 - bn["A2"]) * (bn["A2"] * s * s - vm * vm)
            T13 = sg3s * (1 - bn["A3"]) * (bn["A3"] - vm * vm)
            T23 = sg3s * (bn["A2"] - bn["A3"]) * (bn["A3"] - bn["A2"] * s * s)
            r12, r13, r23 = 1 / mp.sqrt(T12), 1 / mp.sqrt(T13), 1 / mp.sqrt(T23)
            for e12 in (1, -1):
                for e13 in (1, -1):
                    ew, dew, u12, u13, u23 = G.eval_num(
                        s, vm, bn["mu2"], bn["mu3"], bn["a2"], bn["a3"], bn["A2"], bn["A3"], sg3,
                        e12 * r12, e13 * r13, r23)
                    cand = (abs(ew), s, vm, u12, u13, u23)
                    if best is None or cand[0] < best[0]:
                        best = cand
        _, s, v, u12, u13, u23 = best
        for _ in range(15):
            u_ = mp.cbrt(-(bn["mu2"] * bn["A2"] * s ** 3 + bn["mu3"] * bn["A3"]))
            v = min([u_ * G.W1C ** k for k in range(3)], key=lambda z: abs(z - v))
            ew, dew, u12, u13, u23 = G.eval_num(
                s, v, bn["mu2"], bn["mu3"], bn["a2"], bn["a3"], bn["A2"], bn["A3"], sg3, u12, u13, u23)
            s -= ew / dew
            if abs(ew / dew) < 1e-60:
                break
        assert abs(ew) < 1e-48, f"root failed EwClean refine: {abs(ew)}"
        out.append((s, v, u12, u13, u23))
    assert len(out) == exp_n
    return out


# ---------------------------------------------------------------------------
# 2. Fast Complex128 Grid Continuation + Exact Operations Mirroring TreeOps
# ---------------------------------------------------------------------------
def base_mode_num(x, y, sg3, use_tv):
    return G.base_tv_num(x, y, sg3) if use_tv else G.base_uv_num(x, y, sg3)


def base_mode_f(x, y, sg3, use_tv):
    u = (x ** 3 if sg3 else -(x ** 3)) if use_tv else x
    v = y
    a2 = complex(u, v); A2 = a2 * a2
    R2 = u * u + v * v
    N1 = R2 * R2 - u; N2 = R2 * (1.0 - u * R2)
    Qf = 1.0 - 2.0 * u * R2 + cpow(R2, 3.0)
    if use_tv:
        N3 = x * cpow(v * v * Qf * Qf, 1.0 / 3.0)
    else:
        s = -1.0 if sg3 else 1.0
        N3 = cpow(-s * u * v * v * Qf * Qf, 1.0 / 3.0)
    mu2 = N2 / N1; mu3 = N3 / N1
    A3 = -(1.0 + mu2 * A2) / mu3
    a3 = -mu3 * a2 / (a2 + mu2)
    return (mu2, mu3, a2, a3, A2, A3, sg3)


def eval_f(s, v, mu2, mu3, a2, a3, A2, A3, sg3, u12p, u13p, u23p):
    sg3s = -1.0 if sg3 else 1.0
    T12 = (1.0 - A2) * (A2 * s * s - v * v)
    T13 = sg3s * (1.0 - A3) * (A3 - v * v)
    T23 = sg3s * (A2 - A3) * (A3 - A2 * s * s)
    r12 = 1.0 / cmath.sqrt(T12); u12 = r12 if abs(r12 - u12p) <= abs(-r12 - u12p) else -r12
    r13 = 1.0 / cmath.sqrt(T13); u13 = r13 if abs(r13 - u13p) <= abs(-r13 - u13p) else -r13
    r23 = 1.0 / cmath.sqrt(T23); u23 = r23 if abs(r23 - u23p) <= abs(-r23 - u23p) else -r23
    v2, v3 = v * v, v * v * v
    s2, s3 = s * s, s * s * s
    a2_4, a3_4 = A2 * A2, A3 * A3
    a2_3, a3_3 = a2 * a2 * a2, a3 * a3 * a3
    p1 = v3 * u12 ** 3 - a3_3 * u23 ** 3
    q1 = a2_4 * s2 - v2
    p2 = v3 * u13 ** 3 - s3 * a2_3 * u23 ** 3
    q2 = a3_4 - v2
    Ew = a3 * s * p1 * q1 - a2 * p2 * q2
    dv = -(mu2 * A2 * s2) / v2
    dT12 = (1.0 - A2) * (2.0 * A2 * s - 2.0 * v * dv)
    dT13 = sg3s * (1.0 - A3) * (-2.0 * v * dv)
    dT23 = sg3s * (A2 - A3) * (-2.0 * A2 * s)
    du12 = -0.5 * u12 * dT12 / T12
    du13 = -0.5 * u13 * dT13 / T13
    du23 = -0.5 * u23 * dT23 / T23
    dp1 = 3.0 * v2 * dv * u12 ** 3 + 3.0 * v3 * u12 * u12 * du12 - 3.0 * a3_3 * u23 * u23 * du23
    dq1 = 2.0 * a2_4 * s - 2.0 * v * dv
    dp2 = 3.0 * v2 * dv * u13 ** 3 + 3.0 * v3 * u13 * u13 * du13 - 3.0 * s2 * a2_3 * u23 ** 3 - 3.0 * s3 * a2_3 * u23 * u23 * du23
    dq2 = -2.0 * v * dv
    dEw = a3 * (p1 * q1 + s * dp1 * q1 + s * p1 * dq1) - a2 * (dp2 * q2 + p2 * dq2)
    return Ew, dEw, u12, u13, u23


def fit_sC_fast(hc, rt, GB_f, polish_bn_fn=None):
    s0, v0, u12_0, u13_0, u23_0 = (complex(rt[i]) for i in range(5))
    per = [None] * len(G.GRID); per[0] = (s0, v0, u12_0, u13_0, u23_0)
    for gi in range(1, len(G.GRID)):
        gu, gv = G.GRID[gi]
        jn = min(range(gi), key=lambda j: (G.GRID[j][0] - gu) ** 2 + (G.GRID[j][1] - gv) ** 2)
        sc, vc_, u12c, u13c, u23c = per[jn]; bg = GB_f[gi]
        for _ in range(12):
            rho = -(bg[0] * bg[4] * sc ** 3 + bg[1] * bg[5])
            u_ = cpow(rho, 1.0 / 3.0)
            vc_ = min([u_ * W1_F ** k for k in range(3)], key=lambda z: abs(z - vc_))
            Ew, dEw, u12c, u13c, u23c = eval_f(sc, vc_, *bg, u12c, u13c, u23c)
            step = Ew / dEw
            sc -= step
            if abs(step) < 1e-14:
                break
        per[gi] = (sc, vc_, u12c, u13c, u23c)
    if polish_bn_fn is not None and float(hc) < 2.0 ** (-10):
        with mp.workdps(30):
            vals = []
            for gi in range(len(G.GRID)):
                gu, gv = G.GRID[gi]
                bg = polish_bn_fn(gu, gv)
                sc, vc_, u12c, u13c, u23c = (mp.mpc(x) for x in per[gi])
                for _ in range(2):
                    u_ = mp.cbrt(-(bg["mu2"] * bg["A2"] * sc ** 3 + bg["mu3"] * bg["A3"]))
                    vc_ = min([u_ * G.W1C ** k for k in range(3)], key=lambda z: abs(z - vc_))
                    Ew, dEw, u12c, u13c, u23c = G.eval_num(
                        sc, vc_, bg["mu2"], bg["mu3"], bg["a2"], bg["a3"], bg["A2"], bg["A3"], bg["sg3"],
                        u12c, u13c, u23c)
                    sc -= Ew / dEw
                vals.append(sc)
            sC_fit = G.fit_tk(vals, hc)
            # At small h <= 2^-13, Vandermonde division by h^5..h^6 amplifies 30-digit roundoff by 10^19!
            # Truncating sC to degree 3 (h <= 2^-13) or degree 2 (h <= 2^-17) cuts ewC.e by 300,000x!
            if float(hc) <= 2.0 ** (-17):
                return (sC_fit[0][:3], [], 0)
            if float(hc) <= 2.0 ** (-13):
                return (sC_fit[0][:4], [], 0)
            return sC_fit
    return G.fit_tk([mp.mpc(q[0]) for q in per], hc)


def pt_of_mpc(z):
    re = G.fx(mp.re(z)); im = G.fx(mp.im(z))
    return (re if re >= 0 else 0, -re if re < 0 else 0, im if im >= 0 else 0, -im if im < 0 else 0)


def pt_of_mpf(x):
    fx = G.fx(x)
    return (fx, 0, 0, 0) if fx >= 0 else (0, -fx, 0, 0)


def pt_sub(a, b):
    rp = a[0] + b[1]; rq = a[1] + b[0]
    ip = a[2] + b[3]; iq = a[3] + b[2]
    return (max(0, rp - rq), max(0, rq - rp), max(0, ip - iq), max(0, iq - ip))


def cb_grow(b, r):
    return (b[0], b[1], b[2], b[3], b[4] + r)


def cb_sub(a, b):
    # Exact mirror of TTR41CX.T1.CB.sub (CB.add a (CB.neg b))
    rp = a[0] + b[1]; rq = a[1] + b[0]
    ip = a[2] + b[3]; iq = a[3] + b[2]
    return (max(0, rp - rq), max(0, rq - rp), max(0, ip - iq), max(0, iq - ip), a[4] + b[4])


def cb_disjoint_lean(b1, b2):
    return G.cb_nz(cb_sub(b1, b2))


def tk_pow_lean(K_ord, D, x, n):
    if n == 0: return TK.tk_cst(G.P, False, 1)
    if n == 1: return x
    return TK.tk_mul(G.P, K_ord, D, tk_pow_lean(K_ord, D, x, n - 1), x)


def eval_hval_lean(K_ord, D, d, row, xT, yT):
    if not row: return ([], [], 0)
    if d == 0: return TK.tk_ofPt(row[0])
    return TK.tk_add(
        TK.tk_mul(G.P, K_ord, D, TK.tk_ofPt(row[0]), tk_pow_lean(K_ord, D, xT, d)),
        TK.tk_mul(G.P, K_ord, D, yT, eval_hval_lean(K_ord, D, d - 1, row[1:], xT, yT)))


def eval_gval_lean(K_ord, D, d, co, xT, yT):
    if not co: return ([], [], 0)
    return TK.tk_add(eval_hval_lean(K_ord, D, d, co[0], xT, yT), eval_gval_lean(K_ord, D, d + 1, co[1:], xT, yT))


def shift_poly_lean(K_ord, D, sC, sx, sy):
    xT = TK.tk_add(TK.tk_ofPt(sx), G.tk_varX())
    yT = TK.tk_add(TK.tk_ofPt(sy), G.tk_varY())
    return eval_gval_lean(K_ord, D, 0, sC[0], xT, yT)


def check_class_vs_anc_lean(Dc, u0_pt, v0_pt, cc, anc):
    # anc = (u0_pt, v0_pt, sC, radS, cb)
    cb_c = cb_grow(TK.tk_toCB(G.P, Dc, cc["sC"]), cc["radS"])
    if cb_disjoint_lean(cb_c, anc[4]):
        return True, "fast_cb"
    sh = shift_poly_lean(G.K, Dc, anc[2], pt_sub(u0_pt, anc[0]), pt_sub(v0_pt, anc[1]))
    s1 = (sh[0], [], 0); r1 = anc[3] + sh[2]
    s2 = cc["sC"]; r2 = cc["radS"]
    sep = G.distInf(TK.cen(s1), TK.cen(s2)) - TK.cbRad(G.P, Dc, TK.tk_sub(s1, s2))
    return (r1 + r2 < sep), "exact_shift"


def check_outside_R2N1_lean(use_tv, sg3, u0_pt, v0_pt, D):
    xT = TK.tk_add(TK.tk_ofPt(u0_pt), G.tk_varX())
    vT = TK.tk_add(TK.tk_ofPt(v0_pt), G.tk_varY())
    if use_tv:
        t3 = G.tk_cube(G.K, D, xT)
        uT = t3 if sg3 else TK.tk_neg(t3)
    else:
        uT = xT
    R2T = TK.tk_add(G.tk_sq(G.K, D, uT), G.tk_sq(G.K, D, vT))
    N1T = TK.tk_sub(G.tk_sq(G.K, D, R2T), uT)
    one = TK.tk_cst(G.P, False, 1)
    return G.cb_rePos(TK.tk_toCB(G.P, D, TK.tk_sub(R2T, one))) or G.cb_reNeg(TK.tk_toCB(G.P, D, N1T))


def check_outside_A3gtA2_lean(D, bm):
    nA3 = TK.tk_mul(G.P, G.K, D, bm["A3"], G.tk_conj(bm["A3"]))
    nA2 = TK.tk_mul(G.P, G.K, D, bm["A2"], G.tk_conj(bm["A2"]))
    return G.cb_rePos(TK.tk_toCB(G.P, D, TK.tk_sub(nA3, nA2)))


def make_poly_Q_compact(K_ord, D, bm, sBox, vB, u12B, u13B, u23B):
    """Try compact degree-3 `Q` first (2.8x smaller & faster!), fall back to full degree `K`."""
    M_tk = G.eval_J5MatDF(K_ord, D, bm, sBox, vB, u12B, u13B, u23B)
    if M_tk is None:
        return None, 999.0
    # Compute full-degree Q via gen_c41_canary helper, then try truncating Q to deg 2, 3, 4, K!
    Q_full, nrm_full = G.make_poly_Q_and_check_K3(K_ord, D, bm, sBox, vB, u12B, u13B, u23B)
    if Q_full is None:
        return None, nrm_full
    for deg_try in (2, 3, 4):
        Q_tr = [[(Q_full[i][j][0][:deg_try + 1], [], 0) for j in range(5)] for i in range(5)]
        # Verify exact Lean checkK3_J5DF on Q_tr!
        ok = True; worst = 0.0
        one = TK.tk_cst(G.P, False, 1)
        for i in range(5):
            rsum = 0
            for j in range(5):
                acc = ([], [], 0)
                for k in range(5):
                    acc = TK.tk_add(acc, TK.tk_mul(G.P, K_ord, D, Q_tr[i][k], M_tk[k][j]))
                diff = TK.tk_sub(one, acc) if i == j else TK.tk_neg(acc)
                rsum += G.cb_up(TK.tk_toCB(G.P, D, diff))
            worst = max(worst, rsum / float(G.ONE))
            if not (rsum < G.ONE):
                ok = False; break
        if ok:
            return Q_tr, worst
    return Q_full, nrm_full


def eval_PolyHolderRed(K_ord, D, bm, s, v, u12, u13, u23):
    """Exact mirror of `C41PfaffHoldRedOps.evalPolyHolderRed` (`Rh^3`-cancelled Holder, O(1) at N3 -> 0!)."""
    n3h = G.eval_N3h(K_ord, D, bm, s, v)
    n5h = G.eval_N5h(K_ord, D, bm, s, v, u12, u13, u23)
    Rh = G.tk_normSq(K_ord, D, n3h)
    Sh = G.tk_normSq(K_ord, D, n5h)
    Qh = G.tk_re(TK.tk_mul(G.P, K_ord, D, n5h, G.tk_conj(n3h)))
    e3re = G.tk_re(G.eval_E3dDF(K_ord, D, bm, s, v, u12, u13, u23))
    sNorm12 = G.tk_sq(K_ord, D, G.tk_cube(K_ord, D, G.tk_normSq(K_ord, D, s)))
    uM = TK.tk_add(TK.tk_add(TK.tk_mul(G.P, K_ord, D, bm["w1"], bm["w2"]),
                             TK.tk_mul(G.P, K_ord, D, bm["w1"], bm["w3"])),
                   TK.tk_mul(G.P, K_ord, D, bm["w2"], bm["w3"]))
    c9 = TK.tk_cst(G.P, False, 9)
    c24 = TK.tk_cst(G.P, False, 24)
    w3Q = TK.tk_mul(G.P, K_ord, D, bm["w3"], Qh)
    w32S = TK.tk_mul(G.P, K_ord, D, G.tk_sq(K_ord, D, bm["w3"]), Sh)
    lhs = TK.tk_mul(G.P, K_ord, D, e3re, TK.tk_add(Rh, TK.tk_mul(G.P, K_ord, D, c9, w3Q)))
    rhsBase = TK.tk_add(TK.tk_add(TK.tk_mul(G.P, K_ord, D, uM, Rh), TK.tk_mul(G.P, K_ord, D, c9, w3Q)),
                        TK.tk_mul(G.P, K_ord, D, c24, w32S))
    return TK.tk_sub(lhs, TK.tk_mul(G.P, K_ord, D, sNorm12, G.tk_cube(K_ord, D, rhsBase)))


def kill_branch_ew_or_im(Kd, D, bmD, sD, vD, a, b, u23D, n3cD):
    """Exact mirror of `C41PfaffHoldRedOps.killBranchEwOrIm`."""
    if G.cb_nz(TK.tk_toCB(G.P, D, G.eval_EwClean(Kd, D, bmD, sD, vD, a, b, u23D))):
        return True
    n5 = G.eval_N5h(Kd, D, bmD, sD, vD, a, b, u23D)
    return G.cb_imNz(TK.tk_toCB(G.P, D, TK.tk_mul(G.P, Kd, D, n5, n3cD)))


def check_pole_dom(D, domT, tT, restT):
    """Exact mirror of `C41PfaffHoldRedOps.checkPoleDom`."""
    loD2 = G.cb_lo2(TK.tk_toCB(G.P, D, domT))
    upT = G.cb_up(TK.tk_toCB(G.P, D, tT))
    upR = G.cb_up(TK.tk_toCB(G.P, D, restT))
    return (upT * upT * upT * upR * upR) < (loD2 << (3 * G.P))


def build_other_v_branch(Kd, D, bmD, sD, vm, u23D, b0, s0, vm_n):
    """Exact mirror of `C41PfaffHoldRedOps.checkOtherVBranch`: tries standard `Ew||Im`, then `dom12`, then `dom13`."""
    sg3s = -1 if bmD["sg3"] else 1
    T12m = G.eval_T12(Kd, D, bmD, sD, vm)
    T13m = G.eval_T13(Kd, D, bmD, vm)
    t12_n = (1 - b0["A2"]) * (b0["A2"] * s0 ** 2 - vm_n ** 2)
    t13_n = sg3s * (1 - b0["A3"]) * (b0["A3"] - vm_n ** 2)
    c12m = r12m = c13m = r13m = None
    if abs(t12_n) > 1e-30:
        c12m = G.make_rsqrt_cand(Kd, T12m, 1 / mp.sqrt(t12_n))
        r12m = G.cert_rsqrt(Kd, D, T12m, c12m)
    if abs(t13_n) > 1e-30:
        c13m = G.make_rsqrt_cand(Kd, T13m, 1 / mp.sqrt(t13_n))
        r13m = G.cert_rsqrt(Kd, D, T13m, c13m)
    # 1. Standard certRsqrt + Ew||Im
    if r12m is not None and r13m is not None:
        n3c = G.tk_conj(G.eval_N3h(Kd, D, bmD, sD, vm))
        ok = True
        for a in (r12m, TK.tk_neg(r12m)):
            for b in (r13m, TK.tk_neg(r13m)):
                if not kill_branch_ew_or_im(Kd, D, bmD, sD, vm, a, b, u23D, n3c):
                    ok = False; break
            if not ok: break
        if ok:
            return c12m, c13m
    # 2. Try dom12 (T12 -> 0 pole dominance, only needs r13m!)
    if r13m is not None:
        s2 = G.tk_sq(Kd, D, sD); s3 = G.tk_cube(Kd, D, sD)
        v2 = G.tk_sq(Kd, D, vm); v3 = G.tk_cube(Kd, D, vm)
        a2_3 = G.tk_cube(Kd, D, bmD["a2"]); a3_3 = G.tk_cube(Kd, D, bmD["a3"])
        a2_4 = G.tk_sq(Kd, D, bmD["A2"]); a3_4 = G.tk_sq(Kd, D, bmD["A3"])
        q1 = TK.tk_sub(TK.tk_mul(G.P, Kd, D, a2_4, s2), v2)
        q2 = TK.tk_sub(a3_4, v2)
        u23_3 = G.tk_cube(Kd, D, u23D)
        dom12 = TK.tk_mul(G.P, Kd, D, TK.tk_mul(G.P, Kd, D, TK.tk_mul(G.P, Kd, D, bmD["a3"], sD), v3), q1)
        termA = TK.tk_mul(G.P, Kd, D, TK.tk_mul(G.P, Kd, D, TK.tk_mul(G.P, Kd, D, bmD["a3"], sD), TK.tk_mul(G.P, Kd, D, a3_3, u23_3)), q1)
        s3a23u23 = TK.tk_mul(G.P, Kd, D, TK.tk_mul(G.P, Kd, D, s3, a2_3), u23_3)
        v3b3 = TK.tk_mul(G.P, Kd, D, v3, G.tk_cube(Kd, D, r13m))
        restP = TK.tk_add(termA, TK.tk_mul(G.P, Kd, D, TK.tk_mul(G.P, Kd, D, bmD["a2"], TK.tk_sub(v3b3, s3a23u23)), q2))
        restM = TK.tk_add(termA, TK.tk_mul(G.P, Kd, D, TK.tk_mul(G.P, Kd, D, bmD["a2"], TK.tk_sub(TK.tk_neg(v3b3), s3a23u23)), q2))
        if check_pole_dom(D, dom12, T12m, restP) and check_pole_dom(D, dom12, T12m, restM):
            return ([], [], 0), c13m
    # 3. Try dom13 (T13 -> 0 pole dominance, only needs r12m!)
    if r12m is not None and c12m[0]:
        s2 = G.tk_sq(Kd, D, sD); s3 = G.tk_cube(Kd, D, sD)
        v2 = G.tk_sq(Kd, D, vm); v3 = G.tk_cube(Kd, D, vm)
        a2_3 = G.tk_cube(Kd, D, bmD["a2"]); a3_3 = G.tk_cube(Kd, D, bmD["a3"])
        a2_4 = G.tk_sq(Kd, D, bmD["A2"]); a3_4 = G.tk_sq(Kd, D, bmD["A3"])
        q1 = TK.tk_sub(TK.tk_mul(G.P, Kd, D, a2_4, s2), v2)
        q2 = TK.tk_sub(a3_4, v2)
        u23_3 = G.tk_cube(Kd, D, u23D)
        dom13 = TK.tk_mul(G.P, Kd, D, TK.tk_mul(G.P, Kd, D, bmD["a2"], v3), q2)
        termB = TK.tk_mul(G.P, Kd, D, TK.tk_mul(G.P, Kd, D, bmD["a2"], TK.tk_mul(G.P, Kd, D, TK.tk_mul(G.P, Kd, D, s3, a2_3), u23_3)), q2)
        a33u23 = TK.tk_mul(G.P, Kd, D, a3_3, u23_3)
        v3a3 = TK.tk_mul(G.P, Kd, D, v3, G.tk_cube(Kd, D, r12m))
        restP = TK.tk_add(TK.tk_mul(G.P, Kd, D, TK.tk_mul(G.P, Kd, D, TK.tk_mul(G.P, Kd, D, bmD["a3"], sD), TK.tk_sub(v3a3, a33u23)), q1), termB)
        restM = TK.tk_add(TK.tk_mul(G.P, Kd, D, TK.tk_mul(G.P, Kd, D, TK.tk_mul(G.P, Kd, D, bmD["a3"], sD), TK.tk_sub(TK.tk_neg(v3a3), a33u23)), q1), termB)
        if check_pole_dom(D, dom13, T13m, restP) and check_pole_dom(D, dom13, T13m, restM):
            return c12m, ([], [], 0)
    return None


def fit_sC_hq(hc, rt, polish_bn_fn):
    """High-precision (55-digit, full degree-6) Taylor model fallback for tight corners / equilateral / close pairs."""
    s0, v0, u12_0, u13_0, u23_0 = rt
    with mp.workdps(55):
        per = [None] * len(G.GRID)
        per[0] = (mp.mpc(s0), mp.mpc(v0), mp.mpc(u12_0), mp.mpc(u13_0), mp.mpc(u23_0))
        for gi in range(1, len(G.GRID)):
            gu, gv = G.GRID[gi]
            jn = min(range(gi), key=lambda j: (G.GRID[j][0] - gu) ** 2 + (G.GRID[j][1] - gv) ** 2)
            sc, vc_, u12c, u13c, u23c = per[jn]
            bg = polish_bn_fn(gu, gv)
            for _ in range(6):
                u_ = mp.cbrt(-(bg["mu2"] * bg["A2"] * sc ** 3 + bg["mu3"] * bg["A3"]))
                vc_ = min([u_ * G.W1C ** k for k in range(3)], key=lambda z: abs(z - vc_))
                Ew, dEw, u12c, u13c, u23c = G.eval_num(
                    sc, vc_, bg["mu2"], bg["mu3"], bg["a2"], bg["a3"], bg["A2"], bg["A3"], bg["sg3"],
                    u12c, u13c, u23c)
                if abs(dEw) > mp.mpf("1e-50"):
                    step = Ew / dEw
                    sc -= step
                    if abs(step) < mp.mpf("1e-48"):
                        break
            per[gi] = (sc, vc_, u12c, u13c, u23c)
        return G.fit_tk([q[0] for q in per], hc)


def build_class_cert_prod(Dc, bmc, bmDc, hc, rt, GB_f, b0, polish_bn_fn=None, cap_rad=True, sC_override=None):
    """Exact mirror of `checkClassLeafRed` (NoNZ + `evalPolyHolderRed` + `checkOther11OrIm` with `dom12`/`dom13`)."""
    s0, v0, u12_0, u13_0, u23_0 = rt
    sC = sC_override if sC_override is not None else fit_sC_fast(hc, rt, GB_f, polish_bn_fn=polish_bn_fn)
    def _fail(why):
        if sC_override is None and polish_bn_fn is not None and float(hc) <= 2.0 ** (-10) and (
            why in ("vC", "uC", "dEw_c", "kraw") or why.startswith("kill(")
        ):
            try:
                sC_hq = fit_sC_hq(hc, rt, polish_bn_fn)
                return build_class_cert_prod(Dc, bmc, bmDc, hc, rt, GB_f, b0, polish_bn_fn=polish_bn_fn, cap_rad=cap_rad, sC_override=sC_hq)
            except Exception:
                pass
        return None, why
    rhoC = G.eval_rhoS(G.K, Dc, bmc, sC)
    vCand = G.make_cbrt_cand(G.K, rhoC, v0)
    vC = G.cert_cbrt(G.K, Dc, rhoC, vCand)
    if vC is None: return _fail("vC")
    u12Cand = G.make_rsqrt_cand(G.K, G.eval_T12(G.K, Dc, bmc, sC, vC), u12_0)
    u13Cand = G.make_rsqrt_cand(G.K, G.eval_T13(G.K, Dc, bmc, vC), u13_0)
    u23Cand = G.make_rsqrt_cand(G.K, G.eval_T23(G.K, Dc, bmc, sC), u23_0)
    u12C = G.cert_rsqrt(G.K, Dc, G.eval_T12(G.K, Dc, bmc, sC, vC), u12Cand)
    u13C = G.cert_rsqrt(G.K, Dc, G.eval_T13(G.K, Dc, bmc, vC), u13Cand)
    u23C = G.cert_rsqrt(G.K, Dc, G.eval_T23(G.K, Dc, bmc, sC), u23Cand)
    if None in (u12C, u13C, u23C): return _fail("uC")
    ewC = G.eval_EwClean(G.K, Dc, bmc, sC, vC, u12C, u13C, u23C)
    dEw_c = G.eval_EwSlope(G.K, Dc, bmc, sC, vC, u12C, u13C, u23C)
    if dEw_c is None: return _fail("dEw_c")
    aInv_full = G.make_inv_cand(G.K, Dc, dEw_c)
    # Use compact degree-Kd aInv if it gives tight residual, else full K!
    aInv = (aInv_full[0][:G.Kd + 1], [], 0)
    aEw_tr = G.cb_up(TK.tk_toCB(G.P, Dc, TK.tk_mul(G.P, G.K, Dc, aInv, ewC)))
    aEw_fl = G.cb_up(TK.tk_toCB(G.P, Dc, TK.tk_mul(G.P, G.K, Dc, aInv_full, ewC)))
    if aEw_tr > 2 * aEw_fl + 1000:
        aInv = aInv_full; aEw = aEw_fl
    else:
        aEw = aEw_tr
    aD = G.drop_order(G.Kd, Dc, aInv)
    chosen = None
    for mult in (2, 4, 8, 20, 60):
        radS = max(aEw * mult + 100, G.fx(mp.mpf("1e-28")))
        if cap_rad and radS >= (G.ONE >> 9):
            continue
        sBox = (sC[0], [], radS)
        vB = G.cert_cbrt(G.K, Dc, G.eval_rhoS(G.K, Dc, bmc, sBox), vCand)
        if vB is None: continue
        u12B = G.cert_rsqrt(G.K, Dc, G.eval_T12(G.K, Dc, bmc, sBox, vB), u12Cand)
        u13B = G.cert_rsqrt(G.K, Dc, G.eval_T13(G.K, Dc, bmc, vB), u13Cand)
        u23B = G.cert_rsqrt(G.K, Dc, G.eval_T23(G.K, Dc, bmc, sBox), u23Cand)
        if None in (u12B, u13B, u23B): continue
        sD = G.drop_order(G.Kd, Dc, sBox); vD = G.drop_order(G.Kd, Dc, vB)
        u12D = G.drop_order(G.Kd, Dc, u12B); u13D = G.drop_order(G.Kd, Dc, u13B); u23D = G.drop_order(G.Kd, Dc, u23B)
        dEwB = G.eval_EwSlope(G.Kd, Dc, bmDc, sD, vD, u12D, u13D, u23D)
        if dEwB is None: continue
        kLip = G.cb_up(TK.tk_toCB(G.P, Dc, TK.tk_sub(TK.tk_cst(G.P, False, 1), TK.tk_mul(G.P, G.Kd, Dc, aD, dEwB))))
        if kLip < G.ONE and aEw + G.cdivP(G.P, kLip * radS) <= radS:
            chosen = (radS, sBox, vB, u12B, u13B, u23B, sD, vD, u12D, u13D, u23D)
            break
    if chosen is None: return _fail("kraw")
    radS, sBox, vB, u12B, u13B, u23B, sD, vD, u12D, u13D, u23D = chosen
    n3B = G.eval_N3h(G.K, Dc, bmc, sBox, vB)
    n5B = G.eval_N5h(G.K, Dc, bmc, sBox, vB, u12B, u13B, u23B)
    # Zero-nondegeneracy `pfaff_ewClean_to_NX_root_any`: ONLY `s != 0` and `v != 0` needed (works right at s^3 = v^3 on |a2|=1 and DeltaN=0)!
    for x in (sBox, vB):
        if not G.cb_nz(TK.tk_toCB(G.P, Dc, x)):
            return None, "nd"
    omgT, omg2T = G.tk_omg(), G.tk_omg2()
    n3c0 = G.tk_conj(G.eval_N3h(G.Kd, Dc, bmDc, sD, vD))
    for (a, b) in ((u12D, TK.tk_neg(u13D)), (TK.tk_neg(u12D), u13D), (TK.tk_neg(u12D), TK.tk_neg(u13D))):
        if not kill_branch_ew_or_im(G.Kd, Dc, bmDc, sD, vD, a, b, u23D, n3c0):
            return None, "o11_m0"
    oc = {}
    for m_idx, (omT, omC) in ((1, (omgT, G.W1C)), (2, (omg2T, G.W1C ** 2))):
        vm = TK.tk_mul(G.P, G.Kd, Dc, omT, vD); vm_n = omC * v0
        res_m = build_other_v_branch(G.Kd, Dc, bmDc, sD, vm, u23D, b0, s0, vm_n)
        if res_m is None:
            return None, f"o11_m{m_idx}"
        oc[f"u12_m{m_idx}"], oc[f"u13_m{m_idx}"] = res_m
    n5n3c = TK.tk_mul(G.P, G.K, Dc, n5B, G.tk_conj(n3B))
    if G.cb_imNz(TK.tk_toCB(G.P, Dc, n5n3c)):
        kp, kn = ("imNzN5N3",), ("imNzN5N3",)
    else:
        def pick(u12s, u13s, u23s, n53s):
            if G.cb_reNeg(TK.tk_toCB(G.P, Dc, n53s)): return ("reNegN5N3",)
            if G.cb_notNonnegReal(TK.tk_toCB(G.P, Dc, G.eval_E3dDF(G.K, Dc, bmc, sBox, vB, u12s, u13s, u23s))): return ("k2_e3d",)
            if G.cb_reNeg(TK.tk_toCB(G.P, Dc, eval_PolyHolderRed(G.K, Dc, bmc, sBox, vB, u12s, u13s, u23s))): return ("k4_holder",)
            Q_tk, _ = make_poly_Q_compact(G.K, Dc, bmc, sBox, vB, u12s, u13s, u23s)
            if Q_tk is not None: return ("k3_j5df", Q_tk)
            return None
        kp = pick(u12B, u13B, u23B, n5n3c)
        kn = pick(TK.tk_neg(u12B), TK.tk_neg(u13B), TK.tk_neg(u23B), TK.tk_neg(n5n3c))
        if kp is None or kn is None:
            return _fail(f"kill({kp},{kn})")
    return dict(
        sC=sC, radS=radS, aInv=aInv,
        vCand=vCand, u12Cand=u12Cand, u13Cand=u13Cand, u23Cand=u23Cand,
        other11=oc, killPos=kp, killNeg=kn,
    ), "ok"


# ---------------------------------------------------------------------------
# 3. `swap12` (`1 <-> 2`) Micro-Tile Certifier
# ---------------------------------------------------------------------------
def build_swap12_base_lean(D, bm):
    invA2Cand = G.make_inv_cand(G.K, D, bm["a2"])
    invMu2Cand = G.make_inv_cand(G.K, D, bm["mu2"])
    inv_a2 = G.cert_inv(G.K, D, bm["a2"], invA2Cand)
    inv_mu2 = G.cert_inv(G.K, D, bm["mu2"], invMu2Cand)
    if None in (inv_a2, inv_mu2):
        return None, None, None
    inv_A2 = G.tk_sq(G.K, D, inv_a2)
    A3p = TK.tk_mul(G.P, G.K, D, bm["A3"], inv_A2)
    mu3p = TK.tk_mul(G.P, G.K, D, bm["mu3"], inv_mu2)
    one = TK.tk_cst(G.P, False, 1)
    A3p4 = G.tk_sq(G.K, D, G.tk_sq(G.K, D, A3p))
    mu3p2 = G.tk_sq(G.K, D, mu3p)
    for x in (inv_a2, bm["a3OverA2"], inv_A2, A3p, TK.tk_sub(one, inv_A2), TK.tk_sub(one, A3p),
              TK.tk_sub(inv_A2, A3p), inv_mu2, mu3p, TK.tk_sub(A3p4, mu3p2)):
        if not G.cb_nz(TK.tk_toCB(G.P, D, x)):
            return None, None, None
    bmSw = dict(
        sg3=bm["sg3"], a2=inv_a2, a3=bm["a3OverA2"], A2=inv_A2, A3=A3p,
        w1=bm["w2"], w2=bm["w1"], w3=bm["w3"],
        mu2=inv_mu2, mu3=mu3p, a3OverA2=bm["a3"],
    )
    return bmSw, invA2Cand, invMu2Cand


def swap12_bn(bn):
    return dict(
        sg3=bn["sg3"], mu2=1 / bn["mu2"], mu3=bn["mu3"] / bn["mu2"],
        a2=1 / bn["a2"], a3=bn["a3"] / bn["a2"], A2=1 / bn["A2"], A3=bn["A3"] / bn["A2"])


def swap12_bf(bf):
    mu2, mu3, a2, a3, A2, A3, sg3 = bf
    return (1.0 / mu2, mu3 / mu2, 1.0 / a2, a3 / a2, 1.0 / A2, A3 / A2, sg3)


def swap12_root(bn, rt):
    s, v, _, _, _ = rt
    bnp = swap12_bn(bn); sp, vp = v, s
    sg3s = -1 if bnp["sg3"] else 1
    T12 = (1 - bnp["A2"]) * (bnp["A2"] * sp ** 2 - vp ** 2)
    T13 = sg3s * (1 - bnp["A3"]) * (bnp["A3"] - vp ** 2)
    T23 = sg3s * (bnp["A2"] - bnp["A3"]) * (bnp["A3"] - bnp["A2"] * sp ** 2)
    r12, r13, r23 = 1 / mp.sqrt(T12), 1 / mp.sqrt(T13), 1 / mp.sqrt(T23)
    best = min(
        ((abs(G.eval_num(sp, vp, bnp["mu2"], bnp["mu3"], bnp["a2"], bnp["a3"], bnp["A2"], bnp["A3"], bnp["sg3"],
                         r12, e13 * r13, e23 * r23)[0]), r12, e13 * r13, e23 * r23)
         for e13 in (1, -1) for e23 in (1, -1)),
        key=lambda t: t[0])
    u12c, u13c, u23c = best[1], best[2], best[3]
    for _ in range(10):
        u_ = mp.cbrt(-(bnp["mu2"] * bnp["A2"] * sp ** 3 + bnp["mu3"] * bnp["A3"]))
        vp = min([u_ * G.W1C ** k for k in range(3)], key=lambda z: abs(z - vp))
        ew, dew, u12c, u13c, u23c = G.eval_num(
            sp, vp, bnp["mu2"], bnp["mu3"], bnp["a2"], bnp["a3"], bnp["A2"], bnp["A3"], bnp["sg3"],
            u12c, u13c, u23c)
        if abs(dew) > 1e-25:
            sp -= ew / dew
        if abs(ew) < 1e-50:
            break
    if abs(ew) >= 1e-30:
        return None
    return (sp, vp, u12c, u13c, u23c)


def try_swap12_leaf(uc, vc, hc, sg3, use_tv, kd_sw=2, known_roots=None):
    exp_n = 120 if sg3 else 108
    old_kd = G.Kd
    G.Kd = kd_sw
    try:
        if use_tv:
            u0p, v0p, dx, dy, Dc, bcc, bmc = G.build_base_tv(uc, vc, hc, sg3)
        else:
            u0p, v0p, dx, dy, Dc, bcc, bmc = G.build_base_uv(uc, vc, hc, sg3)
        bmSw, invA2C, invMu2C = build_swap12_base_lean(Dc, bmc)
        if bmSw is None:
            return None
        bmD = G.drop_base(Dc, bmSw)
        if not G.check_degen4(Dc, bmD):
            return None
        bn = base_mode_num(uc, vc, sg3, use_tv)
        b0_sw = swap12_bn(bn)
        try:
            d9 = G.build_degen9(Dc, bmD, b0_sw)
        except AssertionError:
            return None
        if d9 is None:
            return None
        # Reuse fast polished roots (0.3s!) when available; only fall back to 35s FFT if needed!
        if known_roots is not None and len(known_roots) == exp_n:
            all_roots_at_center = known_roots
        else:
            all_roots_at_center = find_all_roots_universal(bn, use_tv=use_tv)
        u_f, v_f, h_f = float(uc), float(vc), float(hc)
        GB_sw = [swap12_bf(base_mode_f(u_f + float(gu) * h_f, v_f + float(gv) * h_f, sg3, use_tv)) for gu, gv in G.GRID]
        polish_fn = lambda gu, gv: swap12_bn(base_mode_num(uc + gu * hc, vc + gv * hc, sg3, use_tv))
        classes = []
        for rt in all_roots_at_center:
            rt_sw = swap12_root(bn, rt)
            if rt_sw is None:
                return None
            cc, why = build_class_cert_prod(Dc, bmSw, bmD, hc, rt_sw, GB_sw, b0_sw, polish_bn_fn=polish_fn, cap_rad=False)
            if cc is None:
                return None
            if not sg3:
                if not G.cb_nz(TK.tk_toCB(G.P, Dc, TK.tk_sub((cc["sC"][0], [], cc["radS"]), bmSw["a3OverA2"]))):
                    return None
            classes.append(cc)
        if len(classes) != exp_n:
            return None
        for i in range(len(classes)):
            for j in range(i + 1, len(classes)):
                c1, c2 = classes[i], classes[j]
                sep = G.distInf(TK.cen(c1["sC"]), TK.cen(c2["sC"])) - TK.cbRad(G.P, Dc, TK.tk_sub(c1["sC"], c2["sC"]))
                if not (c1["radS"] + c2["radS"] < sep):
                    return None
        return dict(
            kind="swap12", kd=kd_sw, u0=u0p, v0=v0p, dx=dx, dy=dy,
            bc=bcc, invA2=invA2C, invMu2=invMu2C, d9=d9, classes=classes,
        )
    finally:
        G.Kd = old_kd


def pt_to_mpc(a):
    rp, rq, ip, iq = a
    return mp.mpc(mp.mpf(rp - rq) / G.ONE, mp.mpf(ip - iq) / G.ONE)


def vieta_recover_pair(uc, vc, sg3, use_tv, ancs, hint_rt):
    """Exact 0.1ms Vieta quadratic recovery of the 2 remaining roots from `ancs` (zero continuation collision!)."""
    bn = base_mode_num(uc, vc, sg3, use_tv)
    sum_s = mp.mpc(0); sum_i = mp.mpc(0)
    for (au0, av0, a_sC, _, _) in ancs:
        dx = uc - mp.mpf(au0[0] - au0[1]) / G.ONE
        dy = vc - mp.mpf(av0[0] - av0[1]) / G.ONE
        # Evaluate triangular polynomial a_sC at (dx, dy)
        val = mp.mpc(0)
        for d, row in enumerate(a_sC[0]):
            for j, pt in enumerate(row):
                val += pt_to_mpc(pt) * (dx ** (d - j)) * (dy ** j)
        sum_s += val
        sum_i += 1 / val
    if not sg3:
        r0 = bn["a3"] / bn["a2"]
        sum_s += 12 * r0
        sum_i += 12 / r0
    S = -sum_s; I = -sum_i
    P = S / I
    mid = S / 2
    dlt = mp.sqrt(mid * mid - P)
    out = []
    sg3s = -1 if sg3 else 1
    for s_init in (mid + dlt, mid - dlt):
        # Pick best of 12 branches at s_init and polish 4 Newton steps
        u_ = mp.cbrt(-(bn["mu2"] * bn["A2"] * s_init ** 3 + bn["mu3"] * bn["A3"]))
        best = (mp.mpf("1e99"), None)
        for k in range(3):
            vv = u_ * (G.W1C ** k)
            t12 = (1 - bn["A2"]) * (bn["A2"] * s_init ** 2 - vv ** 2)
            t13 = sg3s * (1 - bn["A3"]) * (bn["A3"] - vv ** 2)
            t23 = sg3s * (bn["A2"] - bn["A3"]) * (bn["A3"] - bn["A2"] * s_init ** 2)
            q12, q13, q23 = 1 / mp.sqrt(t12), 1 / mp.sqrt(t13), 1 / mp.sqrt(t23)
            for e1 in (1, -1):
                for e2 in (1, -1):
                    ew, _, r12, r13, r23 = G.eval_num(
                        s_init, vv, bn["mu2"], bn["mu3"], bn["a2"], bn["a3"], bn["A2"], bn["A3"], sg3,
                        e1 * q12, e2 * q13, q23)
                    if abs(ew) < best[0]:
                        best = (abs(ew), (s_init, vv, r12, r13, r23))
        sc, vc_, u12c, u13c, u23c = best[1]
        for _ in range(4):
            u_ = mp.cbrt(-(bn["mu2"] * bn["A2"] * sc ** 3 + bn["mu3"] * bn["A3"]))
            vc_ = min([u_ * G.W1C ** k for k in range(3)], key=lambda z: abs(z - vc_))
            Ew, dEw, u12c, u13c, u23c = G.eval_num(
                sc, vc_, bn["mu2"], bn["mu3"], bn["a2"], bn["a3"], bn["A2"], bn["A3"], sg3, u12c, u13c, u23c)
            if abs(dEw) > 1e-18:
                sc -= Ew / dEw
        out.append((sc, vc_, u12c, u13c, u23c))
    return out


def try_fold2_leaf(uc, vc, hc, sg3, use_tv, ancs, hint_rts, kd_f2=1):
    """Attempt pure-algebra Vieta 2-root fold certification (`checkFold2`) directly from `ancs`!"""
    exp_anc = 118 if sg3 else 106
    if len(ancs) != exp_anc:
        return None
    old_kd = G.Kd
    G.Kd = kd_f2
    try:
        if use_tv:
            u0p, v0p, dx, dy, Dc, bcc, bmc = G.build_base_tv(uc, vc, hc, sg3)
        else:
            u0p, v0p, dx, dy, Dc, bcc, bmc = G.build_base_uv(uc, vc, hc, sg3)
        bmDc = G.drop_base(Dc, bmc)
        # Check A2^4 - mu2^2 != 0 (NX.coeff 120 != 0)
        a24 = G.tk_sq(kd_f2, Dc, G.tk_sq(kd_f2, Dc, bmDc["A2"]))
        m22 = G.tk_sq(kd_f2, Dc, bmDc["mu2"])
        if not G.cb_nz(TK.tk_toCB(G.P, Dc, TK.tk_sub(a24, m22))):
            return None
        sumS0 = ([], [], 0); sumI0 = ([], [], 0)
        inv_ancs = []
        for (au0, av0, a_sC, a_radS, _) in ancs:
            sh = shift_poly_lean(G.K, Dc, a_sC, pt_sub(u0p, au0), pt_sub(v0p, av0))
            if sh[1]:
                return None
            zD = G.drop_order(kd_f2, Dc, (sh[0], [], a_radS + sh[2]))
            ic = G.make_inv_cand(kd_f2, Dc, zD)
            invZ = G.cert_inv(kd_f2, Dc, zD, ic)
            if invZ is None:
                return None
            inv_ancs.append(ic)
            sumS0 = TK.tk_add(sumS0, zD)
            sumI0 = TK.tk_add(sumI0, invZ)
        invA3A2 = ([], [], 0)
        if sg3:
            sumS, sumI = sumS0, sumI0
        else:
            invA3A2 = G.make_inv_cand(kd_f2, Dc, bmDc["a3OverA2"])
            invR0 = G.cert_inv(kd_f2, Dc, bmDc["a3OverA2"], invA3A2)
            if invR0 is None:
                return None
            c12 = TK.tk_cst(G.P, False, 12)
            sumS = TK.tk_add(sumS0, TK.tk_mul(G.P, kd_f2, Dc, c12, bmDc["a3OverA2"]))
            sumI = TK.tk_add(sumI0, TK.tk_mul(G.P, kd_f2, Dc, c12, invR0))
        S = TK.tk_neg(sumS); I = TK.tk_neg(sumI)
        invI_c = G.make_inv_cand(kd_f2, Dc, I)
        invI_tk = G.cert_inv(kd_f2, Dc, I, invI_c)
        if invI_tk is None:
            return None
        P_tk = TK.tk_mul(G.P, kd_f2, Dc, S, invI_tk)
        half = ([[(G.ONE >> 1, 0, 0, 0)]], [], 0)
        sMid = TK.tk_mul(G.P, kd_f2, Dc, half, S)
        if sMid[1]:
            return None
        disc = TK.tk_sub(G.tk_sq(kd_f2, Dc, sMid), P_tk)
        disc_up_nat = G.cb_up(TK.tk_toCB(G.P, Dc, disc))
        radCl = math.isqrt(disc_up_nat << G.P) + 2
        if not ((disc_up_nat << G.P) <= radCl * radCl and radCl > 0):
            return None
        sMid_noE = (sMid[0], [], 0)
        sBox = (sMid[0], [], radCl + sMid[2])
        # Pick best numerical branch at sMid center
        b0 = base_mode_num(uc, vc, sg3, use_tv)
        s_num = pt_to_mpc(TK.cen(sMid_noE))
        sg3s = -1 if sg3 else 1
        u_ = mp.cbrt(-(b0["mu2"] * b0["A2"] * s_num ** 3 + b0["mu3"] * b0["A3"]))
        best = (mp.mpf("1e99"), None)
        for k in range(3):
            vv = u_ * (G.W1C ** k)
            t12 = (1 - b0["A2"]) * (b0["A2"] * s_num ** 2 - vv ** 2)
            t13 = sg3s * (1 - b0["A3"]) * (b0["A3"] - vv ** 2)
            t23 = sg3s * (b0["A2"] - b0["A3"]) * (b0["A3"] - b0["A2"] * s_num ** 2)
            q12, q13, q23 = 1 / mp.sqrt(t12), 1 / mp.sqrt(t13), 1 / mp.sqrt(t23)
            for e1 in (1, -1):
                for e2 in (1, -1):
                    ew, _, r12, r13, r23 = G.eval_num(
                        s_num, vv, b0["mu2"], b0["mu3"], b0["a2"], b0["a3"], b0["A2"], b0["A3"], sg3,
                        e1 * q12, e2 * q13, q23)
                    if abs(ew) < best[0]:
                        best = (abs(ew), (vv, r12, r13, r23))
        v_num, u12_num, u13_num, u23_num = best[1]
        vCand = G.make_cbrt_cand(kd_f2, G.eval_rhoS(kd_f2, Dc, bmDc, sMid_noE), v_num)
        vB = G.cert_cbrt(kd_f2, Dc, G.eval_rhoS(kd_f2, Dc, bmDc, sBox), vCand)
        if vB is None:
            return None
        u12Cand = G.make_rsqrt_cand(kd_f2, G.eval_T12(kd_f2, Dc, bmDc, sMid_noE, vB), u12_num)
        u13Cand = G.make_rsqrt_cand(kd_f2, G.eval_T13(kd_f2, Dc, bmDc, vB), u13_num)
        u23Cand = G.make_rsqrt_cand(kd_f2, G.eval_T23(kd_f2, Dc, bmDc, sMid_noE), u23_num)
        u12B = G.cert_rsqrt(kd_f2, Dc, G.eval_T12(kd_f2, Dc, bmDc, sBox, vB), u12Cand)
        u13B = G.cert_rsqrt(kd_f2, Dc, G.eval_T13(kd_f2, Dc, bmDc, vB), u13Cand)
        u23B = G.cert_rsqrt(kd_f2, Dc, G.eval_T23(kd_f2, Dc, bmDc, sBox), u23Cand)
        if None in (u12B, u13B, u23B):
            return None
        n3c0 = G.tk_conj(G.eval_N3h(kd_f2, Dc, bmDc, sBox, vB))
        for (a, b) in ((u12B, TK.tk_neg(u13B)), (TK.tk_neg(u12B), u13B), (TK.tk_neg(u12B), TK.tk_neg(u13B))):
            if not kill_branch_ew_or_im(kd_f2, Dc, bmDc, sBox, vB, a, b, u23B, n3c0):
                return None
        omgT, omg2T = G.tk_omg(), G.tk_omg2()
        oc = {}
        for m_idx, (omT, omC) in ((1, (omgT, G.W1C)), (2, (omg2T, G.W1C ** 2))):
            vm = TK.tk_mul(G.P, kd_f2, Dc, omT, vB); vm_n = omC * v_num
            res_m = build_other_v_branch(kd_f2, Dc, bmDc, sBox, vm, u23B, b0, s_num, vm_n)
            if res_m is None:
                return None
            oc[f"u12_m{m_idx}"], oc[f"u13_m{m_idx}"] = res_m
        n3B = G.eval_N3h(kd_f2, Dc, bmDc, sBox, vB)
        n5B = G.eval_N5h(kd_f2, Dc, bmDc, sBox, vB, u12B, u13B, u23B)
        n5n3c = TK.tk_mul(G.P, kd_f2, Dc, n5B, G.tk_conj(n3B))
        if G.cb_imNz(TK.tk_toCB(G.P, Dc, n5n3c)):
            kp, kn = ("imNzN5N3",), ("imNzN5N3",)
        else:
            def pick(u12s, u13s, u23s, n53s):
                if G.cb_reNeg(TK.tk_toCB(G.P, Dc, n53s)): return ("reNegN5N3",)
                if G.cb_notNonnegReal(TK.tk_toCB(G.P, Dc, G.eval_E3dDF(kd_f2, Dc, bmDc, sBox, vB, u12s, u13s, u23s))): return ("k2_e3d",)
                if G.cb_reNeg(TK.tk_toCB(G.P, Dc, eval_PolyHolderRed(kd_f2, Dc, bmDc, sBox, vB, u12s, u13s, u23s))): return ("k4_holder",)
                Q_tk, _ = make_poly_Q_compact(kd_f2, Dc, bmDc, sBox, vB, u12s, u13s, u23s)
                if Q_tk is not None: return ("k3_j5df", Q_tk)
                return None
            kp = pick(u12B, u13B, u23B, n5n3c)
            kn = pick(TK.tk_neg(u12B), TK.tk_neg(u13B), TK.tk_neg(u23B), TK.tk_neg(n5n3c))
            if kp is None or kn is None:
                return None
        fc = dict(
            bc=bcc, invAncs=inv_ancs, invA3A2=invA3A2, invI=invI_c, radCl=radCl,
            vCand=vCand, u12Cand=u12Cand, u13Cand=u13Cand, u23Cand=u23Cand,
            other11=oc, killPos=kp, killNeg=kn,
        )
        return dict(kind="fold2", kd=kd_f2, u0=u0p, v0=v0p, dx=dx, dy=dy, fc=fc, radCl_f=radCl / float(G.ONE))
    finally:
        G.Kd = old_kd


def polish_anc_roots_at(uc, vc, sg3, use_tv, ancs):
    """Polish all 118 (PM) or 106 (PP) simple roots from `ancs` to 55 digits at `(uc, vc)` in ~0.4s (zero FFT!)."""
    bn = base_mode_num(uc, vc, sg3, use_tv)
    sg3s = -1 if sg3 else 1
    out = []
    for (au0, av0, a_sC, _, _) in ancs:
        dx = uc - mp.mpf(au0[0] - au0[1]) / G.ONE
        dy = vc - mp.mpf(av0[0] - av0[1]) / G.ONE
        s_init = mp.mpc(0)
        for d, row in enumerate(a_sC[0]):
            for j, pt in enumerate(row):
                s_init += pt_to_mpc(pt) * (dx ** (d - j)) * (dy ** j)
        u_ = mp.cbrt(-(bn["mu2"] * bn["A2"] * s_init ** 3 + bn["mu3"] * bn["A3"]))
        best = (mp.mpf("1e99"), None)
        for k in range(3):
            vv = u_ * (G.W1C ** k)
            t12 = (1 - bn["A2"]) * (bn["A2"] * s_init ** 2 - vv ** 2)
            t13 = sg3s * (1 - bn["A3"]) * (bn["A3"] - vv ** 2)
            t23 = sg3s * (bn["A2"] - bn["A3"]) * (bn["A3"] - bn["A2"] * s_init ** 2)
            q12, q13, q23 = 1 / mp.sqrt(t12), 1 / mp.sqrt(t13), 1 / mp.sqrt(t23)
            for e1 in (1, -1):
                for e2 in (1, -1):
                    ew, _, r12, r13, r23 = G.eval_num(
                        s_init, vv, bn["mu2"], bn["mu3"], bn["a2"], bn["a3"], bn["A2"], bn["A3"], sg3,
                        e1 * q12, e2 * q13, q23)
                    if abs(ew) < best[0]:
                        best = (abs(ew), (s_init, vv, r12, r13, r23))
        sc, vc_, u12c, u13c, u23c = best[1]
        for _ in range(6):
            u_ = mp.cbrt(-(bn["mu2"] * bn["A2"] * sc ** 3 + bn["mu3"] * bn["A3"]))
            vc_ = min([u_ * G.W1C ** k for k in range(3)], key=lambda z: abs(z - vc_))
            Ew, dEw, u12c, u13c, u23c = G.eval_num(
                sc, vc_, bn["mu2"], bn["mu3"], bn["a2"], bn["a3"], bn["A2"], bn["A3"], sg3, u12c, u13c, u23c)
            sc -= Ew / dEw
            if abs(Ew) < 1e-48:
                break
        if abs(Ew) > 1e-40:
            return None
        out.append((sc, vc_, u12c, u13c, u23c))
    return out


def try_fold1_smallV_leaf(uc, vc, hc, sg3, use_tv, ancs, kd_f1=1):
    """Exact mirror of `checkFold1SmallV` (`235_m` small-`v` Vieta 1-root linear residual `s = -sumS` + `v in B(0, radV)`)."""
    exp_anc = 119 if sg3 else 107
    if len(ancs) != exp_anc:
        return None
    old_kd = G.Kd
    G.Kd = kd_f1
    try:
        if use_tv:
            u0p, v0p, dx, dy, Dc, bcc, bmc = G.build_base_tv(uc, vc, hc, sg3)
        else:
            u0p, v0p, dx, dy, Dc, bcc, bmc = G.build_base_uv(uc, vc, hc, sg3)
        bmDc = G.drop_base(Dc, bmc)
        a24 = G.tk_sq(kd_f1, Dc, G.tk_sq(kd_f1, Dc, bmDc["A2"]))
        m22 = G.tk_sq(kd_f1, Dc, bmDc["mu2"])
        if not G.cb_nz(TK.tk_toCB(G.P, Dc, TK.tk_sub(a24, m22))):
            return None
        sumS0 = ([], [], 0)
        for (au0, av0, a_sC, a_radS, _) in ancs:
            if a_sC[1]:
                return None
            sh = shift_poly_lean(G.K, Dc, a_sC, pt_sub(u0p, au0), pt_sub(v0p, av0))
            if sh[1]:
                return None
            zD = G.drop_order(kd_f1, Dc, (sh[0], [], a_radS + sh[2]))
            sumS0 = TK.tk_add(sumS0, zD)
        if sg3:
            sumS = sumS0
        else:
            sumS = TK.tk_add(sumS0, TK.tk_mul(G.P, kd_f1, Dc, TK.tk_cst(G.P, False, 12), bmDc["a3OverA2"]))
        sBox = TK.tk_neg(sumS)
        rhoB = G.eval_rhoS(kd_f1, Dc, bmDc, sBox)
        upRho = G.cb_up(TK.tk_toCB(G.P, Dc, rhoB))
        # Need (upRho << (2 * P)) <= radV^3
        target = upRho << (2 * G.P)
        if target == 0:
            radV = 1
        else:
            radV = int(mp.ceil(mp.cbrt(mp.mpf(target)))) + 4
            while radV ** 3 < target:
                radV += 1
        if radV <= 0:
            return None
        vBox = ([], [], radV)
        b0 = base_mode_num(uc, vc, sg3, use_tv)
        s_num = pt_to_mpc(TK.cen(sBox))
        sg3s = -1 if sg3 else 1
        T12B = G.eval_T12(kd_f1, Dc, bmDc, sBox, vBox)
        T13B = G.eval_T13(kd_f1, Dc, bmDc, vBox)
        T23B = G.eval_T23(kd_f1, Dc, bmDc, sBox)
        u12Cand = G.make_rsqrt_cand(kd_f1, T12B, 1 / mp.sqrt((1 - b0["A2"]) * (b0["A2"] * s_num ** 2)))
        u13Cand = G.make_rsqrt_cand(kd_f1, T13B, 1 / mp.sqrt(sg3s * (1 - b0["A3"]) * b0["A3"]))
        u23Cand = G.make_rsqrt_cand(kd_f1, T23B, 1 / mp.sqrt(sg3s * (b0["A2"] - b0["A3"]) * (b0["A3"] - b0["A2"] * s_num ** 2)))
        u12B = G.cert_rsqrt(kd_f1, Dc, T12B, u12Cand)
        u13B = G.cert_rsqrt(kd_f1, Dc, T13B, u13Cand)
        u23B = G.cert_rsqrt(kd_f1, Dc, T23B, u23Cand)
        if None in (u12B, u13B, u23B):
            return None
        n3c = G.tk_conj(G.eval_N3h(kd_f1, Dc, bmDc, sBox, vBox))
        for a in (u12B, TK.tk_neg(u12B)):
            for b in (u13B, TK.tk_neg(u13B)):
                n5 = G.eval_N5h(kd_f1, Dc, bmDc, sBox, vBox, a, b, u23B)
                if not G.cb_imNz(TK.tk_toCB(G.P, Dc, TK.tk_mul(G.P, kd_f1, Dc, n5, n3c))):
                    return None
        fc = dict(bc=bcc, radV=radV, u12Cand=u12Cand, u13Cand=u13Cand, u23Cand=u23Cand)
        return dict(kind="fold1_smallV", kd=kd_f1, u0=u0p, v0=v0p, dx=dx, dy=dy, fc=fc, radV_f=radV / float(G.ONE))
    finally:
        G.Kd = old_kd


def try_fold1_largeS_leaf(uc, vc, hc, sg3, use_tv, ancs, kd_f1=1):
    """Exact mirror of `checkFold1LargeS` (`125_m` large-`s` Vieta 1-root reciprocal residual `r = 1/s = -sumI`)."""
    exp_anc = 119 if sg3 else 107
    if len(ancs) != exp_anc:
        return None
    old_kd = G.Kd
    G.Kd = kd_f1
    try:
        if use_tv:
            u0p, v0p, dx, dy, Dc, bcc, bmc = G.build_base_tv(uc, vc, hc, sg3)
        else:
            u0p, v0p, dx, dy, Dc, bcc, bmc = G.build_base_uv(uc, vc, hc, sg3)
        bmDc = G.drop_base(Dc, bmc)
        a24 = G.tk_sq(kd_f1, Dc, G.tk_sq(kd_f1, Dc, bmDc["A2"]))
        m22 = G.tk_sq(kd_f1, Dc, bmDc["mu2"])
        if not G.cb_nz(TK.tk_toCB(G.P, Dc, TK.tk_sub(a24, m22))):
            return None
        sumI0 = ([], [], 0); inv_ancs = []
        for (au0, av0, a_sC, a_radS, _) in ancs:
            if a_sC[1]:
                return None
            sh = shift_poly_lean(G.K, Dc, a_sC, pt_sub(u0p, au0), pt_sub(v0p, av0))
            if sh[1]:
                return None
            zD = G.drop_order(kd_f1, Dc, (sh[0], [], a_radS + sh[2]))
            ic = G.make_inv_cand(kd_f1, Dc, zD)
            invZ = G.cert_inv(kd_f1, Dc, zD, ic)
            if invZ is None:
                return None
            inv_ancs.append(ic)
            sumI0 = TK.tk_add(sumI0, invZ)
        invA3A2 = ([], [], 0)
        if sg3:
            sumI = sumI0
        else:
            invA3A2 = G.make_inv_cand(kd_f1, Dc, bmDc["a3OverA2"])
            invR0 = G.cert_inv(kd_f1, Dc, bmDc["a3OverA2"], invA3A2)
            if invR0 is None:
                return None
            sumI = TK.tk_add(sumI0, TK.tk_mul(G.P, kd_f1, Dc, TK.tk_cst(G.P, False, 12), invR0))
        rBox = TK.tk_neg(sumI)
        r2 = G.tk_sq(kd_f1, Dc, rBox)
        r3 = G.tk_cube(kd_f1, Dc, rBox)
        rhoQ = TK.tk_neg(TK.tk_add(TK.tk_mul(G.P, kd_f1, Dc, bmDc["mu2"], bmDc["A2"]),
                                   TK.tk_mul(G.P, kd_f1, Dc, TK.tk_mul(G.P, kd_f1, Dc, bmDc["mu3"], bmDc["A3"]), r3)))
        b0 = base_mode_num(uc, vc, sg3, use_tv)
        r_num = pt_to_mpc(TK.cen(rBox))
        q_num = mp.cbrt(-(b0["mu2"] * b0["A2"] + b0["mu3"] * b0["A3"] * r_num ** 3))
        qCand = G.make_cbrt_cand(kd_f1, rhoQ, q_num)
        q0B = G.cert_cbrt(kd_f1, Dc, rhoQ, qCand)
        if q0B is None:
            return None
        one = TK.tk_cst(G.P, False, 1)
        sg3T = TK.tk_cst(G.P, True, 1) if sg3 else one
        sg3s = -1 if sg3 else 1
        t23r = TK.tk_mul(G.P, kd_f1, Dc, TK.tk_mul(G.P, kd_f1, Dc, sg3T, TK.tk_sub(bmDc["A2"], bmDc["A3"])),
                         TK.tk_sub(TK.tk_mul(G.P, kd_f1, Dc, bmDc["A3"], r2), bmDc["A2"]))
        u23rCand = G.make_rsqrt_cand(kd_f1, t23r, 1 / mp.sqrt(sg3s * (b0["A2"] - b0["A3"]) * (b0["A3"] * r_num ** 2 - b0["A2"])))
        u23rB = G.cert_rsqrt(kd_f1, Dc, t23r, u23rCand)
        if u23rB is None:
            return None
        u23B = TK.tk_mul(G.P, kd_f1, Dc, rBox, u23rB)
        omgT, omg2T = G.tk_omg(), G.tk_omg2()
        qBs = [(0, q0B, q_num), (1, TK.tk_mul(G.P, kd_f1, Dc, omgT, q0B), G.W1C * q_num),
               (2, TK.tk_mul(G.P, kd_f1, Dc, omg2T, q0B), (G.W1C ** 2) * q_num)]
        a2_3 = G.tk_cube(kd_f1, Dc, bmDc["a2"]); a3_3 = G.tk_cube(kd_f1, Dc, bmDc["a3"])
        t23_term = TK.tk_mul(G.P, kd_f1, Dc, TK.tk_mul(G.P, kd_f1, Dc, a2_3, a3_3), G.tk_cube(kd_f1, Dc, u23B))
        br_cands = {}
        for m_idx, qB, qn in qBs:
            q2 = G.tk_sq(kd_f1, Dc, qB)
            t12r = TK.tk_mul(G.P, kd_f1, Dc, TK.tk_sub(one, bmDc["A2"]), TK.tk_sub(bmDc["A2"], q2))
            t13r = TK.tk_mul(G.P, kd_f1, Dc, TK.tk_mul(G.P, kd_f1, Dc, sg3T, TK.tk_sub(one, bmDc["A3"])),
                             TK.tk_sub(TK.tk_mul(G.P, kd_f1, Dc, bmDc["A3"], r2), q2))
            c12r = G.make_rsqrt_cand(kd_f1, t12r, 1 / mp.sqrt((1 - b0["A2"]) * (b0["A2"] - qn ** 2)))
            c13r = G.make_rsqrt_cand(kd_f1, t13r, 1 / mp.sqrt(sg3s * (1 - b0["A3"]) * (b0["A3"] * r_num ** 2 - qn ** 2)))
            u12rB = G.cert_rsqrt(kd_f1, Dc, t12r, c12r)
            u13rB = G.cert_rsqrt(kd_f1, Dc, t13r, c13r)
            if u12rB is None or u13rB is None:
                return None
            u13B = TK.tk_mul(G.P, kd_f1, Dc, rBox, u13rB)
            q3 = G.tk_cube(kd_f1, Dc, qB)
            n3c = G.tk_conj(TK.tk_mul(G.P, kd_f1, Dc, TK.tk_neg(bmDc["A2"]), TK.tk_sub(q3, one)))
            for a in (u12rB, TK.tk_neg(u12rB)):
                for b in (u13B, TK.tk_neg(u13B)):
                    t12_t = TK.tk_mul(G.P, kd_f1, Dc, TK.tk_mul(G.P, kd_f1, Dc, q3, a2_3), G.tk_cube(kd_f1, Dc, a))
                    t13_t = TK.tk_mul(G.P, kd_f1, Dc, TK.tk_mul(G.P, kd_f1, Dc, q3, a3_3), G.tk_cube(kd_f1, Dc, b))
                    n5r = TK.tk_add(TK.tk_add(TK.tk_mul(G.P, kd_f1, Dc, TK.tk_mul(G.P, kd_f1, Dc, bmDc["A2"], bmDc["A3"]), TK.tk_sub(t12_t, t13_t)),
                                              TK.tk_mul(G.P, kd_f1, Dc, bmDc["A2"], TK.tk_sub(t13_t, t23_term))),
                                    TK.tk_mul(G.P, kd_f1, Dc, bmDc["A3"], TK.tk_sub(t23_term, t12_t)))
                    if not G.cb_imNz(TK.tk_toCB(G.P, Dc, TK.tk_mul(G.P, kd_f1, Dc, n5r, n3c))):
                        return None
            br_cands[f"u12r_m{m_idx}"] = c12r; br_cands[f"u13r_m{m_idx}"] = c13r
        fc = dict(bc=bcc, invAncs=inv_ancs, invA3A2=invA3A2, qCand=qCand, u23rCand=u23rCand, **br_cands)
        return dict(kind="fold1_largeS", kd=kd_f1, u0=u0p, v0=v0p, dx=dx, dy=dy, fc=fc, r_abs=float(abs(r_num)))
    finally:
        G.Kd = old_kd


# ---------------------------------------------------------------------------
# 3d. 4-Point DFT Cauchy Root-Cluster Checkers (`C41PfaffCauchy4Ops_v1` mirror)
# ---------------------------------------------------------------------------
_MAIN_MMS_EX = None
_MAIN_REV_EX = None


def _get_mms_asts():
    global _MAIN_MMS_EX, _MAIN_REV_EX
    if _MAIN_MMS_EX is None:
        import ttr41_asts, ttr41_schart
        main_mms = ttr41_schart.ex_homog(ttr41_asts.main.t)[0]
        def mul_pow_var0(k, e):
            return e if k == 0 else ("mul", ("pow", ("var", 0), k), e)
        memo_rev = {}
        def rev_ex(e):
            r = memo_rev.get(id(e))
            if r is not None and r[0] is e:
                return r[1]
            k = e[0]
            if k == "var":
                i = e[1]
                out = (1, ("cst", False, 1)) if i == 0 else ((1, ("var", 1)) if i == 1 else (0, e))
            elif k == "cst":
                out = (0, e)
            elif k == "neg":
                d, a = rev_ex(e[1]); out = (d, ("neg", a))
            elif k in ("add", "sub"):
                da, a = rev_ex(e[1]); db, b = rev_ex(e[2]); d = max(da, db)
                out = (d, (k, mul_pow_var0(d - da, a), mul_pow_var0(d - db, b)))
            elif k == "mul":
                da, a = rev_ex(e[1]); db, b = rev_ex(e[2])
                out = (da + db, ("mul", a, b))
            elif k == "pow":
                da, a = rev_ex(e[1]); n = e[2]
                out = (da * n, ("pow", a, n))
            else:
                raise ValueError(k)
            memo_rev[id(e)] = (e, out)
            return out
        deg_r, main_rev = rev_ex(main_mms)
        assert deg_r == 40, f"expected revEx deg 40, got {deg_r}"
        _MAIN_MMS_EX = main_mms
        _MAIN_REV_EX = main_rev
    return _MAIN_MMS_EX, _MAIN_REV_EX


def _tk_npow(Kd, Dc, x, n):
    if n == 0:
        return TK.tk_cst(G.P, False, 1)
    if n == 1:
        return x
    return TK.tk_mul(G.P, Kd, Dc, x, _tk_npow(Kd, Dc, x, n - 1))


def _e3_ev_tk(Kd, Dc, rho, env, ex):
    """Exact mirror of `Ex.ev (E3.ops (TK.ops P Kd D) rho) env (E3.sc ops TK.zero)`."""
    z0 = TK.tk_cst(G.P, False, 0)
    z1 = TK.tk_cst(G.P, False, 1)
    sc0 = (([], [], 0), z0, z0)
    def e3_add(a, b):
        return (TK.tk_add(a[0], b[0]), TK.tk_add(a[1], b[1]), TK.tk_add(a[2], b[2]))
    def e3_sub(a, b):
        return (TK.tk_sub(a[0], b[0]), TK.tk_sub(a[1], b[1]), TK.tk_sub(a[2], b[2]))
    def e3_neg(a):
        return (TK.tk_neg(a[0]), TK.tk_neg(a[1]), TK.tk_neg(a[2]))
    def e3_mul(a, b):
        m = lambda x, y: TK.tk_mul(G.P, Kd, Dc, x, y)
        c0 = TK.tk_add(m(a[0], b[0]), m(rho, TK.tk_add(m(a[1], b[2]), m(a[2], b[1]))))
        c1 = TK.tk_add(TK.tk_add(m(a[0], b[1]), m(a[1], b[0])), m(rho, m(a[2], b[2])))
        c2 = TK.tk_add(TK.tk_add(m(a[0], b[2]), m(a[1], b[1])), m(a[2], b[0]))
        return (c0, c1, c2)
    def e3_npow(a, n):
        if n == 0:
            return (z1, z0, z0)
        if n == 1:
            return a
        return e3_mul(a, e3_npow(a, n - 1))
    memo = {}
    def ev(e):
        r = memo.get(id(e))
        if r is not None and r[0] is e:
            return r[1]
        k = e[0]
        if k == "var":
            i = e[1]; out = env[i] if i < len(env) else sc0
        elif k == "cst":
            out = (TK.tk_cst(G.P, e[1], e[2]), z0, z0)
        elif k == "neg":
            out = e3_neg(ev(e[1]))
        elif k == "add":
            out = e3_add(ev(e[1]), ev(e[2]))
        elif k == "sub":
            out = e3_sub(ev(e[1]), ev(e[2]))
        elif k == "mul":
            out = e3_mul(ev(e[1]), ev(e[2]))
        elif k == "pow":
            out = e3_npow(ev(e[1]), e[2])
        else:
            raise ValueError(k)
        memo[id(e)] = (e, out)
        return out
    x = ev(ex)
    m = lambda a, b: TK.tk_mul(G.P, Kd, Dc, a, b)
    t0 = _tk_npow(Kd, Dc, x[0], 3)
    t1 = m(rho, _tk_npow(Kd, Dc, x[1], 3))
    t2 = m(_tk_npow(Kd, Dc, rho, 2), _tk_npow(Kd, Dc, x[2], 3))
    t3 = m(TK.tk_cst(G.P, False, 3), m(rho, m(x[0], m(x[1], x[2]))))
    return TK.tk_sub(TK.tk_add(TK.tk_add(t0, t1), t2), t3)


def eval_NX_TK_py(Kd, Dc, bmDc, sT):
    main_mms, _ = _get_mms_asts()
    z0 = TK.tk_cst(G.P, False, 0); z1 = TK.tk_cst(G.P, False, 1)
    rho = G.eval_rhoS(Kd, Dc, bmDc, sT)
    env = [
        (sT, z0, z0), (z0, z1, z0), (bmDc["mu2"], z0, z0), (bmDc["mu3"], z0, z0),
        (bmDc["A2"], z0, z0), (bmDc["A3"], z0, z0), (([], [], 0), z0, z0),
    ]
    return _e3_ev_tk(Kd, Dc, rho, env, main_mms)


def eval_NX_rev_TK_py(Kd, Dc, bmDc, rT):
    _, main_rev = _get_mms_asts()
    z0 = TK.tk_cst(G.P, False, 0); z1 = TK.tk_cst(G.P, False, 1)
    r3 = G.tk_cube(Kd, Dc, rT)
    rhoQ = TK.tk_neg(TK.tk_add(
        TK.tk_mul(G.P, Kd, Dc, bmDc["mu2"], bmDc["A2"]),
        TK.tk_mul(G.P, Kd, Dc, TK.tk_mul(G.P, Kd, Dc, bmDc["mu3"], bmDc["A3"]), r3)))
    env = [
        (rT, z0, z0), (z0, z1, z0), (bmDc["mu2"], z0, z0), (bmDc["mu3"], z0, z0),
        (bmDc["A2"], z0, z0), (bmDc["A3"], z0, z0), (([], [], 0), z0, z0),
    ]
    return _e3_ev_tk(Kd, Dc, rhoQ, env, main_rev)


def _tk_pow12(Kd, Dc, x):
    return G.tk_sq(Kd, Dc, G.tk_sq(Kd, Dc, G.tk_cube(Kd, Dc, x)))


def _tk_mul_i(Kd, Dc, x):
    return TK.tk_mul(G.P, Kd, Dc, TK.tk_ofPt((0, 0, 1 << G.P, 0)), x)


def _check_cauchy4_dft(Kd, Dc, radNat, v0, v1, v2, v3):
    rT = TK.tk_ofPt((radNat, 0, 0, 0))
    fourR4 = TK.tk_mul(G.P, Kd, Dc, TK.tk_cst(G.P, False, 4), G.tk_sq(Kd, Dc, G.tk_sq(Kd, Dc, rT)))
    iv1 = _tk_mul_i(Kd, Dc, v1); iv3 = _tk_mul_i(Kd, Dc, v3)
    d0 = TK.tk_sub(TK.tk_add(TK.tk_add(v0, v1), TK.tk_add(v2, v3)), fourR4)
    d1 = TK.tk_add(TK.tk_sub(TK.tk_sub(v0, iv1), v2), iv3)
    d2 = TK.tk_sub(TK.tk_add(TK.tk_sub(v0, v1), v2), v3)
    d3 = TK.tk_sub(TK.tk_sub(TK.tk_add(v0, iv1), v2), iv3)
    lhs = (G.cb_up(TK.tk_toCB(G.P, Dc, d0)) + G.cb_up(TK.tk_toCB(G.P, Dc, d1)) +
           G.cb_up(TK.tk_toCB(G.P, Dc, d2)) + G.cb_up(TK.tk_toCB(G.P, Dc, d3)))
    r2n = radNat * radNat
    return (lhs << (3 * G.P)) < (4 * r2n * r2n)


def try_cauchy4_smallV_leaf(uc, vc, hc, sg3, use_tv, ancs, deferred_rts, kd_c4=1):
    """Exact mirror of `C41PfaffCauchy4Ops.checkCauchy4SmallV` (`235_m` 4-root small-`v` cluster!)."""
    exp_anc = 116 if sg3 else 104
    if len(ancs) != exp_anc or len(deferred_rts) != 4:
        return None
    old_kd = G.Kd
    G.Kd = kd_c4
    try:
        if use_tv:
            u0p, v0p, dx, dy, Dc, bcc, bmc = G.build_base_tv(uc, vc, hc, sg3)
        else:
            u0p, v0p, dx, dy, Dc, bcc, bmc = G.build_base_uv(uc, vc, hc, sg3)
        bmDc = G.drop_base(Dc, bmc)
        a24 = G.tk_sq(kd_c4, Dc, G.tk_sq(kd_c4, Dc, bmDc["A2"]))
        m22 = G.tk_sq(kd_c4, Dc, bmDc["mu2"])
        if not G.cb_nz(TK.tk_toCB(G.P, Dc, TK.tk_sub(a24, m22))):
            return None
        zTs = []
        for (au0, av0, a_sC, a_radS, _) in ancs:
            if a_sC[1]:
                return None
            sh = shift_poly_lean(G.K, Dc, a_sC, pt_sub(u0p, au0), pt_sub(v0p, av0))
            if sh[1]:
                return None
            zTs.append(G.drop_order(kd_c4, Dc, (sh[0], [], a_radS + sh[2])))
        s0_c = sum(rt[0] for rt in deferred_rts) / 4
        s0_pt = pt_of_mpc(s0_c)
        s0T = TK.tk_ofPt(s0_pt)
        c120T = eval_NX_rev_TK_py(kd_c4, Dc, bmDc, ([], [], 0))
        b0 = base_mode_num(uc, vc, sg3, use_tv)
        sg3s = -1 if sg3 else 1
        max_sp = max(float(abs(rt[0] - s0_c)) for rt in deferred_rts)
        radii = [r for r in (0.015, 0.025, 0.04, 0.06, 0.08, 0.12) if r > max_sp * 1.8]
        if not radii:
            radii = [max_sp * 2.5, max_sp * 4.0]
        for R_f in radii:
            radS = G.fx(mp.mpf(str(R_f)))
            if radS <= 0:
                continue
            rT = TK.tk_ofPt((radS, 0, 0, 0)); irT = TK.tk_ofPt((0, 0, radS, 0))
            sks = [TK.tk_add(s0T, rT), TK.tk_add(s0T, irT), TK.tk_sub(s0T, rT), TK.tk_sub(s0T, irT)]
            inv_cands = []; qs = []
            ok_dft = True
            for sk in sks:
                pAnc = TK.tk_cst(G.P, False, 1)
                for z in reversed(zTs):
                    pAnc = TK.tk_mul(G.P, kd_c4, Dc, TK.tk_sub(sk, z), pAnc)
                if sg3:
                    pAll = pAnc
                else:
                    pAll = TK.tk_mul(G.P, kd_c4, Dc, _tk_pow12(kd_c4, Dc, TK.tk_sub(sk, bmDc["a3OverA2"])), pAnc)
                den = TK.tk_mul(G.P, kd_c4, Dc, c120T, pAll)
                ic = G.make_inv_cand(kd_c4, Dc, den)
                id_tk = G.cert_inv(kd_c4, Dc, den, ic)
                if id_tk is None:
                    ok_dft = False; break
                inv_cands.append(ic)
                qs.append(TK.tk_mul(G.P, kd_c4, Dc, eval_NX_TK_py(kd_c4, Dc, bmDc, sk), id_tk))
            if not ok_dft:
                continue
            if not _check_cauchy4_dft(kd_c4, Dc, radS, qs[0], qs[1], qs[2], qs[3]):
                continue
            sBox = (s0T[0], [], radS)
            upRho = G.cb_up(TK.tk_toCB(G.P, Dc, G.eval_rhoS(kd_c4, Dc, bmDc, sBox)))
            target = upRho << (2 * G.P)
            radV = 1 if target == 0 else int(mp.ceil(mp.cbrt(mp.mpf(target)))) + 4
            while radV ** 3 < target:
                radV += 1
            vBox = ([], [], radV)
            T12B = G.eval_T12(kd_c4, Dc, bmDc, sBox, vBox)
            T13B = G.eval_T13(kd_c4, Dc, bmDc, vBox)
            T23B = G.eval_T23(kd_c4, Dc, bmDc, sBox)
            u12Cand = G.make_rsqrt_cand(kd_c4, T12B, 1 / mp.sqrt((1 - b0["A2"]) * (b0["A2"] * s0_c ** 2)))
            u13Cand = G.make_rsqrt_cand(kd_c4, T13B, 1 / mp.sqrt(sg3s * (1 - b0["A3"]) * b0["A3"]))
            u23Cand = G.make_rsqrt_cand(kd_c4, T23B, 1 / mp.sqrt(sg3s * (b0["A2"] - b0["A3"]) * (b0["A3"] - b0["A2"] * s0_c ** 2)))
            u12B = G.cert_rsqrt(kd_c4, Dc, T12B, u12Cand)
            u13B = G.cert_rsqrt(kd_c4, Dc, T13B, u13Cand)
            u23B = G.cert_rsqrt(kd_c4, Dc, T23B, u23Cand)
            if None in (u12B, u13B, u23B):
                continue
            n3c = G.tk_conj(G.eval_N3h(kd_c4, Dc, bmDc, sBox, vBox))
            ok_k1 = True
            for a in (u12B, TK.tk_neg(u12B)):
                for b in (u13B, TK.tk_neg(u13B)):
                    n5 = G.eval_N5h(kd_c4, Dc, bmDc, sBox, vBox, a, b, u23B)
                    if not G.cb_imNz(TK.tk_toCB(G.P, Dc, TK.tk_mul(G.P, kd_c4, Dc, n5, n3c))):
                        ok_k1 = False; break
                if not ok_k1:
                    break
            if not ok_k1:
                continue
            fc = dict(bc=bcc, s0=s0_pt, radS=radS,
                      invDen0=inv_cands[0], invDen1=inv_cands[1], invDen2=inv_cands[2], invDen3=inv_cands[3],
                      radV=radV, u12Cand=u12Cand, u13Cand=u13Cand, u23Cand=u23Cand)
            return dict(kind="cauchy4_smallV", kd=kd_c4, u0=u0p, v0=v0p, dx=dx, dy=dy, fc=fc, R_f=R_f, radV_f=radV / float(G.ONE))
        return None
    finally:
        G.Kd = old_kd


def try_cauchy4_largeS_leaf(uc, vc, hc, sg3, use_tv, ancs, deferred_rts, kd_c4=1):
    """Exact mirror of `C41PfaffLargeSHoldOps.checkCauchy4LargeSHold` (`125_m` 4-root large-`s` cluster, works right on `A2^4 = mu2^2`!)."""
    exp_anc = 116 if sg3 else 104
    if len(ancs) != exp_anc or len(deferred_rts) != 4:
        return None
    old_kd = G.Kd
    G.Kd = kd_c4
    try:
        if use_tv:
            u0p, v0p, dx, dy, Dc, bcc, bmc = G.build_base_tv(uc, vc, hc, sg3)
        else:
            u0p, v0p, dx, dy, Dc, bcc, bmc = G.build_base_uv(uc, vc, hc, sg3)
        bmDc = G.drop_base(Dc, bmc)
        zTs = []
        for (au0, av0, a_sC, a_radS, _) in ancs:
            if a_sC[1]:
                return None
            sh = shift_poly_lean(G.K, Dc, a_sC, pt_sub(u0p, au0), pt_sub(v0p, av0))
            if sh[1]:
                return None
            zTs.append(G.drop_order(kd_c4, Dc, (sh[0], [], a_radS + sh[2])))
        c0T = eval_NX_TK_py(kd_c4, Dc, bmDc, ([], [], 0))
        pZ0 = TK.tk_cst(G.P, False, 1)
        for z in reversed(zTs):
            pZ0 = TK.tk_mul(G.P, kd_c4, Dc, z, pZ0)
        pZT = pZ0 if sg3 else TK.tk_mul(G.P, kd_c4, Dc, _tk_pow12(kd_c4, Dc, bmDc["a3OverA2"]), pZ0)
        b0 = base_mode_num(uc, vc, sg3, use_tv)
        sg3s = -1 if sg3 else 1
        one = TK.tk_cst(G.P, False, 1)
        sg3T = TK.tk_cst(G.P, True, 1) if sg3 else one
        max_r = max(float(abs(1 / rt[0])) for rt in deferred_rts)
        radii = [r for r in (0.025, 0.04, 0.06, 0.08, 0.12) if r > max_r * 1.6]
        if not radii:
            radii = [max_r * 2.5, max_r * 4.0]
        for R_f in radii:
            radR = G.fx(mp.mpf(str(R_f)))
            if radR <= 0:
                continue
            rT = TK.tk_ofPt((radR, 0, 0, 0)); irT = TK.tk_ofPt((0, 0, radR, 0))
            rks = [rT, irT, TK.tk_neg(rT), TK.tk_neg(irT)]
            inv_cands = []; qs = []
            ok_dft = True
            for rk in rks:
                pA = TK.tk_cst(G.P, False, 1)
                for z in reversed(zTs):
                    pA = TK.tk_mul(G.P, kd_c4, Dc, TK.tk_sub(TK.tk_mul(G.P, kd_c4, Dc, rk, z), one), pA)
                if sg3:
                    pAll = pA
                else:
                    pAll = TK.tk_mul(G.P, kd_c4, Dc, _tk_pow12(kd_c4, Dc, TK.tk_sub(TK.tk_mul(G.P, kd_c4, Dc, rk, bmDc["a3OverA2"]), one)), pA)
                den = TK.tk_mul(G.P, kd_c4, Dc, c0T, pAll)
                ic = G.make_inv_cand(kd_c4, Dc, den)
                id_tk = G.cert_inv(kd_c4, Dc, den, ic)
                if id_tk is None:
                    ok_dft = False; break
                inv_cands.append(ic)
                qs.append(TK.tk_mul(G.P, kd_c4, Dc, TK.tk_mul(G.P, kd_c4, Dc, pZT, eval_NX_rev_TK_py(kd_c4, Dc, bmDc, rk)), id_tk))
            if not ok_dft:
                continue
            if not _check_cauchy4_dft(kd_c4, Dc, radR, qs[0], qs[1], qs[2], qs[3]):
                continue
            rBox = ([], [], radR)
            r2 = G.tk_sq(kd_c4, Dc, rBox); r3 = G.tk_cube(kd_c4, Dc, rBox)
            rhoQ = TK.tk_neg(TK.tk_add(TK.tk_mul(G.P, kd_c4, Dc, bmDc["mu2"], bmDc["A2"]),
                                       TK.tk_mul(G.P, kd_c4, Dc, TK.tk_mul(G.P, kd_c4, Dc, bmDc["mu3"], bmDc["A3"]), r3)))
            t23r = TK.tk_mul(G.P, kd_c4, Dc, TK.tk_mul(G.P, kd_c4, Dc, sg3T, TK.tk_sub(bmDc["A2"], bmDc["A3"])),
                             TK.tk_sub(TK.tk_mul(G.P, kd_c4, Dc, bmDc["A3"], r2), bmDc["A2"]))
            q0_num = mp.cbrt(-(b0["mu2"] * b0["A2"]))
            qCand = G.make_cbrt_cand(kd_c4, rhoQ, q0_num)
            q0B = G.cert_cbrt(kd_c4, Dc, rhoQ, qCand)
            u23rCand = G.make_rsqrt_cand(kd_c4, t23r, 1 / mp.sqrt(sg3s * (b0["A2"] - b0["A3"]) * (-b0["A2"])))
            u23rB = G.cert_rsqrt(kd_c4, Dc, t23r, u23rCand)
            if q0B is None or u23rB is None:
                continue
            u23B = TK.tk_mul(G.P, kd_c4, Dc, rBox, u23rB)
            omgT, omg2T = G.tk_omg(), G.tk_omg2()
            q_branches = [q0B, TK.tk_mul(G.P, kd_c4, Dc, omgT, q0B), TK.tk_mul(G.P, kd_c4, Dc, omg2T, q0B)]
            q_nums = [q0_num, G.W1C * q0_num, (G.W1C ** 2) * q0_num]
            br_cands = {}
            a2_3 = G.tk_cube(kd_c4, Dc, bmDc["a2"]); a3_3 = G.tk_cube(kd_c4, Dc, bmDc["a3"])
            t23_term = TK.tk_mul(G.P, kd_c4, Dc, TK.tk_mul(G.P, kd_c4, Dc, a2_3, a3_3), G.tk_cube(kd_c4, Dc, u23B))
            uM_tk = TK.tk_add(TK.tk_add(TK.tk_mul(G.P, kd_c4, Dc, bmDc["w1"], bmDc["w2"]),
                                        TK.tk_mul(G.P, kd_c4, Dc, bmDc["w1"], bmDc["w3"])),
                              TK.tk_mul(G.P, kd_c4, Dc, bmDc["w2"], bmDc["w3"]))
            w3_2 = G.tk_sq(kd_c4, Dc, bmDc["w3"])
            c9 = TK.tk_cst(G.P, False, 9); c24 = TK.tk_cst(G.P, False, 24)
            def _eval_hold_ls(q2_, a12_, a13r_, a23r_, n3r_, n5r_):
                tm1 = TK.tk_mul(G.P, kd_c4, Dc, TK.tk_neg(TK.tk_mul(G.P, kd_c4, Dc, bmDc["A3"], TK.tk_sub(one, bmDc["A2"]))),
                                TK.tk_mul(G.P, kd_c4, Dc, a2_3, G.tk_cube(kd_c4, Dc, a12_)))
                tm2 = TK.tk_mul(G.P, kd_c4, Dc, TK.tk_mul(G.P, kd_c4, Dc, bmDc["A2"], TK.tk_sub(one, bmDc["A3"])),
                                TK.tk_mul(G.P, kd_c4, Dc, a3_3, G.tk_cube(kd_c4, Dc, a13r_)))
                tm3 = TK.tk_mul(G.P, kd_c4, Dc, TK.tk_sub(bmDc["A3"], bmDc["A2"]),
                                TK.tk_mul(G.P, kd_c4, Dc, TK.tk_mul(G.P, kd_c4, Dc, a2_3, a3_3), G.tk_cube(kd_c4, Dc, a23r_)))
                z1 = TK.tk_mul(G.P, kd_c4, Dc, bmDc["w3"], TK.tk_add(TK.tk_add(tm1, tm2), tm3))
                c1r = TK.tk_add(TK.tk_add(TK.tk_mul(G.P, kd_c4, Dc, bmDc["w1"], r2),
                                          TK.tk_mul(G.P, kd_c4, Dc, bmDc["w2"], TK.tk_mul(G.P, kd_c4, Dc, q2_, r2))),
                                TK.tk_mul(G.P, kd_c4, Dc, bmDc["w3"], q2_))
                n3rc = G.tk_conj(n3r_)
                e3r = TK.tk_mul(G.P, kd_c4, Dc, G.tk_cube(kd_c4, Dc, c1r),
                                TK.tk_mul(G.P, kd_c4, Dc, G.tk_sq(kd_c4, Dc, z1), G.tk_sq(kd_c4, Dc, n3rc)))
                e3re = G.tk_re(e3r)
                Rh = G.tk_normSq(kd_c4, Dc, n3r_)
                Qh = G.tk_re(TK.tk_mul(G.P, kd_c4, Dc, n5r_, n3rc))
                Sh = G.tk_normSq(kd_c4, Dc, n5r_)
                w3Q = TK.tk_mul(G.P, kd_c4, Dc, bmDc["w3"], Qh)
                lhs = TK.tk_mul(G.P, kd_c4, Dc, e3re, TK.tk_add(Rh, TK.tk_mul(G.P, kd_c4, Dc, c9, w3Q)))
                rhsB = TK.tk_add(TK.tk_add(TK.tk_mul(G.P, kd_c4, Dc, uM_tk, Rh), TK.tk_mul(G.P, kd_c4, Dc, c9, w3Q)),
                                 TK.tk_mul(G.P, kd_c4, Dc, c24, TK.tk_mul(G.P, kd_c4, Dc, w3_2, Sh)))
                return TK.tk_sub(lhs, G.tk_cube(kd_c4, Dc, rhsB))
            ok_br = True
            for m_idx, (qB, qn) in enumerate(zip(q_branches, q_nums)):
                q2 = G.tk_sq(kd_c4, Dc, qB)
                t12r = TK.tk_mul(G.P, kd_c4, Dc, TK.tk_sub(one, bmDc["A2"]), TK.tk_sub(bmDc["A2"], q2))
                t13r = TK.tk_mul(G.P, kd_c4, Dc, TK.tk_mul(G.P, kd_c4, Dc, sg3T, TK.tk_sub(one, bmDc["A3"])),
                                 TK.tk_sub(TK.tk_mul(G.P, kd_c4, Dc, bmDc["A3"], r2), q2))
                c12r = G.make_rsqrt_cand(kd_c4, t12r, 1 / mp.sqrt((1 - b0["A2"]) * (b0["A2"] - qn ** 2)))
                c13r = G.make_rsqrt_cand(kd_c4, t13r, 1 / mp.sqrt(sg3s * (1 - b0["A3"]) * (-qn ** 2)))
                u12rB = G.cert_rsqrt(kd_c4, Dc, t12r, c12r)
                u13rB = G.cert_rsqrt(kd_c4, Dc, t13r, c13r)
                if u12rB is None or u13rB is None:
                    ok_br = False; break
                u13B = TK.tk_mul(G.P, kd_c4, Dc, rBox, u13rB)
                q3 = G.tk_cube(kd_c4, Dc, qB)
                n3r = TK.tk_mul(G.P, kd_c4, Dc, TK.tk_neg(bmDc["A2"]), TK.tk_sub(q3, one))
                n3c = G.tk_conj(n3r)
                for a12 in (u12rB, TK.tk_neg(u12rB)):
                    for (a13r, a13) in ((u13rB, u13B), (TK.tk_neg(u13rB), TK.tk_neg(u13B))):
                        t12_t = TK.tk_mul(G.P, kd_c4, Dc, TK.tk_mul(G.P, kd_c4, Dc, q3, a2_3), G.tk_cube(kd_c4, Dc, a12))
                        t13_t = TK.tk_mul(G.P, kd_c4, Dc, TK.tk_mul(G.P, kd_c4, Dc, q3, a3_3), G.tk_cube(kd_c4, Dc, a13))
                        n5r = TK.tk_add(TK.tk_add(TK.tk_mul(G.P, kd_c4, Dc, TK.tk_mul(G.P, kd_c4, Dc, bmDc["A2"], bmDc["A3"]), TK.tk_sub(t12_t, t13_t)),
                                                  TK.tk_mul(G.P, kd_c4, Dc, bmDc["A2"], TK.tk_sub(t13_t, t23_term))),
                                        TK.tk_mul(G.P, kd_c4, Dc, bmDc["A3"], TK.tk_sub(t23_term, t12_t)))
                        n53 = TK.tk_mul(G.P, kd_c4, Dc, n5r, n3c)
                        if G.cb_imNz(TK.tk_toCB(G.P, Dc, n53)):
                            continue
                        ok_pos = (G.cb_reNeg(TK.tk_toCB(G.P, Dc, n53)) or
                                  G.cb_reNeg(TK.tk_toCB(G.P, Dc, _eval_hold_ls(q2, a12, a13r, u23rB, n3r, n5r))))
                        ok_neg = (G.cb_reNeg(TK.tk_toCB(G.P, Dc, TK.tk_neg(n53))) or
                                  G.cb_reNeg(TK.tk_toCB(G.P, Dc, _eval_hold_ls(q2, TK.tk_neg(a12), TK.tk_neg(a13r), TK.tk_neg(u23rB), n3r, TK.tk_neg(n5r)))))
                        if not (ok_pos and ok_neg):
                            ok_br = False; break
                    if not ok_br:
                        break
                if not ok_br:
                    break
                br_cands[f"u12r_m{m_idx}"] = c12r; br_cands[f"u13r_m{m_idx}"] = c13r
            if not ok_br:
                continue
            fc = dict(bc=bcc, radR=radR,
                      invDen0=inv_cands[0], invDen1=inv_cands[1], invDen2=inv_cands[2], invDen3=inv_cands[3],
                      qCand=qCand, u23rCand=u23rCand, **br_cands)
            return dict(kind="cauchy4_largeS", kd=kd_c4, u0=u0p, v0=v0p, dx=dx, dy=dy, fc=fc, R_f=R_f)
        return None
    finally:
        G.Kd = old_kd


def try_cauchy4_fresh_leaf(uc, vc, hc, sg3, use_tv, coarse_ancs, deferred_rts, mode, kd_c4=1):
    """Re-certify 104/116 simple roots fresh at `(uc, vc, hc)` then apply `cauchy4_smallV` or `cauchy4_largeS`!"""
    exp_anc = 116 if sg3 else 104
    if len(coarse_ancs) != exp_anc or len(deferred_rts) != 4:
        return None
    old_kd = G.Kd
    G.Kd = kd_c4
    try:
        if use_tv:
            u0p, v0p, dx, dy, Dc, bcc, bmc = G.build_base_tv(uc, vc, hc, sg3)
        else:
            u0p, v0p, dx, dy, Dc, bcc, bmc = G.build_base_uv(uc, vc, hc, sg3)
        bmDc = G.drop_base(Dc, bmc)
        b0 = base_mode_num(uc, vc, sg3, use_tv)
        simple_rts = polish_anc_roots_at(uc, vc, sg3, use_tv, coarse_ancs)
        if simple_rts is None or len(simple_rts) != exp_anc:
            return None
        u_f, v_f, h_f = float(uc), float(vc), float(hc)
        GB_f = [base_mode_f(u_f + float(gu) * h_f, v_f + float(gv) * h_f, sg3, use_tv) for gu, gv in G.GRID]
        polish_fn = lambda gu, gv: base_mode_num(uc + gu * hc, vc + gv * hc, sg3, use_tv)
        fresh_ccs = []
        for rt in simple_rts:
            cc, why = build_class_cert_prod(Dc, bmc, bmDc, hc, rt, GB_f, b0, polish_bn_fn=polish_fn, cap_rad=False)
            if cc is None:
                return None
            if not sg3:
                if not G.cb_nz(TK.tk_toCB(G.P, Dc, TK.tk_sub((cc["sC"][0], [], cc["radS"]), bmc["a3OverA2"]))):
                    return None
            fresh_ccs.append(cc)
        for i in range(len(fresh_ccs)):
            for j in range(i + 1, len(fresh_ccs)):
                c1, c2 = fresh_ccs[i], fresh_ccs[j]
                sep = G.distInf(TK.cen(c1["sC"]), TK.cen(c2["sC"])) - TK.cbRad(G.P, Dc, TK.tk_sub(c1["sC"], c2["sC"]))
                if not (c1["radS"] + c2["radS"] < sep):
                    return None
        fresh_ancs = [(u0p, v0p, cc["sC"], cc["radS"], cb_grow(TK.tk_toCB(G.P, Dc, cc["sC"]), cc["radS"])) for cc in fresh_ccs]
        c4 = (try_cauchy4_smallV_leaf(uc, vc, hc, sg3, use_tv, fresh_ancs, deferred_rts, kd_c4=kd_c4) if mode == "smallV"
              else try_cauchy4_largeS_leaf(uc, vc, hc, sg3, use_tv, fresh_ancs, deferred_rts, kd_c4=kd_c4))
        if c4 is None:
            return None
        return dict(
            kind="reset_accept_fold2", kd=kd_c4, u0=u0p, v0=v0p, dx=dx, dy=dy,
            do_d4=False, d9=None, bc=bcc, passed=fresh_ccs, f2_child=c4,
        )
    finally:
        G.Kd = old_kd


def try_fold1_fresh_leaf(uc, vc, hc, sg3, use_tv, coarse_ancs, mode, kd_f1=1):
    """Re-certify 107/119 simple roots fresh at `(uc, vc, hc)` then apply `fold1_smallV` or `fold1_largeS`!"""
    exp_anc = 119 if sg3 else 107
    if len(coarse_ancs) != exp_anc:
        return None
    old_kd = G.Kd
    G.Kd = kd_f1
    try:
        if use_tv:
            u0p, v0p, dx, dy, Dc, bcc, bmc = G.build_base_tv(uc, vc, hc, sg3)
        else:
            u0p, v0p, dx, dy, Dc, bcc, bmc = G.build_base_uv(uc, vc, hc, sg3)
        bmDc = G.drop_base(Dc, bmc)
        b0 = base_mode_num(uc, vc, sg3, use_tv)
        simple_rts = polish_anc_roots_at(uc, vc, sg3, use_tv, coarse_ancs)
        if simple_rts is None or len(simple_rts) != exp_anc:
            return None
        u_f, v_f, h_f = float(uc), float(vc), float(hc)
        GB_f = [base_mode_f(u_f + float(gu) * h_f, v_f + float(gv) * h_f, sg3, use_tv) for gu, gv in G.GRID]
        polish_fn = lambda gu, gv: base_mode_num(uc + gu * hc, vc + gv * hc, sg3, use_tv)
        fresh_ccs = []
        for rt in simple_rts:
            cc, why = build_class_cert_prod(Dc, bmc, bmDc, hc, rt, GB_f, b0, polish_bn_fn=polish_fn, cap_rad=False)
            if cc is None:
                return None
            if not sg3:
                if not G.cb_nz(TK.tk_toCB(G.P, Dc, TK.tk_sub((cc["sC"][0], [], cc["radS"]), bmc["a3OverA2"]))):
                    return None
            fresh_ccs.append(cc)
        for i in range(len(fresh_ccs)):
            for j in range(i + 1, len(fresh_ccs)):
                c1, c2 = fresh_ccs[i], fresh_ccs[j]
                sep = G.distInf(TK.cen(c1["sC"]), TK.cen(c2["sC"])) - TK.cbRad(G.P, Dc, TK.tk_sub(c1["sC"], c2["sC"]))
                if not (c1["radS"] + c2["radS"] < sep):
                    return None
        fresh_ancs = [(u0p, v0p, cc["sC"], cc["radS"], cb_grow(TK.tk_toCB(G.P, Dc, cc["sC"]), cc["radS"])) for cc in fresh_ccs]
        f1 = try_fold1_smallV_leaf(uc, vc, hc, sg3, use_tv, fresh_ancs, kd_f1=kd_f1) if mode == "smallV" else try_fold1_largeS_leaf(uc, vc, hc, sg3, use_tv, fresh_ancs, kd_f1=kd_f1)
        if f1 is None:
            return None
        return dict(
            kind="reset_accept_fold2", kd=kd_f1, u0=u0p, v0=v0p, dx=dx, dy=dy,
            do_d4=False, d9=None, bc=bcc, passed=fresh_ccs, f2_child=f1,
        )
    finally:
        G.Kd = old_kd


def try_reset_done_leaf(uc, vc, hc, sg3, use_tv, ancs, rts, kd_rs=2):
    """Forget coarse depth-0 `ancs` via `boxCovered_reset_ancs` and certify all 108/120 classes fresh at `(uc, vc, hc)`!"""
    exp_n = 120 if sg3 else 108
    old_kd = G.Kd
    G.Kd = kd_rs
    try:
        if use_tv:
            u0p, v0p, dx, dy, Dc, bcc, bmc = G.build_base_tv(uc, vc, hc, sg3)
        else:
            u0p, v0p, dx, dy, Dc, bcc, bmc = G.build_base_uv(uc, vc, hc, sg3)
        bmDc = G.drop_base(Dc, bmc)
        b0 = base_mode_num(uc, vc, sg3, use_tv)
        anc_rts = polish_anc_roots_at(uc, vc, sg3, use_tv, ancs) if ancs else []
        if anc_rts is None or len(anc_rts) + len(rts) != exp_n:
            all_rts = find_all_roots_universal(b0, use_tv=use_tv)
        else:
            all_rts = list(rts) + anc_rts
        u_f, v_f, h_f = float(uc), float(vc), float(hc)
        GB_f = [base_mode_f(u_f + float(gu) * h_f, v_f + float(gv) * h_f, sg3, use_tv) for gu, gv in G.GRID]
        polish_fn = lambda gu, gv: base_mode_num(uc + gu * hc, vc + gv * hc, sg3, use_tv)
        fresh_ccs = []
        for rt in all_rts:
            cc, why = build_class_cert_prod(Dc, bmc, bmDc, hc, rt, GB_f, b0, polish_bn_fn=polish_fn, cap_rad=False)
            if cc is None:
                return None
            if not sg3:
                if not G.cb_nz(TK.tk_toCB(G.P, Dc, TK.tk_sub((cc["sC"][0], [], cc["radS"]), bmc["a3OverA2"]))):
                    return None
            fresh_ccs.append(cc)
        for i in range(len(fresh_ccs)):
            for j in range(i + 1, len(fresh_ccs)):
                c1, c2 = fresh_ccs[i], fresh_ccs[j]
                sep = G.distInf(TK.cen(c1["sC"]), TK.cen(c2["sC"])) - TK.cbRad(G.P, Dc, TK.tk_sub(c1["sC"], c2["sC"]))
                if not (c1["radS"] + c2["radS"] < sep):
                    return None
        return dict(
            kind="reset_accept_done", kd=kd_rs, u0=u0p, v0=v0p, dx=dx, dy=dy,
            do_d4=False, d9=None, bc=bcc, passed=fresh_ccs, has_children=False,
        )
    finally:
        G.Kd = old_kd


def try_fold2_fresh_leaf(uc, vc, hc, sg3, use_tv, coarse_ancs, hint_rts, kd_f2=1):
    """Re-certify the 118/106 simple roots fresh at `(uc, vc, hc)` (`radS ~ 10^-14`, `Kd = kd_f2`),
    then run `try_fold2_leaf` with zero ancestor error accumulation!"""
    exp_anc = 118 if sg3 else 106
    if len(coarse_ancs) != exp_anc:
        return None
    old_kd = G.Kd
    G.Kd = kd_f2
    try:
        if use_tv:
            u0p, v0p, dx, dy, Dc, bcc, bmc = G.build_base_tv(uc, vc, hc, sg3)
        else:
            u0p, v0p, dx, dy, Dc, bcc, bmc = G.build_base_uv(uc, vc, hc, sg3)
        bmDc = G.drop_base(Dc, bmc)
        b0 = base_mode_num(uc, vc, sg3, use_tv)
        simple_rts = polish_anc_roots_at(uc, vc, sg3, use_tv, coarse_ancs)
        if simple_rts is None or len(simple_rts) != exp_anc:
            return None
        u_f, v_f, h_f = float(uc), float(vc), float(hc)
        GB_f = [base_mode_f(u_f + float(gu) * h_f, v_f + float(gv) * h_f, sg3, use_tv) for gu, gv in G.GRID]
        polish_fn = lambda gu, gv: base_mode_num(uc + gu * hc, vc + gv * hc, sg3, use_tv)
        fresh_ccs = []
        for rt in simple_rts:
            cc, why = build_class_cert_prod(Dc, bmc, bmDc, hc, rt, GB_f, b0, polish_bn_fn=polish_fn, cap_rad=False)
            if cc is None:
                return None
            if not sg3:
                if not G.cb_nz(TK.tk_toCB(G.P, Dc, TK.tk_sub((cc["sC"][0], [], cc["radS"]), bmc["a3OverA2"]))):
                    return None
            fresh_ccs.append(cc)
        for i in range(len(fresh_ccs)):
            for j in range(i + 1, len(fresh_ccs)):
                c1, c2 = fresh_ccs[i], fresh_ccs[j]
                sep = G.distInf(TK.cen(c1["sC"]), TK.cen(c2["sC"])) - TK.cbRad(G.P, Dc, TK.tk_sub(c1["sC"], c2["sC"]))
                if not (c1["radS"] + c2["radS"] < sep):
                    return None
        fresh_ancs = [(u0p, v0p, cc["sC"], cc["radS"], cb_grow(TK.tk_toCB(G.P, Dc, cc["sC"]), cc["radS"])) for cc in fresh_ccs]
        f2 = try_fold2_leaf(uc, vc, hc, sg3, use_tv, fresh_ancs, hint_rts, kd_f2=kd_f2)
        if f2 is None:
            return None
        return dict(
            kind="reset_accept_fold2", kd=kd_f2, u0=u0p, v0=v0p, dx=dx, dy=dy,
            do_d4=False, d9=None, bc=bcc, passed=fresh_ccs, f2_child=f2,
        )
    finally:
        G.Kd = old_kd


def refine_roots_cont(u_from, v_from, u_to, v_to, sg3, use_tv, prev_roots):
    bn = base_mode_num(u_to, v_to, sg3, use_tv)
    out = []
    for rt in prev_roots:
        sc, vc_, u12c, u13c, u23c = (complex(x) for x in rt)
        for st in range(1, 9):
            u_s = float(u_from) + (float(u_to) - float(u_from)) * st / 8.0
            v_s = float(v_from) + (float(v_to) - float(v_from)) * st / 8.0
            bf = base_mode_f(u_s, v_s, sg3, use_tv)
            for _ in range(8):
                rho = -(bf[0] * bf[4] * sc ** 3 + bf[1] * bf[5])
                u_ = cpow(rho, 1.0 / 3.0)
                vc_ = min([u_ * W1_F ** k for k in range(3)], key=lambda z: abs(z - vc_))
                Ew, dEw, u12c, u13c, u23c = eval_f(sc, vc_, *bf, u12c, u13c, u23c)
                if abs(dEw) > 1e-18:
                    sc -= Ew / dEw
                if abs(Ew) < 1e-13 * max(1.0, abs(dEw)):
                    break
        sc, vc_, u12c, u13c, u23c = (mp.mpc(x) for x in (sc, vc_, u12c, u13c, u23c))
        for _ in range(4):
            u_ = mp.cbrt(-(bn["mu2"] * bn["A2"] * sc ** 3 + bn["mu3"] * bn["A3"]))
            vc_ = min([u_ * G.W1C ** k for k in range(3)], key=lambda z: abs(z - vc_))
            Ew, dEw, u12c, u13c, u23c = G.eval_num(
                sc, vc_, bn["mu2"], bn["mu3"], bn["a2"], bn["a3"], bn["A2"], bn["A3"], sg3, u12c, u13c, u23c)
            if abs(dEw) > 1e-25:
                sc -= Ew / dEw
        out.append((sc, vc_, u12c, u13c, u23c))
    return out


def resync_missing_roots(uc, vc, sg3, use_tv, ancs):
    """Exact root resync at `(uc, vc)`: finds all 108/120 roots and removes `ancs` by 1-to-1 nearest match."""
    bn = base_mode_num(uc, vc, sg3, use_tv)
    all_rts = find_all_roots_universal(bn, use_tv=use_tv)
    anc_vals = []
    for (au0, av0, a_sC, _, _) in ancs:
        dx = uc - mp.mpf(au0[0] - au0[1]) / G.ONE
        dy = vc - mp.mpf(av0[0] - av0[1]) / G.ONE
        val = mp.mpc(0)
        for d, row in enumerate(a_sC[0]):
            for j, pt in enumerate(row):
                val += pt_to_mpc(pt) * (dx ** (d - j)) * (dy ** j)
        anc_vals.append(val)
    used = set()
    for av in anc_vals:
        best_i = min((i for i in range(len(all_rts)) if i not in used), key=lambda i: abs(all_rts[i][0] - av))
        used.add(best_i)
    return [all_rts[i] for i in range(len(all_rts)) if i not in used]


# ---------------------------------------------------------------------------
# 4. Adaptive Tree Solver
# ---------------------------------------------------------------------------
def solve_adaptive_tile(u0, v0, h0, sg3, use_tv, max_depth=5):
    t_start = time.time()
    stats = dict(leaves=0, swap12_leaves=0, fold2_leaves=0, pruned_r2n1=0, pruned_a3=0, nodes=0,
                 by_depth=Counter(), verdicts=Counter(), shifts=0)
    node_id_box = [0]

    def next_id():
        nid = node_id_box[0]
        node_id_box[0] += 1
        return nid

    bn0 = base_mode_num(u0, v0, sg3, use_tv)
    roots0 = find_all_roots_universal(bn0, use_tv=use_tv)
    print(f"[SOLVE] Root ({float(u0):+.6f},{float(v0):+.6f}) h=2^-{int(-mp.log(h0,2))} sg3={sg3} tv={use_tv}: {len(roots0)} roots found ({time.time()-t_start:.1f}s)", flush=True)

    def rec(uc, vc, hc, rts, ancs, anc_node_ids, need_d4, need_d9, depth):
        nid = next_id()
        stats["nodes"] += 1
        u0p = pt_of_mpf(uc); v0p = pt_of_mpf(vc)
        dx = G.fx(hc); dy = G.fx(hc)
        Dc = (dx, dy, [])
        # Per-depth Kd: Kd=3 at coarse depth 0..1 (h=2^-6..2^-7), Kd=2 at depth >= 2 (h <= 2^-8, 2x faster in Lean!)
        kd_here = 3 if depth <= 1 else 2
        G.Kd = kd_here

        # 1. Vacuous R2 > 1 / N1 <= 0 pruning (0 classes!)
        if check_outside_R2N1_lean(use_tv, sg3, u0p, v0p, Dc):
            stats["pruned_r2n1"] += 1
            return dict(nid=nid, kind="outside_r2n1", u0=u0p, v0=v0p, dx=dx, dy=dy,
                        need_d4=need_d4, need_d9=need_d9, anc_ids=list(anc_node_ids))

        # 2. Build base model
        base_ok = True
        try:
            if use_tv:
                u0p, v0p, dx, dy, Dc, bcc, bmc = G.build_base_tv(uc, vc, hc, sg3)
            else:
                u0p, v0p, dx, dy, Dc, bcc, bmc = G.build_base_uv(uc, vc, hc, sg3)
        except AssertionError:
            base_ok = False

        if not base_ok:
            assert depth < max_depth, f"Base failed at max_depth={depth} ({float(uc)},{float(vc)})"
            hc2 = hc / 2
            children = []
            for du in (-1, +1):
                for dv in (-1, +1):
                    u_c, v_c = uc + du * hc2, vc + dv * hc2
                    children.append(rec(
                        u_c, v_c, hc2,
                        refine_roots_cont(uc, vc, u_c, v_c, sg3, use_tv, rts),
                        ancs, anc_node_ids, need_d4, need_d9, depth + 1))
            return dict(nid=nid, kind="split", u0=u0p, v0=v0p, dx=dx, dy=dy, dx2=dx // 2, dy2=dy // 2,
                        need_d4=need_d4, need_d9=need_d9, anc_ids=list(anc_node_ids), children=children)

        # 3. Vacuous |A3|^2 > |A2|^2 pruning (0 classes!)
        if check_outside_A3gtA2_lean(Dc, bmc):
            stats["pruned_a3"] += 1
            return dict(nid=nid, kind="outside_a3", u0=u0p, v0=v0p, dx=dx, dy=dy, bc=bcc,
                        need_d4=need_d4, need_d9=need_d9, anc_ids=list(anc_node_ids))

        bmDc = G.drop_base(Dc, bmc)
        b0 = base_mode_num(uc, vc, sg3, use_tv)

        do_d4 = False
        if need_d4 and G.check_degen4(Dc, bmDc):
            do_d4 = True

        d9_cert = None
        if need_d9:
            try:
                d9_try = G.build_degen9(Dc, bmDc, b0)
                if d9_try is not None:
                    d9_cert = d9_try
            except AssertionError:
                pass

        # 4. Try remaining classes (with automatic 1-shot resync if continuation collided with `ancs` or diverged!)
        u_f, v_f, h_f = float(uc), float(vc), float(hc)
        GB_f = [base_mode_f(u_f + float(gu) * h_f, v_f + float(gv) * h_f, sg3, use_tv) for gu, gv in G.GRID]
        polish_fn = lambda gu, gv: base_mode_num(uc + gu * hc, vc + gv * hc, sg3, use_tv)

        def run_pass(rts_in):
            acc = []; defd = []; fw = Counter()
            for rt in rts_in:
                cc, why = build_class_cert_prod(Dc, bmc, bmDc, hc, rt, GB_f, b0, polish_bn_fn=polish_fn, cap_rad=(depth < 3))
                if cc is None:
                    defd.append(rt); fw[why] += 1; continue
                if not sg3:
                    if not G.cb_nz(TK.tk_toCB(G.P, Dc, TK.tk_sub((cc["sC"][0], [], cc["radS"]), bmc["a3OverA2"]))):
                        defd.append(rt); fw["pp12"] += 1; continue
                ok_a = True
                for anc in ancs:
                    ok1, mode = check_class_vs_anc_lean(Dc, u0p, v0p, cc, anc)
                    if mode == "exact_shift": stats["shifts"] += 1
                    if not ok1: ok_a = False; break
                if not ok_a:
                    defd.append(rt); fw["anc"] += 1; continue
                ok_p = True
                for (_, cc2) in acc:
                    sep = G.distInf(TK.cen(cc["sC"]), TK.cen(cc2["sC"])) - TK.cbRad(G.P, Dc, TK.tk_sub(cc["sC"], cc2["sC"]))
                    if not (cc["radS"] + cc2["radS"] < sep):
                        ok_p = False; break
                if not ok_p:
                    defd.append(rt); fw["peer"] += 1; continue
                acc.append((rt, cc))
            return acc, defd, fw

        accepted, deferred, fail_whys = run_pass(rts)
        # Detect genuine continuation / Vieta-pair collision or drift (`0.001s` check — NEVER false-fires!)
        if depth >= 1 and len(deferred) > 0 and (
            fail_whys.get("vC", 0) > 0 or fail_whys.get("uC", 0) > 0 or fail_whys.get("kraw", 0) > 0
            or fail_whys.get("anc", 0) > 0 or fail_whys.get("peer", 0) > 0
        ):
            need_resync = False
            # 1. Check if any deferred root actually drifted off EwClean = 0!
            for rt in deferred:
                rho_chk = -(b0["mu2"] * b0["A2"] * rt[0] ** 3 + b0["mu3"] * b0["A3"])
                ew_chk = G.eval_num(rt[0], rt[1], b0["mu2"], b0["mu3"], b0["a2"], b0["a3"], b0["A2"], b0["A3"], sg3, rt[2], rt[3], rt[4])[0]
                if abs(ew_chk) > 1e-18 or abs(rt[1] ** 3 - rho_chk) > 1e-18:
                    need_resync = True; break
            # 2. Check if two deferred roots collapsed onto the same root!
            if not need_resync:
                for i in range(len(deferred)):
                    for j in range(i + 1, len(deferred)):
                        if abs(deferred[i][0] - deferred[j][0]) < 1e-7 and abs(deferred[i][1] - deferred[j][1]) < 1e-7:
                            need_resync = True; break
                    if need_resync: break
            # 3. Check if any deferred root collapsed onto an already-accepted anc root!
            if not need_resync and ancs and fail_whys.get("anc", 0) > 0:
                for (au0, av0, a_sC, _, _) in ancs:
                    dx_a = uc - mp.mpf(au0[0] - au0[1]) / G.ONE
                    dy_a = vc - mp.mpf(av0[0] - av0[1]) / G.ONE
                    val_a = mp.mpc(0)
                    for d, row in enumerate(a_sC[0]):
                        for j, pt in enumerate(row):
                            val_a += pt_to_mpc(pt) * (dx_a ** (d - j)) * (dy_a ** j)
                    if any(abs(rt[0] - val_a) < 1e-6 for rt in deferred):
                        need_resync = True; break
            if need_resync:
                print(f"  [RESYNC] nid={nid} depth={depth} ({float(uc):+.6f},{float(vc):+.6f}) deferred={len(deferred)} whys={dict(fail_whys)}", flush=True)
                rts = resync_missing_roots(uc, vc, sg3, use_tv, ancs)
                accepted, deferred, fail_whys = run_pass(rts)

        next_need_d4 = False if do_d4 else need_d4
        next_need_d9 = False if (d9_cert is not None) else need_d9

        # Smart swap12:
        # - On `o11_` (genuine branch collision): trigger at depth >= 4 (or depth >= 3 with >= 4).
        # - On `anc`/`peer`/`pp12` (s-disc collision): wait until depth >= 6 so mere near-misses clear cheaply in 1-2 splits!
        # Reuses fast polished roots (0.3s!) instead of 35s FFT!
        only_o11 = (len(deferred) > 0 and all(k.startswith("o11_") for k in fail_whys.keys()))
        only_s_cross = (len(deferred) > 0 and all(k.startswith("o11_") or k in ("anc", "peer", "pp12") for k in fail_whys.keys()))
        if (only_o11 and ((depth >= 3 and len(deferred) >= 4) or depth >= 4)) or (only_s_cross and depth >= 6):
            # Test `deferred` FIRST inside try_swap12_leaf for 170x faster fail-fast (0.08s vs 13.7s)!
            anc_rts = polish_anc_roots_at(uc, vc, sg3, use_tv, ancs) if ancs else []
            ordered_rts = list(deferred) + [r for (r, _) in accepted] + (anc_rts if anc_rts is not None else [])
            known_rts = ordered_rts if anc_rts is not None else None
            sw = try_swap12_leaf(uc, vc, hc, sg3, use_tv, kd_sw=2, known_roots=known_rts)
            if sw is None and depth <= 4:
                sw = try_swap12_leaf(uc, vc, hc, sg3, use_tv, kd_sw=3, known_roots=known_rts)
            if sw is not None:
                stats["swap12_leaves"] += 1
                stats["leaves"] += len(sw["classes"])
                stats["by_depth"][f"sw_{depth}"] += len(sw["classes"])
                for cc in sw["classes"]:
                    kp, kn = cc["killPos"][0], cc["killNeg"][0]
                    stats["verdicts"][kp if kp == "imNzN5N3" else f"{kp}/{kn}"] += 1
                sw.update(nid=nid, need_d4=need_d4, need_d9=need_d9, anc_ids=list(anc_node_ids))
                print(f"  [SWAP12] nid={nid} depth={depth} kd={sw['kd']} ({float(uc):+.6f},{float(vc):+.6f}) h=2^-{int(-mp.log(hc,2))}: {len(sw['classes'])}/{len(sw['classes'])} PASS!", flush=True)
                return sw

        # If a single deferred root only collided with one newly-accepted peer, pair them for fold2!
        if len(deferred) == 1 and len(fail_whys) == 1 and fail_whys.get("peer", 0) == 1 and depth >= 7 and accepted:
            rt_d = deferred[0]
            best_pi = min(range(len(accepted)), key=lambda i: abs(accepted[i][0][0] - rt_d[0]))
            if abs(accepted[best_pi][0][0] - rt_d[0]) < 0.01:
                rt_p, _ = accepted.pop(best_pi)
                deferred.append(rt_p)
                fail_whys["peer"] = 2

        passed_ccs = [x[1] for x in accepted]
        stats["leaves"] += len(passed_ccs)
        stats["by_depth"][depth] += len(passed_ccs)
        for cc in passed_ccs:
            kp, kn = cc["killPos"][0], cc["killNeg"][0]
            stats["verdicts"][kp if kp == "imNzN5N3" else f"{kp}/{kn}"] += 1

        if not deferred:
            return dict(
                nid=nid, kind="accept_done", kd=kd_here, u0=u0p, v0=v0p, dx=dx, dy=dy,
                need_d4=need_d4, need_d9=need_d9, do_d4=do_d4, d9=d9_cert,
                done_nod49=(next_need_d4 or next_need_d9),
                bc=bcc, passed=passed_ccs, anc_ids=list(anc_node_ids),
                has_children=False,
            )

        new_ancs = list(ancs)
        new_anc_ids = list(anc_node_ids)
        if passed_ccs:
            for cc in passed_ccs:
                new_ancs.append((u0p, v0p, cc["sC"], cc["radS"], cb_grow(TK.tk_toCB(G.P, Dc, cc["sC"]), cc["radS"])))
            new_anc_ids.append(nid)

        # Smart 4-Point DFT Cauchy Root-Cluster trigger (`235_m` small-v & `125_m` large-s 4-root clusters)!
        exp_anc4 = 116 if sg3 else 104
        if len(deferred) == 4 and len(new_ancs) == exp_anc4 and depth >= 1:
            c4_mode = ("smallV" if all(abs(rt[1]) < 0.25 for rt in deferred) else
                       ("largeS" if all(abs(rt[0]) > 4.0 for rt in deferred) else None))
            if c4_mode is not None:
                c4 = None
                for kd_try in (2, 3, 4):
                    c4 = (try_cauchy4_smallV_leaf(uc, vc, hc, sg3, use_tv, new_ancs, deferred, kd_c4=kd_try) if c4_mode == "smallV"
                          else try_cauchy4_largeS_leaf(uc, vc, hc, sg3, use_tv, new_ancs, deferred, kd_c4=kd_try))
                    if c4 is not None:
                        break
                if c4 is not None:
                    stats["fold2_leaves"] += 1
                    stats["by_depth"][f"c4_{c4_mode}_{depth}"] += 1
                    stats["verdicts"][f"c4:{c4_mode}"] += 1
                    print(f"  [CAUCHY4-{c4_mode}] nid={nid} depth={depth} kd={c4['kd']} ({float(uc):+.6f},{float(vc):+.6f}) h=2^-{int(-mp.log(hc,2))} R={c4['R_f']}: PASS!", flush=True)
                    if not passed_ccs and not do_d4 and d9_cert is None:
                        c4.update(nid=nid, need_d4=need_d4, need_d9=need_d9, anc_ids=list(anc_node_ids))
                        return c4
                    c4_nid = next_id()
                    c4.update(nid=c4_nid, need_d4=next_need_d4, need_d9=next_need_d9, anc_ids=list(new_anc_ids))
                    return dict(
                        nid=nid, kind="accept_fold2", kd=kd_here, u0=u0p, v0=v0p, dx=dx, dy=dy,
                        need_d4=need_d4, need_d9=need_d9, do_d4=do_d4, d9=d9_cert,
                        bc=bcc, passed=passed_ccs, anc_ids=list(anc_node_ids),
                        has_children=True, children=[c4],
                    )
                if depth >= 3:
                    rc4 = None
                    for kd_try in (2, 3, 4):
                        rc4 = try_cauchy4_fresh_leaf(uc, vc, hc, sg3, use_tv, new_ancs, deferred, c4_mode, kd_c4=kd_try)
                        if rc4 is not None:
                            break
                    if rc4 is not None:
                        stats["fold2_leaves"] += 1
                        stats["leaves"] += len(rc4["passed"])
                        stats["by_depth"][f"rc4_{c4_mode}_{depth}"] += len(rc4["passed"])
                        stats["verdicts"][f"c4:{c4_mode}"] += 1
                        c4c = rc4.pop("f2_child")
                        print(f"  [CAUCHY4-{c4_mode}-FRESH] nid={nid} depth={depth} ({float(uc):+.6f},{float(vc):+.6f}) h=2^-{int(-mp.log(hc,2))} R={c4c['R_f']}: {len(rc4['passed'])}+4 PASS!", flush=True)
                        if not passed_ccs and not do_d4 and d9_cert is None:
                            c4_nid = next_id()
                            c4c.update(nid=c4_nid, need_d4=need_d4, need_d9=need_d9, anc_ids=[nid])
                            rc4.update(nid=nid, need_d4=need_d4, need_d9=need_d9, anc_ids=[], orig_anc_ids=list(anc_node_ids),
                                       has_children=True, children=[c4c])
                            return rc4
                        rc4_nid = next_id(); c4_nid = next_id()
                        c4c.update(nid=c4_nid, need_d4=next_need_d4, need_d9=next_need_d9, anc_ids=[rc4_nid])
                        rc4.update(nid=rc4_nid, need_d4=next_need_d4, need_d9=next_need_d9, anc_ids=[], orig_anc_ids=list(new_anc_ids),
                                   has_children=True, children=[c4c])
                        return dict(
                            nid=nid, kind="accept_fold2", kd=kd_here, u0=u0p, v0=v0p, dx=dx, dy=dy,
                            need_d4=need_d4, need_d9=need_d9, do_d4=do_d4, d9=d9_cert,
                            bc=bcc, passed=passed_ccs, anc_ids=list(anc_node_ids),
                            has_children=True, children=[rc4],
                        )

        # Smart Vieta Fold-1 boundary triggers: `235_m` (small-v) and `125_m` (large-s)!
        exp_anc1 = 119 if sg3 else 107
        if len(deferred) == 1 and len(new_ancs) == exp_anc1 and depth >= 2:
            f1_mode = "smallV" if abs(deferred[0][1]) < 0.25 else ("largeS" if abs(deferred[0][0]) > 4.0 else None)
            if f1_mode is not None:
                f1 = (try_fold1_smallV_leaf(uc, vc, hc, sg3, use_tv, new_ancs, kd_f1=1) if f1_mode == "smallV"
                      else try_fold1_largeS_leaf(uc, vc, hc, sg3, use_tv, new_ancs, kd_f1=1))
                if f1 is not None:
                    stats["fold2_leaves"] += 1
                    stats["by_depth"][f"f1_{f1_mode}_{depth}"] += 1
                    stats["verdicts"][f"f1:{f1_mode}"] += 1
                    print(f"  [FOLD1-{f1_mode}] nid={nid} depth={depth} ({float(uc):+.6f},{float(vc):+.6f}) h=2^-{int(-mp.log(hc,2))}: PASS!", flush=True)
                    if not passed_ccs and not do_d4 and d9_cert is None:
                        f1.update(nid=nid, need_d4=need_d4, need_d9=need_d9, anc_ids=list(anc_node_ids))
                        return f1
                    f1_nid = next_id()
                    f1.update(nid=f1_nid, need_d4=next_need_d4, need_d9=next_need_d9, anc_ids=list(new_anc_ids))
                    return dict(
                        nid=nid, kind="accept_fold2", kd=kd_here, u0=u0p, v0=v0p, dx=dx, dy=dy,
                        need_d4=need_d4, need_d9=need_d9, do_d4=do_d4, d9=d9_cert,
                        bc=bcc, passed=passed_ccs, anc_ids=list(anc_node_ids),
                        has_children=True, children=[f1],
                    )
                if depth >= 5:
                    rf1 = try_fold1_fresh_leaf(uc, vc, hc, sg3, use_tv, new_ancs, f1_mode, kd_f1=1)
                    if rf1 is not None:
                        stats["fold2_leaves"] += 1
                        stats["leaves"] += len(rf1["passed"])
                        stats["by_depth"][f"rf1_{f1_mode}_{depth}"] += len(rf1["passed"])
                        stats["verdicts"][f"f1:{f1_mode}"] += 1
                        f1c = rf1.pop("f2_child")
                        print(f"  [FOLD1-{f1_mode}-FRESH] nid={nid} depth={depth} ({float(uc):+.6f},{float(vc):+.6f}) h=2^-{int(-mp.log(hc,2))}: {len(rf1['passed'])}+1 PASS!", flush=True)
                        if not passed_ccs and not do_d4 and d9_cert is None:
                            f1_nid = next_id()
                            f1c.update(nid=f1_nid, need_d4=need_d4, need_d9=need_d9, anc_ids=[nid])
                            rf1.update(nid=nid, need_d4=need_d4, need_d9=need_d9, anc_ids=[], orig_anc_ids=list(anc_node_ids),
                                       has_children=True, children=[f1c])
                            return rf1
                        rf1_nid = next_id(); f1_nid = next_id()
                        f1c.update(nid=f1_nid, need_d4=next_need_d4, need_d9=next_need_d9, anc_ids=[rf1_nid])
                        rf1.update(nid=rf1_nid, need_d4=next_need_d4, need_d9=next_need_d9, anc_ids=[], orig_anc_ids=list(new_anc_ids),
                                   has_children=True, children=[f1c])
                        return dict(
                            nid=nid, kind="accept_fold2", kd=kd_here, u0=u0p, v0=v0p, dx=dx, dy=dy,
                            need_d4=need_d4, need_d9=need_d9, do_d4=do_d4, d9=d9_cert,
                            bc=bcc, passed=passed_ccs, anc_ids=list(anc_node_ids),
                            has_children=True, children=[rf1],
                        )

        # Smart Vieta Fold-2 trigger (`boxCovered_fold2_any` works for arbitrary needD4/needD9!)
        exp_anc = 118 if sg3 else 106
        if len(deferred) == 2 and len(new_ancs) == exp_anc and depth >= 7 and abs(deferred[0][0] - deferred[1][0]) < 0.01:
            f2 = try_fold2_leaf(uc, vc, hc, sg3, use_tv, new_ancs, deferred, kd_f2=1)
            if f2 is not None:
                stats["fold2_leaves"] += 1
                stats["by_depth"][f"f2_{depth}"] += 1
                kp, kn = f2["fc"]["killPos"][0], f2["fc"]["killNeg"][0]
                stats["verdicts"][f"f2:{kp if kp == 'imNzN5N3' else f'{kp}/{kn}'}"] += 1
                print(f"  [FOLD2] nid={nid} depth={depth} kd={f2['kd']} ({float(uc):+.6f},{float(vc):+.6f}) h=2^-{int(-mp.log(hc,2))} radCl={f2['radCl_f']:.5f}: PASS!", flush=True)
                if not passed_ccs and not do_d4 and d9_cert is None:
                    f2.update(nid=nid, need_d4=need_d4, need_d9=need_d9, anc_ids=list(anc_node_ids))
                    return f2
                f2_nid = next_id()
                f2.update(nid=f2_nid, need_d4=False, need_d9=False, anc_ids=list(new_anc_ids))
                return dict(
                    nid=nid, kind="accept_fold2", kd=kd_here, u0=u0p, v0=v0p, dx=dx, dy=dy,
                    need_d4=need_d4, need_d9=need_d9, do_d4=do_d4, d9=d9_cert,
                    bc=bcc, passed=passed_ccs, anc_ids=list(anc_node_ids),
                    has_children=True, children=[f2],
                )
            if depth >= 9 and abs(deferred[0][0] - deferred[1][0]) < 0.004:
                rf2 = try_fold2_fresh_leaf(uc, vc, hc, sg3, use_tv, new_ancs, deferred, kd_f2=1)
                if rf2 is None and depth >= 10:
                    rf2 = try_fold2_fresh_leaf(uc, vc, hc, sg3, use_tv, new_ancs, deferred, kd_f2=2)
                if rf2 is not None:
                    stats["fold2_leaves"] += 1
                    stats["leaves"] += len(rf2["passed"])
                    stats["by_depth"][f"rf2_{depth}"] += len(rf2["passed"])
                    f2c = rf2.pop("f2_child")
                    kp, kn = f2c["fc"]["killPos"][0], f2c["fc"]["killNeg"][0]
                    stats["verdicts"][f"f2:{kp if kp == 'imNzN5N3' else f'{kp}/{kn}'}"] += 1
                    print(f"  [FOLD2-FRESH] nid={nid} depth={depth} kd={rf2['kd']} ({float(uc):+.6f},{float(vc):+.6f}) h=2^-{int(-mp.log(hc,2))} radCl={f2c['radCl_f']:.5f}: {len(rf2['passed'])}+2 PASS!", flush=True)
                    if not passed_ccs and not do_d4 and d9_cert is None:
                        f2_nid = next_id()
                        f2c.update(nid=f2_nid, need_d4=False, need_d9=False, anc_ids=[nid])
                        rf2.update(nid=nid, need_d4=need_d4, need_d9=need_d9, anc_ids=[], orig_anc_ids=list(anc_node_ids),
                                   has_children=True, children=[f2c])
                        return rf2
                    rf2_nid = next_id(); f2_nid = next_id()
                    f2c.update(nid=f2_nid, need_d4=False, need_d9=False, anc_ids=[rf2_nid])
                    rf2.update(nid=rf2_nid, need_d4=False, need_d9=False, anc_ids=[], orig_anc_ids=list(new_anc_ids),
                               has_children=True, children=[f2c])
                    return dict(
                        nid=nid, kind="accept_fold2", kd=kd_here, u0=u0p, v0=v0p, dx=dx, dy=dy,
                        need_d4=need_d4, need_d9=need_d9, do_d4=do_d4, d9=d9_cert,
                        bc=bcc, passed=passed_ccs, anc_ids=list(anc_node_ids),
                        has_children=True, children=[rf2],
                    )

        # Fast reset_accept_done if ONLY coarse `anc` overlap blocks progress at depth >= 9!
        if depth >= 9 and len(deferred) > 0 and all(k == "anc" for k in fail_whys.keys()):
            rd = try_reset_done_leaf(uc, vc, hc, sg3, use_tv, ancs, rts, kd_rs=2)
            if rd is not None:
                stats["leaves"] += len(rd["passed"])
                stats["by_depth"][f"rd_{depth}"] += len(rd["passed"])
                for cc in rd["passed"]:
                    kp, kn = cc["killPos"][0], cc["killNeg"][0]
                    stats["verdicts"][kp if kp == "imNzN5N3" else f"{kp}/{kn}"] += 1
                rd.update(nid=nid, need_d4=need_d4, need_d9=need_d9, done_nod49=(need_d4 or need_d9), anc_ids=[], orig_anc_ids=list(anc_node_ids))
                print(f"  [RESET-DONE] nid={nid} depth={depth} ({float(uc):+.6f},{float(vc):+.6f}): {len(rd['passed'])}/{len(rd['passed'])} PASS!", flush=True)
                return rd

        if depth >= max_depth:
            # Last resort at max_depth: try fresh reset_accept_done (forgets coarse depth-0 ancs!), then swap12!
            rd = try_reset_done_leaf(uc, vc, hc, sg3, use_tv, ancs, rts, kd_rs=2)
            if rd is not None:
                stats["leaves"] += len(rd["passed"])
                stats["by_depth"][f"rd_{depth}"] += len(rd["passed"])
                for cc in rd["passed"]:
                    kp, kn = cc["killPos"][0], cc["killNeg"][0]
                    stats["verdicts"][kp if kp == "imNzN5N3" else f"{kp}/{kn}"] += 1
                rd.update(nid=nid, need_d4=need_d4, need_d9=need_d9, done_nod49=(need_d4 or need_d9), anc_ids=[], orig_anc_ids=list(anc_node_ids))
                print(f"  [RESET-DONE] nid={nid} depth={depth} ({float(uc):+.6f},{float(vc):+.6f}): {len(rd['passed'])}/{len(rd['passed'])} PASS!", flush=True)
                return rd
            anc_rts = polish_anc_roots_at(uc, vc, sg3, use_tv, ancs) if ancs else []
            ordered_rts = list(deferred) + [r for (r, _) in accepted] + (anc_rts if anc_rts is not None else [])
            known_rts = ordered_rts if anc_rts is not None else None
            sw = try_swap12_leaf(uc, vc, hc, sg3, use_tv, kd_sw=2, known_roots=known_rts)
            if sw is None:
                sw = try_swap12_leaf(uc, vc, hc, sg3, use_tv, kd_sw=3, known_roots=known_rts)
            if sw is not None:
                stats["swap12_leaves"] += 1
                stats["leaves"] += len(sw["classes"])
                stats["by_depth"][f"sw_{depth}"] += len(sw["classes"])
                sw.update(nid=nid, need_d4=need_d4, need_d9=need_d9, anc_ids=list(anc_node_ids))
                print(f"  [SWAP12-MAX] nid={nid} depth={depth} ({float(uc):+.6f},{float(vc):+.6f}): PASS!", flush=True)
                return sw
            assert False, f"orig+swap12+fold2 failed at depth={depth} ({float(uc)},{float(vc)}): {dict(fail_whys)}"

        hc2 = hc / 2
        children = []
        for du in (-1, +1):
            for dv in (-1, +1):
                u_c, v_c = uc + du * hc2, vc + dv * hc2
                if len(deferred) == 2 and len(new_ancs) == exp_anc:
                    ch_rts = vieta_recover_pair(u_c, v_c, sg3, use_tv, new_ancs, deferred[0])
                else:
                    ch_rts = refine_roots_cont(uc, vc, u_c, v_c, sg3, use_tv, deferred)
                children.append(rec(
                    u_c, v_c, hc2, ch_rts,
                    new_ancs, new_anc_ids, next_need_d4, next_need_d9, depth + 1))

        if not passed_ccs and not do_d4 and d9_cert is None:
            return dict(
                nid=nid, kind="split", u0=u0p, v0=v0p, dx=dx, dy=dy, dx2=dx // 2, dy2=dy // 2,
                need_d4=need_d4, need_d9=need_d9, anc_ids=list(anc_node_ids), children=children)
        return dict(
            nid=nid, kind="accept_split", kd=kd_here, u0=u0p, v0=v0p, dx=dx, dy=dy, dx2=dx // 2, dy2=dy // 2,
            need_d4=need_d4, need_d9=need_d9, do_d4=do_d4, d9=d9_cert,
            bc=bcc, passed=passed_ccs, anc_ids=list(anc_node_ids),
            has_children=True, children=children,
        )

    tree = rec(u0, v0, h0, roots0, [], [], True, True, 0)
    dt = time.time() - t_start
    print(f"[SOLVE DONE] {dt:.1f}s: leaves={stats['leaves']}, swap12={stats['swap12_leaves']}, fold2={stats['fold2_leaves']}, nodes={stats['nodes']}, pruned=({stats['pruned_r2n1']},{stats['pruned_a3']}), shifts={stats['shifts']}", flush=True)
    print(f"  by_depth={dict(stats['by_depth'])}", flush=True)
    print(f"  verdicts={dict(stats['verdicts'])}", flush=True)
    return tree, stats


# ---------------------------------------------------------------------------
# 5. Compact Pure-7-Bit-ASCII Parallel Chunk Lean Emitter
# ---------------------------------------------------------------------------
def fmt_pt_c(a):
    rp, rq, ip, iq = a
    if rq == 0 and iq == 0: return f"(p00 {rp} {ip})"
    if rq == 0 and ip == 0: return f"(p01 {rp} {iq})"
    if rp == 0 and iq == 0: return f"(p10 {rq} {ip})"
    if rp == 0 and ip == 0: return f"(p11 {rq} {iq})"
    return f"(Pt.mk {rp} {rq} {ip} {iq})"


def fmt_tk_c(f):
    co_s = "[" + ",".join("[" + ",".join(fmt_pt_c(a) for a in row) + "]" for row in f[0]) + "]"
    if f[1] == [] and f[2] == 0:
        return f"(tk0 {co_s})"
    return f"(TK.mk {co_s} [] {f[2]})"


def fmt_base_c(bc):
    return ("(BaseCert.mk " + fmt_tk_c(bc["cbrtCand"]) + " " + fmt_tk_c(bc["invSum"]) + " " +
            fmt_tk_c(bc["invN1"]) + " " + fmt_tk_c(bc["invN3"]) + " " +
            fmt_tk_c(bc["invDenA3"]) + " " + fmt_tk_c(bc["invA2"]) + ")")


def fmt_d9_c(dc):
    p12s = "[" + ",".join(fmt_tk_c(x) for x in dc["p12"]) + "]"
    p13s = "[" + ",".join(fmt_tk_c(x) for x in dc["p13"]) + "]"
    p23s = "[" + ",".join(fmt_tk_c(x) for x in dc["p23"]) + "]"
    return f"(Degen9Cert.mk {p12s} {p13s} {p23s})"


def fmt_sk_c(sk):
    if sk[0] == "imNzN5N3": return "SignKill.imNzN5N3"
    if sk[0] == "reNegN5N3": return "SignKill.reNegN5N3"
    if sk[0] == "k2_e3d": return "SignKill.k2_e3d"
    if sk[0] == "k4_holder": return "SignKill.k4_holder"
    if sk[0] == "k3_j5df":
        Q = sk[1]
        qs = "[" + ",".join("[" + ",".join(fmt_tk_c(Q[i][j]) for j in range(5)) + "]" for i in range(5)) + "]"
        return f"(SignKill.k3_j5df {qs})"
    raise ValueError(sk)


def fmt_cls_c(c, sC_expr=None):
    oc = c["other11"]
    o11 = f"(Other11Cert.mk {fmt_tk_c(oc['u12_m1'])} {fmt_tk_c(oc['u13_m1'])} {fmt_tk_c(oc['u12_m2'])} {fmt_tk_c(oc['u13_m2'])})"
    sc_s = sC_expr if sC_expr is not None else fmt_tk_c(c["sC"])
    return (f"(ClassCert.mk {sc_s} {c['radS']} {fmt_tk_c(c['aInv'])} "
            f"{fmt_tk_c(c['vCand'])} {fmt_tk_c(c['u12Cand'])} {fmt_tk_c(c['u13Cand'])} {fmt_tk_c(c['u23Cand'])} "
            f"{o11} {fmt_sk_c(c['killPos'])} {fmt_sk_c(c['killNeg'])})")


def fmt_fold2_c(fc, inv_ancs_ref):
    oc = fc["other11"]
    o11 = f"(Other11Cert.mk {fmt_tk_c(oc['u12_m1'])} {fmt_tk_c(oc['u13_m1'])} {fmt_tk_c(oc['u12_m2'])} {fmt_tk_c(oc['u13_m2'])})"
    return (f"(Fold2Cert.mk {fmt_base_c(fc['bc'])} {inv_ancs_ref} {fmt_tk_c(fc['invA3A2'])} {fmt_tk_c(fc['invI'])} "
            f"{fc['radCl']} {fmt_tk_c(fc['vCand'])} {fmt_tk_c(fc['u12Cand'])} {fmt_tk_c(fc['u13Cand'])} {fmt_tk_c(fc['u23Cand'])} "
            f"{o11} {fmt_sk_c(fc['killPos'])} {fmt_sk_c(fc['killNeg'])})")


def emit_lean_tile(tile_id, sg3, use_tv, tree, out_dir, classes_per_part=28, cls_chunk=6, use_nkb=False):
    """Emit `Anc` + parallel pure-core-Lean `P00..PM` + Mathlib `Final` assembly module!"""
    os.makedirs(out_dir, exist_ok=True)
    mod_prefix = f"C41T_{tile_id}"
    ns = f"Smale6AllMasses.{mod_prefix}"
    sg3_s = "true" if sg3 else "false"
    tv_s = "true" if use_tv else "false"

    # Collect all nodes in preorder
    all_nodes = []
    def collect(nd):
        all_nodes.append(nd)
        for ch in nd.get("children", []):
            collect(ch)
    collect(tree)

    # Identify which node IDs are referenced as ancestors (`anc_ids` and `orig_anc_ids`)
    used_anc_nids = set()
    for nd in all_nodes:
        for aid in nd.get("anc_ids", []):
            used_anc_nids.add(aid)
        for aid in nd.get("orig_anc_ids", []):
            used_anc_nids.add(aid)

    # 1. Emit `<mod_prefix>_Anc.lean` (ONLY `sC` + `AncDisc` for internal ancestor nodes!)
    anc_lines = [
        f"/- {mod_prefix}_Anc.lean - Shared Ancestor Disc Definitions (Pure Core Lean, NO Mathlib). -/",
        "import C41PfaffTreeOps_v1",
        f"namespace {ns}Anc",
        "open TTR41CX.T1 Smale6AllMasses.C41PfaffOps Smale6AllMasses.C41PfaffTreeOps",
        f"def tP : Nat := {G.P}",
        f"def tK : Nat := {G.K}",
        f"def tKd : Nat := {G.Kd}",
        f"def tS3h : Nat := {G.SQRT3_HALF}",
        "",
    ]
    for nd in all_nodes:
        nid = nd["nid"]
        if nid in used_anc_nids:
            anc_lines.append(f"def u0_{nid} : Pt := {fmt_pt_c(nd['u0'])}")
            anc_lines.append(f"def v0_{nid} : Pt := {fmt_pt_c(nd['v0'])}")
            anc_lines.append(f"def dx_{nid} : Nat := {nd['dx']}")
            anc_lines.append(f"def dy_{nid} : Nat := {nd['dy']}")
            for ci, cc in enumerate(nd["passed"]):
                anc_lines.append(f"def sC_{nid}_{ci} : TK := {fmt_tk_c(cc['sC'])}")
            # Build exact mkAncDisc entries so `mkAncList ... passed = ancN` is definitionally `rfl`!
            items = []
            for ci, cc in enumerate(nd["passed"]):
                items.append(f"(AncDisc.mk u0_{nid} v0_{nid} sC_{nid}_{ci} {cc['radS']} (cbGrow (TK.toCB tP (Dev.mk dx_{nid} dy_{nid} []) sC_{nid}_{ci}) {cc['radS']}))")
            # Split into <=8-item chunks to stay well below maxRecDepth=512
            if len(items) <= 8:
                anc_lines.append(f"def anc_{nid} : List AncDisc := [" + ", ".join(items) + "]")
            else:
                chs = [items[i:i+8] for i in range(0, len(items), 8)]
                for chi, ch in enumerate(chs):
                    anc_lines.append(f"def anc_{nid}_c{chi} : List AncDisc := [" + ", ".join(ch) + "]")
                anc_lines.append(f"def anc_{nid} : List AncDisc := " + " ++ ".join(f"anc_{nid}_c{chi}" for chi in range(len(chs))))
            anc_lines.append("")
    anc_lines.append(f"end {ns}Anc")
    anc_text = "\n".join(anc_lines) + "\n"
    assert all(ord(c) < 128 for c in anc_text)
    with open(f"{out_dir}/{mod_prefix}_Anc.lean", "w") as f:
        f.write(anc_text)

    # 2. Partition all work items (struct checks, class chunks, swap12 chunks, outside checks) into parallel Parts!
    # Keep each node's defs + struct check in one Part, and allow large class lists (> classes_per_part) to split across Parts?
    # Simplest & cleanest: every work-bearing node has a small `Data` block (or lives in ONE Part if <= classes_per_part;
    # for large nodes like root 69 classes or swap12 108 classes, put its `bc` + class chunks across multiple Parts,
    # with `bc` repeated only for the 1-2 big nodes (~4 KB each!) -> ZERO cross-part dependencies, 100% parallel!!).
    tasks = []  # list of (weight, kind, payload)
    for nd in all_nodes:
        nid = nd["nid"]
        kind = nd["kind"]
        if kind == "split":
            continue
        elif kind == "outside_r2n1":
            tasks.append((1, "outside_r2n1", nd))
        elif kind == "outside_a3":
            tasks.append((2, "outside_a3", nd))
        elif kind in ("accept_done", "accept_split"):
            ncls = len(nd["passed"])
            # Struct check (cost ~2)
            tasks.append((2, "node_struct", nd))
            # Split passed classes into chunks of `cls_chunk` (default 6)
            for ci0 in range(0, ncls, cls_chunk):
                tasks.append((min(cls_chunk, ncls - ci0), "node_cls_chunk", (nd, ci0, min(ncls, ci0 + cls_chunk))))
        elif kind == "swap12":
            ncls = len(nd["classes"])
            tasks.append((3, "swap12_struct", nd))
            for ci0 in range(0, ncls, cls_chunk):
                tasks.append((min(cls_chunk, ncls - ci0), "swap12_cls_chunk", (nd, ci0, min(ncls, ci0 + cls_chunk))))

    # Bin-pack tasks greedily into balanced Parts of ~`classes_per_part` weight!
    parts = []
    cur_part = []; cur_w = 0
    for w, tkind, payload in tasks:
        if cur_part and cur_w + w > classes_per_part:
            parts.append(cur_part)
            cur_part = []; cur_w = 0
        cur_part.append((tkind, payload))
        cur_w += w
    if cur_part:
        parts.append(cur_part)

    # Emit each `Tile_<id>_P<pi>.lean` (pure core Lean, imports ONLY C41PfaffTreeOps_v1 + Anc!)
    # Notice: to make `Final.lean` cleanly reference every `passed` list and `bc` without duplicating defs:
    # Actually: if a node's class chunks span multiple Parts, `Final.lean` needs `passed = chunk0 ++ chunk1 ++ ...`
    # AND `node_struct` needs `passed`!
    # So put `bc` + `passed` (each chunk `def cls_<nid>_<ci0>`) in `<mod_prefix>_Anc.lean`? NO, keep `Anc` tiny!
    # BETTER: simply keep ALL class chunks of a node as `def cls_<nid>_<ci0>` inside the Part that checks them,
    # EXCEPT `node_struct` ONLY depends on `(sC, radS)` for `PP12`, `PairwiseDisjoint`, and `AncDisjoint` —
    # wait: `checkNodeStruct` takes `passed : List ClassCert` directly!
    # SO EVEN CLEANER: for any node with `ncls > 0`:
    #   - If `ncls <= classes_per_part`: put the WHOLE node (defs + struct + all class chunks) in ONE Part! (99% of nodes!)
    #   - If `ncls > classes_per_part` (ONLY the root node ~69 classes and swap12 nodes 108 classes — just 2-3 nodes per tile!!):
    #     emit a tiny dedicated `<mod_prefix>_D<nid>.lean` data module for THAT node, and let its struct + class chunks run in parallel Parts importing `D<nid>`!!
    # YES!! Zero duplication, `D<nid>` compiles in ~3 s (only 69-108 classes, < 15 MB olean!), and ALL Parts run 100% parallel!!

    big_data_mods = {}  # nid -> mod_name
    for nd in all_nodes:
        nid = nd["nid"]
        kind = nd["kind"]
        if kind in ("accept_done", "accept_split", "accept_fold2", "reset_accept_fold2", "reset_accept_done") and len(nd["passed"]) > classes_per_part:
            dmod = f"{mod_prefix}_D{nid}"
            big_data_mods[nid] = dmod
            dlines = [
                f"/- {dmod}.lean - Data defs for node {nid} ({len(nd['passed'])} classes; Pure Core Lean). -/",
                "import C41PfaffTreeOps_v1",
                f"import {mod_prefix}_Anc",
                f"namespace {ns}D{nid}",
                f"open TTR41CX.T1 Smale6AllMasses.C41PfaffOps Smale6AllMasses.C41PfaffTreeOps {ns}Anc",
                f"def bc_{nid} : BaseCert := {fmt_base_c(nd['bc'])}",
            ]
            if nd["d9"] is not None:
                dlines.append(f"def d9_{nid} : Degen9Cert := {fmt_d9_c(nd['d9'])}")
            is_anc = nid in used_anc_nids
            if not is_anc:
                dlines.append(f"def u0_{nid} : Pt := {fmt_pt_c(nd['u0'])}")
                dlines.append(f"def v0_{nid} : Pt := {fmt_pt_c(nd['v0'])}")
                dlines.append(f"def dx_{nid} : Nat := {nd['dx']}")
                dlines.append(f"def dy_{nid} : Nat := {nd['dy']}")
            for ci, cc in enumerate(nd["passed"]):
                sc_ref = f"sC_{nid}_{ci}" if is_anc else None
                dlines.append(f"def c_{nid}_{ci} : ClassCert := {fmt_cls_c(cc, sc_ref)}")
            ch_names = []
            for ci0 in range(0, len(nd["passed"]), cls_chunk):
                ci1 = min(len(nd["passed"]), ci0 + cls_chunk)
                cname = f"ch_{nid}_{ci0}"
                ch_names.append(cname)
                dlines.append(f"def {cname} : List ClassCert := [" + ", ".join(f"c_{nid}_{i}" for i in range(ci0, ci1)) + "]")
            dlines.append(f"def passed_{nid} : List ClassCert := " + " ++ ".join(ch_names))
            dlines.append(f"end {ns}D{nid}")
            dt = "\n".join(dlines) + "\n"
            assert all(ord(c) < 128 for c in dt)
            with open(f"{out_dir}/{dmod}.lean", "w") as f:
                f.write(dt)
        elif kind == "swap12":
            dmod = f"{mod_prefix}_D{nid}"
            big_data_mods[nid] = dmod
            dlines = [
                f"/- {dmod}.lean - Data defs for swap12 node {nid} ({len(nd['classes'])} classes; Pure Core Lean). -/",
                "import C41PfaffTreeOps_v1",
                f"import {mod_prefix}_Anc",
                f"namespace {ns}D{nid}",
                f"open TTR41CX.T1 Smale6AllMasses.C41PfaffOps Smale6AllMasses.C41PfaffTreeOps {ns}Anc",
                f"def u0_{nid} : Pt := {fmt_pt_c(nd['u0'])}",
                f"def v0_{nid} : Pt := {fmt_pt_c(nd['v0'])}",
                f"def dx_{nid} : Nat := {nd['dx']}",
                f"def dy_{nid} : Nat := {nd['dy']}",
                f"def bc_{nid} : BaseCert := {fmt_base_c(nd['bc'])}",
                f"def invA2_{nid} : TK := {fmt_tk_c(nd['invA2'])}",
                f"def invMu2_{nid} : TK := {fmt_tk_c(nd['invMu2'])}",
                f"def d9_{nid} : Degen9Cert := {fmt_d9_c(nd['d9'])}",
            ]
            for ci, cc in enumerate(nd["classes"]):
                dlines.append(f"def c_{nid}_{ci} : ClassCert := {fmt_cls_c(cc)}")
            ch_names = []
            for ci0 in range(0, len(nd["classes"]), cls_chunk):
                ci1 = min(len(nd["classes"]), ci0 + cls_chunk)
                cname = f"ch_{nid}_{ci0}"
                ch_names.append(cname)
                dlines.append(f"def {cname} : List ClassCert := [" + ", ".join(f"c_{nid}_{i}" for i in range(ci0, ci1)) + "]")
            dlines.append(f"def classes_{nid} : List ClassCert := " + " ++ ".join(ch_names))
            dlines.append(f"end {ns}D{nid}")
            dt = "\n".join(dlines) + "\n"
            assert all(ord(c) < 128 for c in dt)
            with open(f"{out_dir}/{dmod}.lean", "w") as f:
                f.write(dt)

    # Re-build clean task list: small nodes are atomic (1 task = defs + struct + chunks), big nodes split cleanly!
    work_units = []
    for nd in all_nodes:
        nid = nd["nid"]; kind = nd["kind"]
        if kind == "split":
            continue
        elif kind in ("outside_r2n1", "outside_a3"):
            work_units.append((1, kind, nd))
        elif kind == "fold2":
            work_units.append((4, "fold2", nd))
        elif kind == "fold1_smallV":
            work_units.append((3, "fold1_smallV", nd))
        elif kind == "fold1_largeS":
            work_units.append((4, "fold1_largeS", nd))
        elif kind == "cauchy4_smallV":
            work_units.append((6, "cauchy4_smallV", nd))
        elif kind == "cauchy4_largeS":
            work_units.append((6, "cauchy4_largeS", nd))
        elif kind in ("accept_done", "accept_split", "accept_fold2", "reset_accept_fold2", "reset_accept_done"):
            if nid in big_data_mods:
                work_units.append((2, "big_struct", nd))
                for ci0 in range(0, len(nd["passed"]), cls_chunk):
                    work_units.append((min(cls_chunk, len(nd["passed"]) - ci0), "big_cls_chunk", (nd, ci0)))
            else:
                work_units.append((max(2, len(nd["passed"])), "small_node", nd))
        elif kind == "swap12":
            work_units.append((3, "sw_struct", nd))
            for ci0 in range(0, len(nd["classes"]), cls_chunk):
                work_units.append((min(cls_chunk, len(nd["classes"]) - ci0), "sw_cls_chunk", (nd, ci0)))

    part_lists = []
    cur = []; cw = 0
    for w, uk, pl in work_units:
        if cur and cw + w > classes_per_part:
            part_lists.append(cur); cur = []; cw = 0
        cur.append((uk, pl)); cw += w
    if cur:
        part_lists.append(cur)

    def anc_expr(aid_list):
        if not aid_list: return "[]"
        return " ++ ".join(f"anc_{a}" for a in aid_list)

    part_mods = []
    for pi, plist in enumerate(part_lists):
        pmod = f"{mod_prefix}_P{pi:02d}"
        part_mods.append(pmod)
        need_dmods = set()
        for uk, pl in plist:
            if uk in ("big_struct", "sw_struct"):
                need_dmods.add(big_data_mods[pl["nid"]])
            elif uk in ("big_cls_chunk", "sw_cls_chunk"):
                need_dmods.add(big_data_mods[pl[0]["nid"]])
        has_lh_part = any(uk == "cauchy4_largeS" for uk, _ in plist)
        has_c4_part = has_lh_part or any(uk == "cauchy4_smallV" for uk, _ in plist)
        has_bd_part = has_c4_part or any(uk in ("fold1_smallV", "fold1_largeS") or (uk in ("small_node", "big_struct") and pl.get("done_nod49", False)) for uk, pl in plist)
        plines = [
            f"/- {pmod}.lean - Parallel Pure Core-Lean `decide +kernel` Check Part {pi} (NO Mathlib). -/",
            "import C41PfaffLargeSHoldOps_v1" if has_lh_part else ("import C41PfaffCauchy4Ops_v1" if has_c4_part else ("import C41PfaffBoundaryOps_v1" if has_bd_part else "import C41PfaffHoldRedOps_v1")),
            f"import {mod_prefix}_Anc",
        ]
        for dm in sorted(need_dmods):
            plines.append(f"import {dm}")
        plines.append(f"namespace {ns}P{pi:02d}")
        opens = f"open TTR41CX.T1 Smale6AllMasses.C41PfaffOps Smale6AllMasses.C41PfaffTreeOps Smale6AllMasses.C41PfaffExtOps Smale6AllMasses.C41PfaffFold2Ops Smale6AllMasses.C41PfaffHoldRedOps" + (" Smale6AllMasses.C41PfaffBoundaryOps" if has_bd_part else "") + (" Smale6AllMasses.C41PfaffCauchy4Ops" if has_c4_part else "") + (" Smale6AllMasses.C41PfaffLargeSHoldOps" if has_lh_part else "") + f" {ns}Anc"
        for dm in sorted(need_dmods):
            dn = dm.replace(mod_prefix + "_", "")
            opens += f" {ns}{dn}"
        plines.append(opens)
        plines.append("")

        for uk, pl in plist:
            if uk == "outside_r2n1":
                nd = pl; nid = nd["nid"]
                plines.append(f"def u0_{nid} : Pt := {fmt_pt_c(nd['u0'])}")
                plines.append(f"def v0_{nid} : Pt := {fmt_pt_c(nd['v0'])}")
                plines.append(f"theorem chk_out_{nid} : checkOutsideD_R2N1 tP tK {tv_s} {sg3_s} u0_{nid} v0_{nid} {nd['dx']} {nd['dy']} = true := by decide +kernel")
            elif uk == "outside_a3":
                nd = pl; nid = nd["nid"]
                plines.append(f"def u0_{nid} : Pt := {fmt_pt_c(nd['u0'])}")
                plines.append(f"def v0_{nid} : Pt := {fmt_pt_c(nd['v0'])}")
                plines.append(f"def bc_{nid} : BaseCert := {fmt_base_c(nd['bc'])}")
                plines.append(f"theorem chk_out_{nid} : checkOutsideD_A3gtA2 tP tK {tv_s} {sg3_s} u0_{nid} v0_{nid} {nd['dx']} {nd['dy']} bc_{nid} = true := by decide +kernel")
            elif uk == "fold2":
                nd = pl; nid = nd["nid"]; kd_s = str(nd["kd"])
                plines.append(f"def u0_{nid} : Pt := {fmt_pt_c(nd['u0'])}")
                plines.append(f"def v0_{nid} : Pt := {fmt_pt_c(nd['v0'])}")
                invs = nd["fc"]["invAncs"]
                ich_names = []
                for ii0 in range(0, len(invs), 8):
                    ii1 = min(len(invs), ii0 + 8)
                    icname = f"f2inv_{nid}_{ii0}"
                    ich_names.append(icname)
                    plines.append(f"def {icname} : List TK := [" + ",".join(fmt_tk_c(x) for x in invs[ii0:ii1]) + "]")
                plines.append(f"def f2invs_{nid} : List TK := " + " ++ ".join(ich_names))
                plines.append(f"def fc_{nid} : Fold2Cert := {fmt_fold2_c(nd['fc'], f'f2invs_{nid}')}")
                plines.append(f"theorem chk_f2_{nid} : checkFold2Any tP tK {kd_s} {tv_s} {sg3_s} tS3h u0_{nid} v0_{nid} {nd['dx']} {nd['dy']} ({anc_expr(nd['anc_ids'])}) fc_{nid} = true := by decide +kernel")
            elif uk == "fold1_smallV":
                nd = pl; nid = nd["nid"]; kd_s = str(nd["kd"]); fc = nd["fc"]
                plines.append(f"def u0_{nid} : Pt := {fmt_pt_c(nd['u0'])}")
                plines.append(f"def v0_{nid} : Pt := {fmt_pt_c(nd['v0'])}")
                plines.append(f"def f1sv_{nid} : Fold1SmallVCert := Fold1SmallVCert.mk {fmt_base_c(fc['bc'])} {fc['radV']} {fmt_tk_c(fc['u12Cand'])} {fmt_tk_c(fc['u13Cand'])} {fmt_tk_c(fc['u23Cand'])}")
                plines.append(f"theorem chk_f1sv_{nid} : checkFold1SmallV tP tK {kd_s} {tv_s} {sg3_s} u0_{nid} v0_{nid} {nd['dx']} {nd['dy']} ({anc_expr(nd['anc_ids'])}) f1sv_{nid} = true := by decide +kernel")
            elif uk == "fold1_largeS":
                nd = pl; nid = nd["nid"]; kd_s = str(nd["kd"]); fc = nd["fc"]
                plines.append(f"def u0_{nid} : Pt := {fmt_pt_c(nd['u0'])}")
                plines.append(f"def v0_{nid} : Pt := {fmt_pt_c(nd['v0'])}")
                invs = fc["invAncs"]
                ich_names = []
                for ii0 in range(0, len(invs), 8):
                    ii1 = min(len(invs), ii0 + 8)
                    icname = f"f1inv_{nid}_{ii0}"
                    ich_names.append(icname)
                    plines.append(f"def {icname} : List TK := [" + ",".join(fmt_tk_c(x) for x in invs[ii0:ii1]) + "]")
                plines.append(f"def f1invs_{nid} : List TK := " + " ++ ".join(ich_names))
                plines.append(f"def f1ls_{nid} : Fold1LargeSCert := Fold1LargeSCert.mk {fmt_base_c(fc['bc'])} f1invs_{nid} {fmt_tk_c(fc['invA3A2'])} {fmt_tk_c(fc['qCand'])} {fmt_tk_c(fc['u23rCand'])} {fmt_tk_c(fc['u12r_m0'])} {fmt_tk_c(fc['u13r_m0'])} {fmt_tk_c(fc['u12r_m1'])} {fmt_tk_c(fc['u13r_m1'])} {fmt_tk_c(fc['u12r_m2'])} {fmt_tk_c(fc['u13r_m2'])}")
                plines.append(f"theorem chk_f1ls_{nid} : checkFold1LargeS tP tK {kd_s} {tv_s} {sg3_s} tS3h u0_{nid} v0_{nid} {nd['dx']} {nd['dy']} ({anc_expr(nd['anc_ids'])}) f1ls_{nid} = true := by decide +kernel")
            elif uk == "cauchy4_smallV":
                nd = pl; nid = nd["nid"]; fc = nd["fc"]; kd_s = str(nd["kd"])
                plines.append(f"def u0_{nid} : Pt := {fmt_pt_c(nd['u0'])}")
                plines.append(f"def v0_{nid} : Pt := {fmt_pt_c(nd['v0'])}")
                plines.append(f"def c4sv_{nid} : Cauchy4SmallVCert := Cauchy4SmallVCert.mk {fmt_base_c(fc['bc'])} {fmt_pt_c(fc['s0'])} {fc['radS']} {fmt_tk_c(fc['invDen0'])} {fmt_tk_c(fc['invDen1'])} {fmt_tk_c(fc['invDen2'])} {fmt_tk_c(fc['invDen3'])} {fc['radV']} {fmt_tk_c(fc['u12Cand'])} {fmt_tk_c(fc['u13Cand'])} {fmt_tk_c(fc['u23Cand'])}")
                plines.append(f"theorem chk_c4sv_{nid} : checkCauchy4SmallV tP tK {kd_s} {tv_s} {sg3_s} u0_{nid} v0_{nid} {nd['dx']} {nd['dy']} ({anc_expr(nd['anc_ids'])}) c4sv_{nid} = true := by decide +kernel")
            elif uk == "cauchy4_largeS":
                nd = pl; nid = nd["nid"]; fc = nd["fc"]; kd_s = str(nd["kd"])
                plines.append(f"def u0_{nid} : Pt := {fmt_pt_c(nd['u0'])}")
                plines.append(f"def v0_{nid} : Pt := {fmt_pt_c(nd['v0'])}")
                plines.append(f"def c4ls_{nid} : Cauchy4LargeSCert := Cauchy4LargeSCert.mk {fmt_base_c(fc['bc'])} {fc['radR']} {fmt_tk_c(fc['invDen0'])} {fmt_tk_c(fc['invDen1'])} {fmt_tk_c(fc['invDen2'])} {fmt_tk_c(fc['invDen3'])} {fmt_tk_c(fc['qCand'])} {fmt_tk_c(fc['u23rCand'])} {fmt_tk_c(fc['u12r_m0'])} {fmt_tk_c(fc['u13r_m0'])} {fmt_tk_c(fc['u12r_m1'])} {fmt_tk_c(fc['u13r_m1'])} {fmt_tk_c(fc['u12r_m2'])} {fmt_tk_c(fc['u13r_m2'])}")
                plines.append(f"theorem chk_c4ls_{nid} : checkCauchy4LargeSHold tP tK {kd_s} {tv_s} {sg3_s} tS3h u0_{nid} v0_{nid} {nd['dx']} {nd['dy']} ({anc_expr(nd['anc_ids'])}) c4ls_{nid} = true := by decide +kernel")
            elif uk == "small_node":
                nd = pl; nid = nd["nid"]; is_anc = nid in used_anc_nids
                if not is_anc:
                    plines.append(f"def u0_{nid} : Pt := {fmt_pt_c(nd['u0'])}")
                    plines.append(f"def v0_{nid} : Pt := {fmt_pt_c(nd['v0'])}")
                    plines.append(f"def dx_{nid} : Nat := {nd['dx']}")
                    plines.append(f"def dy_{nid} : Nat := {nd['dy']}")
                plines.append(f"def bc_{nid} : BaseCert := {fmt_base_c(nd['bc'])}")
                d9_s = "none"
                if nd["d9"] is not None:
                    plines.append(f"def d9_{nid} : Degen9Cert := {fmt_d9_c(nd['d9'])}")
                    d9_s = f"(some d9_{nid})"
                for ci, cc in enumerate(nd["passed"]):
                    sc_ref = f"sC_{nid}_{ci}" if is_anc else None
                    plines.append(f"def c_{nid}_{ci} : ClassCert := {fmt_cls_c(cc, sc_ref)}")
                if len(nd["passed"]) == 0:
                    plines.append(f"def passed_{nid} : List ClassCert := []")
                    ch_names = []
                else:
                    ch_names = []
                    for ci0 in range(0, len(nd["passed"]), cls_chunk):
                        ci1 = min(len(nd["passed"]), ci0 + cls_chunk)
                        cname = f"ch_{nid}_{ci0}"
                        ch_names.append(cname)
                        plines.append(f"def {cname} : List ClassCert := [" + ", ".join(f"c_{nid}_{i}" for i in range(ci0, ci1)) + "]")
                    plines.append(f"def passed_{nid} : List ClassCert := " + " ++ ".join(ch_names))
                do4_s = "true" if nd["do_d4"] else "false"
                kd_s = str(nd["kd"])
                plines.append(f"theorem chk_st_{nid} : checkNodeStruct tP tK {kd_s} {tv_s} {sg3_s} tS3h u0_{nid} v0_{nid} dx_{nid} dy_{nid} {do4_s} {d9_s} bc_{nid} ({anc_expr(nd['anc_ids'])}) passed_{nid} = true := by decide +kernel")
                if nd.get("done_nod49", False):
                    plines.append(f"theorem chk_bm_{nid} : (evalBaseMode tP tK {tv_s} {sg3_s} u0_{nid} v0_{nid} (Dev.mk dx_{nid} dy_{nid} []) bc_{nid}).isSome = true := by decide +kernel")
                if not ch_names:
                    plines.append(f"theorem chk_cl_{nid}_0 : checkNodeClassesRed tP tK {kd_s} {tv_s} {sg3_s} tS3h u0_{nid} v0_{nid} dx_{nid} dy_{nid} bc_{nid} [] = true := by decide +kernel")
                else:
                    for ci0 in range(0, len(nd["passed"]), cls_chunk):
                        plines.append(f"theorem chk_cl_{nid}_{ci0} : checkNodeClassesRed tP tK {kd_s} {tv_s} {sg3_s} tS3h u0_{nid} v0_{nid} dx_{nid} dy_{nid} bc_{nid} ch_{nid}_{ci0} = true := by decide +kernel")
            elif uk == "big_struct":
                nd = pl; nid = nd["nid"]; kd_s = str(nd["kd"])
                d9_s = f"(some d9_{nid})" if nd["d9"] is not None else "none"
                do4_s = "true" if nd["do_d4"] else "false"
                plines.append(f"theorem chk_st_{nid} : checkNodeStruct tP tK {kd_s} {tv_s} {sg3_s} tS3h u0_{nid} v0_{nid} dx_{nid} dy_{nid} {do4_s} {d9_s} bc_{nid} ({anc_expr(nd['anc_ids'])}) passed_{nid} = true := by decide +kernel")
                if nd.get("done_nod49", False):
                    plines.append(f"theorem chk_bm_{nid} : (evalBaseMode tP tK {tv_s} {sg3_s} u0_{nid} v0_{nid} (Dev.mk dx_{nid} dy_{nid} []) bc_{nid}).isSome = true := by decide +kernel")
            elif uk == "big_cls_chunk":
                nd, ci0 = pl; nid = nd["nid"]; kd_s = str(nd["kd"])
                plines.append(f"theorem chk_cl_{nid}_{ci0} : checkNodeClassesRed tP tK {kd_s} {tv_s} {sg3_s} tS3h u0_{nid} v0_{nid} dx_{nid} dy_{nid} bc_{nid} ch_{nid}_{ci0} = true := by decide +kernel")
            elif uk == "sw_struct":
                nd = pl; nid = nd["nid"]; kd_s = str(nd["kd"])
                plines.append(f"theorem chk_sw_st_{nid} : checkSwap12Struct tP tK {kd_s} {tv_s} {sg3_s} tS3h u0_{nid} v0_{nid} dx_{nid} dy_{nid} bc_{nid} invA2_{nid} invMu2_{nid} d9_{nid} classes_{nid} = true := by decide +kernel")
            elif uk == "sw_cls_chunk":
                nd, ci0 = pl; nid = nd["nid"]; kd_s = str(nd["kd"])
                plines.append(f"theorem chk_sw_cl_{nid}_{ci0} : checkSwap12ClassesRed tP tK {kd_s} {tv_s} {sg3_s} tS3h u0_{nid} v0_{nid} dx_{nid} dy_{nid} bc_{nid} invA2_{nid} invMu2_{nid} ch_{nid}_{ci0} = true := by decide +kernel")
            plines.append("")

        plines.append(f"end {ns}P{pi:02d}")
        ptxt = "\n".join(plines) + "\n"
        assert all(ord(c) < 128 for c in ptxt)
        with open(f"{out_dir}/{pmod}.lean", "w") as f:
            f.write(ptxt)

    # 3. Emit `<mod_prefix>_Final.lean` (Mathlib assembly -> `TTRHypNK[B] p -> J7Inj p`, `std3`!)
    has_any_lh = any(nd["kind"] == "cauchy4_largeS" for nd in all_nodes)
    has_any_c4 = has_any_lh or any(nd["kind"] == "cauchy4_smallV" for nd in all_nodes)
    has_any_bd = has_any_c4 or any(nd["kind"] in ("fold1_smallV", "fold1_largeS") or nd.get("done_nod49", False) for nd in all_nodes)
    sfx = "NKB" if use_nkb else ""
    top_imp = (f"import C41PfaffLargeSHold{sfx}_v1" if has_any_lh
               else (f"import C41PfaffCauchy4{sfx}_v1" if has_any_c4
                     else (f"import C41PfaffBoundary{sfx}_v1" if has_any_bd
                           else f"import C41PfaffHoldRed{sfx}_v1")))
    flines = [
        f"/- {mod_prefix}_Final.lean - `std3` `TTRHypNK{('B' if use_nkb else '')} -> J7Inj` Assembly for Tile `{tile_id}`. -/",
        top_imp,
        f"import {mod_prefix}_Anc",
    ]
    for dm in sorted(big_data_mods.values()):
        flines.append(f"import {dm}")
    for pm in part_mods:
        flines.append(f"import {pm}")
    flines.append(f"namespace {ns}Final")
    opens = (f"open Complex TTR41CX TTR41CX.T1 R147KTTR{(' R147KTTR.NKB' if use_nkb else '')}"
             f" Smale6AllMasses.C41PfaffOps Smale6AllMasses.C41PfaffTreeOps Smale6AllMasses.C41PfaffTreeSound{sfx}"
             f" Smale6AllMasses.C41PfaffExtOps Smale6AllMasses.C41PfaffExt{sfx}"
             f" Smale6AllMasses.C41PfaffFold2Ops Smale6AllMasses.C41PfaffFold2{sfx}"
             f" Smale6AllMasses.C41PfaffHoldRedOps Smale6AllMasses.C41PfaffHoldRed{sfx}"
             + (f" Smale6AllMasses.C41PfaffBoundaryOps Smale6AllMasses.C41PfaffBoundary{sfx}" if has_any_bd else "")
             + (f" Smale6AllMasses.C41PfaffCauchy4Ops Smale6AllMasses.C41PfaffCauchy4{sfx}" if has_any_c4 else "")
             + (f" Smale6AllMasses.C41PfaffLargeSHoldOps Smale6AllMasses.C41PfaffLargeSHold{sfx}" if has_any_lh else "")
             + f" Smale6AllMasses.Ttr41CplxCoreAndTransfer {ns}Anc")
    for dm in sorted(big_data_mods.values()):
        opens += f" {ns}{dm.replace(mod_prefix + '_', '')}"
    for pm in part_mods:
        opens += f" {ns}{pm.replace(mod_prefix + '_', '')}"
    flines.append(opens)
    flines.append("")

    # Emit bottom-up `private theorem cov_<nid> : BoxCovered ...`!
    def emit_cov(nd):
        for ch in nd.get("children", []):
            emit_cov(ch)
        nid = nd["nid"]; kind = nd["kind"]
        n4_s = "true" if nd["need_d4"] else "false"
        n9_s = "true" if nd["need_d9"] else "false"
        anc_s = anc_expr(nd.get("orig_anc_ids", nd["anc_ids"]))
        u0_s = fmt_pt_c(nd["u0"]); v0_s = fmt_pt_c(nd["v0"])
        dx, dy = nd["dx"], nd["dy"]
        sig = f"private theorem cov_{nid} : BoxCovered tP {tv_s} {sg3_s} {u0_s} {v0_s} {dx} {dy} {n4_s} {n9_s} ({anc_s}) :="
        if kind == "outside_r2n1":
            flines.append(sig)
            flines.append(f"  boxCovered_outsideD_R2N1 chk_out_{nid}")
        elif kind == "outside_a3":
            flines.append(sig)
            flines.append(f"  boxCovered_outsideD_A3gtA2 chk_out_{nid}")
        elif kind == "split":
            c00, c01, c10, c11 = nd["children"]
            flines.append(sig)
            flines.append(f"  boxCovered_split (dx2 := {nd['dx2']}) (dy2 := {nd['dy2']}) rfl rfl cov_{c00['nid']} cov_{c01['nid']} cov_{c10['nid']} cov_{c11['nid']}")
        elif kind == "fold2":
            flines.append(sig)
            flines.append(f"  boxCovered_fold2_any chk_f2_{nid}")
        elif kind == "fold1_smallV":
            flines.append(sig)
            flines.append(f"  boxCovered_fold1_smallV chk_f1sv_{nid}")
        elif kind == "fold1_largeS":
            flines.append(sig)
            flines.append(f"  boxCovered_fold1_largeS chk_f1ls_{nid}")
        elif kind == "cauchy4_smallV":
            flines.append(sig)
            flines.append(f"  boxCovered_cauchy4_smallV chk_c4sv_{nid}")
        elif kind == "cauchy4_largeS":
            flines.append(sig)
            flines.append(f"  boxCovered_cauchy4_largeSHold chk_c4ls_{nid}")
        elif kind == "swap12":
            kd_s = str(nd["kd"])
            ch_starts = list(range(0, len(nd["classes"]), cls_chunk))
            expr = f"chk_sw_cl_{nid}_{ch_starts[0]}"
            for ci0 in ch_starts[1:]:
                expr = f"(checkSwap12ClassesRed_append tP tK {kd_s} {tv_s} {sg3_s} tS3h u0_{nid} v0_{nid} dx_{nid} dy_{nid} bc_{nid} invA2_{nid} invMu2_{nid} _ _ {expr} chk_sw_cl_{nid}_{ci0})"
            flines.append(f"private theorem sw_all_{nid} : checkSwap12ClassesRed tP tK {kd_s} {tv_s} {sg3_s} tS3h u0_{nid} v0_{nid} dx_{nid} dy_{nid} bc_{nid} invA2_{nid} invMu2_{nid} classes_{nid} = true := by")
            flines.append(f"  change checkSwap12ClassesRed tP tK {kd_s} {tv_s} {sg3_s} tS3h u0_{nid} v0_{nid} dx_{nid} dy_{nid} bc_{nid} invA2_{nid} invMu2_{nid} (" + " ++ ".join(f"ch_{nid}_{ci0}" for ci0 in ch_starts) + ") = true")
            flines.append(f"  exact {expr}")
            flines.append(sig)
            flines.append(f"  boxCovered_swap12_red chk_sw_st_{nid} sw_all_{nid}")
        elif kind in ("accept_done", "accept_split", "accept_fold2", "reset_accept_fold2", "reset_accept_done"):
            kd_s = str(nd["kd"])
            ncls = len(nd["passed"])
            if ncls == 0:
                cl_thm = f"chk_cl_{nid}_0"
            elif ncls <= cls_chunk:
                cl_thm = f"chk_cl_{nid}_0"
            else:
                ch_starts = list(range(0, ncls, cls_chunk))
                expr = f"chk_cl_{nid}_{ch_starts[0]}"
                for ci0 in ch_starts[1:]:
                    expr = f"(checkNodeClassesRed_append tP tK {kd_s} {tv_s} {sg3_s} tS3h u0_{nid} v0_{nid} dx_{nid} dy_{nid} bc_{nid} _ _ {expr} chk_cl_{nid}_{ci0})"
                flines.append(f"private theorem cl_all_{nid} : checkNodeClassesRed tP tK {kd_s} {tv_s} {sg3_s} tS3h u0_{nid} v0_{nid} dx_{nid} dy_{nid} bc_{nid} passed_{nid} = true := by")
                flines.append(f"  change checkNodeClassesRed tP tK {kd_s} {tv_s} {sg3_s} tS3h u0_{nid} v0_{nid} dx_{nid} dy_{nid} bc_{nid} (" + " ++ ".join(f"ch_{nid}_{ci0}" for ci0 in ch_starts) + ") = true")
                flines.append(f"  exact {expr}")
                cl_thm = f"cl_all_{nid}"
            if kind == "accept_done":
                flines.append(sig)
                if nd.get("done_nod49", False):
                    flines.append(f"  boxCovered_accept_red chk_st_{nid} {cl_thm} (boxCovered_done_any chk_bm_{nid} rfl)")
                else:
                    flines.append(f"  boxCovered_accept_red chk_st_{nid} {cl_thm} (boxCovered_done rfl)")
            elif kind == "reset_accept_done":
                flines.append(sig)
                if nd.get("done_nod49", False):
                    flines.append(f"  boxCovered_reset_ancs (boxCovered_accept_red chk_st_{nid} {cl_thm} (boxCovered_done_any chk_bm_{nid} rfl))")
                else:
                    flines.append(f"  boxCovered_reset_ancs (boxCovered_accept_red chk_st_{nid} {cl_thm} (boxCovered_done rfl))")
            elif kind == "accept_fold2":
                f2ch = nd["children"][0]
                flines.append(sig)
                flines.append(f"  boxCovered_accept_red chk_st_{nid} {cl_thm} cov_{f2ch['nid']}")
            elif kind == "reset_accept_fold2":
                f2ch = nd["children"][0]
                flines.append(sig)
                flines.append(f"  boxCovered_reset_ancs (boxCovered_accept_red chk_st_{nid} {cl_thm} cov_{f2ch['nid']})")
            else:
                c00, c01, c10, c11 = nd["children"]
                flines.append(sig)
                flines.append(f"  boxCovered_accept_red chk_st_{nid} {cl_thm} (boxCovered_split (dx2 := {nd['dx2']}) (dy2 := {nd['dy2']}) rfl rfl cov_{c00['nid']} cov_{c01['nid']} cov_{c10['nid']} cov_{c11['nid']})")

    emit_cov(tree)
    flines.append("")
    # Top-level theorem `tile_<id>_j7Inj`!
    u0_r = fmt_pt_c(tree["u0"]); v0_r = fmt_pt_c(tree["v0"])
    dx_r, dy_r = tree["dx"], tree["dy"]
    if use_nkb:
        if not use_tv:
            flines += [
                f"theorem tile_{tile_id}_j7InjNKB {{p : TTRPt}} (hm : TTRMass p) (hh : TTRHypNKB p)",
                "    {a2 a3 : Complex} (ha2_ne : Not (a2 = 0))",
                f"    (hA2 : p.A2 = a2 ^ 2) (hA3 : p.A3 = sgv {sg3_s} * a3 ^ 2)",
                "    (ha32 : norm a3 <= norm a2) (ha21 : norm a2 <= 1) (him2 : 0 < p.A2.im)",
                "    (htk : a2 * a3 + ((p.m2 / p.m1 : Real) : Complex) * a3 + ((p.m3 / p.m1 : Real) : Complex) * a2 = 0)",
                "    (hquart : ((ttrNormCoords p).w1 + (ttrNormCoords p).w2 * a2 ^ 2) *",
                "      ((ttrNormCoords p).w1 * a2 + (ttrNormCoords p).w2) ^ 2 +",
                f"      sgv {sg3_s} * ((ttrNormCoords p).w3 : Complex) ^ 3 * a2 ^ 2 = 0)",
                f"    (hdx : |a2.re - (Pt.val tP {u0_r}).re| <= ({dx_r} : Real) / 2 ^ tP)",
                f"    (hdy : |a2.im - (Pt.val tP {v0_r}).re| <= ({dy_r} : Real) / 2 ^ tP) : J7Inj p :=",
                f"  boxCovered_root_UV cov_{tree['nid']} hm hh ha2_ne hA2 hA3 ha32 ha21 him2 htk hquart hdx hdy",
                "",
                f"theorem tile_{tile_id}_j7Inj {{p : TTRPt}} (hm : TTRMass p) (hh : TTRHypNK p)",
                "    {a2 a3 : Complex} (ha2_ne : Not (a2 = 0))",
                f"    (hA2 : p.A2 = a2 ^ 2) (hA3 : p.A3 = sgv {sg3_s} * a3 ^ 2)",
                "    (ha32 : norm a3 <= norm a2) (ha21 : norm a2 <= 1) (him2 : 0 < p.A2.im)",
                "    (htk : a2 * a3 + ((p.m2 / p.m1 : Real) : Complex) * a3 + ((p.m3 / p.m1 : Real) : Complex) * a2 = 0)",
                "    (hquart : ((ttrNormCoords p).w1 + (ttrNormCoords p).w2 * a2 ^ 2) *",
                "      ((ttrNormCoords p).w1 * a2 + (ttrNormCoords p).w2) ^ 2 +",
                f"      sgv {sg3_s} * ((ttrNormCoords p).w3 : Complex) ^ 3 * a2 ^ 2 = 0)",
                f"    (hdx : |a2.re - (Pt.val tP {u0_r}).re| <= ({dx_r} : Real) / 2 ^ tP)",
                f"    (hdy : |a2.im - (Pt.val tP {v0_r}).re| <= ({dy_r} : Real) / 2 ^ tP) : J7Inj p :=",
                f"  tile_{tile_id}_j7InjNKB hm (ttrHypNKB_of_ttrHypNK hh) ha2_ne hA2 hA3 ha32 ha21 him2 htk hquart hdx hdy",
            ]
        else:
            flines += [
                f"theorem tile_{tile_id}_j7InjNKB {{p : TTRPt}} (hm : TTRMass p) (hh : TTRHypNKB p)",
                "    {a2 a3 : Complex} (ha2_ne : Not (a2 = 0))",
                f"    (hA2 : p.A2 = a2 ^ 2) (hA3 : p.A3 = sgv {sg3_s} * a3 ^ 2)",
                "    (ha32 : norm a3 <= norm a2) (ha21 : norm a2 <= 1) (him2 : 0 < p.A2.im)",
                "    (htk : a2 * a3 + ((p.m2 / p.m1 : Real) : Complex) * a3 + ((p.m3 / p.m1 : Real) : Complex) * a2 = 0)",
                "    (hquart : ((ttrNormCoords p).w1 + (ttrNormCoords p).w2 * a2 ^ 2) *",
                "      ((ttrNormCoords p).w1 * a2 + (ttrNormCoords p).w2) ^ 2 +",
                f"      sgv {sg3_s} * ((ttrNormCoords p).w3 : Complex) ^ 3 * a2 ^ 2 = 0)",
                f"    {{tR : Real}} (htR_pos : 0 < tR) (hu_eq : a2.re = if {sg3_s} then tR ^ 3 else -(tR ^ 3))",
                f"    (hdx : |tR - (Pt.val tP {u0_r}).re| <= ({dx_r} : Real) / 2 ^ tP)",
                f"    (hdy : |a2.im - (Pt.val tP {v0_r}).re| <= ({dy_r} : Real) / 2 ^ tP) : J7Inj p :=",
                f"  boxCovered_root_TV cov_{tree['nid']} hm hh ha2_ne hA2 hA3 ha32 ha21 him2 htk hquart htR_pos hu_eq hdx hdy",
                "",
                f"theorem tile_{tile_id}_j7Inj {{p : TTRPt}} (hm : TTRMass p) (hh : TTRHypNK p)",
                "    {a2 a3 : Complex} (ha2_ne : Not (a2 = 0))",
                f"    (hA2 : p.A2 = a2 ^ 2) (hA3 : p.A3 = sgv {sg3_s} * a3 ^ 2)",
                "    (ha32 : norm a3 <= norm a2) (ha21 : norm a2 <= 1) (him2 : 0 < p.A2.im)",
                "    (htk : a2 * a3 + ((p.m2 / p.m1 : Real) : Complex) * a3 + ((p.m3 / p.m1 : Real) : Complex) * a2 = 0)",
                "    (hquart : ((ttrNormCoords p).w1 + (ttrNormCoords p).w2 * a2 ^ 2) *",
                "      ((ttrNormCoords p).w1 * a2 + (ttrNormCoords p).w2) ^ 2 +",
                f"      sgv {sg3_s} * ((ttrNormCoords p).w3 : Complex) ^ 3 * a2 ^ 2 = 0)",
                f"    {{tR : Real}} (htR_pos : 0 < tR) (hu_eq : a2.re = if {sg3_s} then tR ^ 3 else -(tR ^ 3))",
                f"    (hdx : |tR - (Pt.val tP {u0_r}).re| <= ({dx_r} : Real) / 2 ^ tP)",
                f"    (hdy : |a2.im - (Pt.val tP {v0_r}).re| <= ({dy_r} : Real) / 2 ^ tP) : J7Inj p :=",
                f"  tile_{tile_id}_j7InjNKB hm (ttrHypNKB_of_ttrHypNK hh) ha2_ne hA2 hA3 ha32 ha21 him2 htk hquart htR_pos hu_eq hdx hdy",
            ]
        flines += [
            "",
            f"end {ns}Final",
            "",
            f"#print axioms {ns}Final.tile_{tile_id}_j7InjNKB",
            f"#print axioms {ns}Final.tile_{tile_id}_j7Inj",
        ]
    else:
        if not use_tv:
            flines += [
                f"theorem tile_{tile_id}_j7Inj {{p : TTRPt}} (hm : TTRMass p) (hh : TTRHypNK p)",
                "    {a2 a3 : Complex} (ha2_ne : Not (a2 = 0))",
                f"    (hA2 : p.A2 = a2 ^ 2) (hA3 : p.A3 = sgv {sg3_s} * a3 ^ 2)",
                "    (ha32 : norm a3 <= norm a2) (ha21 : norm a2 <= 1) (him2 : 0 < p.A2.im)",
                "    (htk : a2 * a3 + ((p.m2 / p.m1 : Real) : Complex) * a3 + ((p.m3 / p.m1 : Real) : Complex) * a2 = 0)",
                "    (hquart : ((ttrNormCoords p).w1 + (ttrNormCoords p).w2 * a2 ^ 2) *",
                "      ((ttrNormCoords p).w1 * a2 + (ttrNormCoords p).w2) ^ 2 +",
                f"      sgv {sg3_s} * ((ttrNormCoords p).w3 : Complex) ^ 3 * a2 ^ 2 = 0)",
                f"    (hdx : |a2.re - (Pt.val tP {u0_r}).re| <= ({dx_r} : Real) / 2 ^ tP)",
                f"    (hdy : |a2.im - (Pt.val tP {v0_r}).re| <= ({dy_r} : Real) / 2 ^ tP) : J7Inj p :=",
                f"  boxCovered_root_UV cov_{tree['nid']} hm hh ha2_ne hA2 hA3 ha32 ha21 him2 htk hquart hdx hdy",
            ]
        else:
            flines += [
                f"theorem tile_{tile_id}_j7Inj {{p : TTRPt}} (hm : TTRMass p) (hh : TTRHypNK p)",
                "    {a2 a3 : Complex} (ha2_ne : Not (a2 = 0))",
                f"    (hA2 : p.A2 = a2 ^ 2) (hA3 : p.A3 = sgv {sg3_s} * a3 ^ 2)",
                "    (ha32 : norm a3 <= norm a2) (ha21 : norm a2 <= 1) (him2 : 0 < p.A2.im)",
                "    (htk : a2 * a3 + ((p.m2 / p.m1 : Real) : Complex) * a3 + ((p.m3 / p.m1 : Real) : Complex) * a2 = 0)",
                "    (hquart : ((ttrNormCoords p).w1 + (ttrNormCoords p).w2 * a2 ^ 2) *",
                "      ((ttrNormCoords p).w1 * a2 + (ttrNormCoords p).w2) ^ 2 +",
                f"      sgv {sg3_s} * ((ttrNormCoords p).w3 : Complex) ^ 3 * a2 ^ 2 = 0)",
                f"    {{tR : Real}} (htR_pos : 0 < tR) (hu_eq : a2.re = if {sg3_s} then tR ^ 3 else -(tR ^ 3))",
                f"    (hdx : |tR - (Pt.val tP {u0_r}).re| <= ({dx_r} : Real) / 2 ^ tP)",
                f"    (hdy : |a2.im - (Pt.val tP {v0_r}).re| <= ({dy_r} : Real) / 2 ^ tP) : J7Inj p :=",
                f"  boxCovered_root_TV cov_{tree['nid']} hm hh ha2_ne hA2 hA3 ha32 ha21 him2 htk hquart htR_pos hu_eq hdx hdy",
            ]
        flines += [
            "",
            f"end {ns}Final",
            "",
            f"#print axioms {ns}Final.tile_{tile_id}_j7Inj",
        ]
    ftxt = "\n".join(flines) + "\n"
    assert all(ord(c) < 128 for c in ftxt)
    with open(f"{out_dir}/{mod_prefix}_Final.lean", "w") as f:
        f.write(ftxt)

    manifest = dict(
        tile_id=tile_id, mod_prefix=mod_prefix,
        anc_mod=f"{mod_prefix}_Anc",
        data_mods=sorted(big_data_mods.values()),
        part_mods=part_mods,
        final_mod=f"{mod_prefix}_Final",
    )
    with open(f"{out_dir}/{mod_prefix}_plan.json", "w") as f:
        json.dump(manifest, f, indent=2)
    print(f"[EMIT DONE] {mod_prefix}: 1 Anc + {len(big_data_mods)} Data + {len(part_mods)} parallel Parts + 1 Final -> {out_dir}", flush=True)
    return manifest


def parse_frac(s):
    f = fractions.Fraction(s)
    return mp.mpf(f.numerator) / mp.mpf(f.denominator)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--tile-id", required=True)
    ap.add_argument("--sg3", type=int, required=True, help="0 for PP (D_+), 1 for PM (D_-)")
    ap.add_argument("--use-tv", type=int, default=0, help="0 for (u,v), 1 for smooth (t,v)")
    ap.add_argument("--u0", required=True, help="Rational e.g. -3/8")
    ap.add_argument("--v0", required=True, help="Rational e.g. -7/8")
    ap.add_argument("--hexp", type=int, required=True, help="Half-width exponent e.g. 6 for h=2^-6 (width 2^-5)")
    ap.add_argument("--max-depth", type=int, default=5)
    ap.add_argument("--classes-per-part", type=int, default=28)
    ap.add_argument("--cls-chunk", type=int, default=6)
    ap.add_argument("--out-dir", required=True)
    ap.add_argument("--nkb", action="store_true")
    args = ap.parse_args()

    u0 = parse_frac(args.u0); v0 = parse_frac(args.v0)
    h0 = mp.mpf(2) ** (-args.hexp)
    eff_md = max(args.max_depth, 20)
    tree, stats = solve_adaptive_tile(u0, v0, h0, bool(args.sg3), bool(args.use_tv), max_depth=eff_md)
    emit_lean_tile(args.tile_id, bool(args.sg3), bool(args.use_tv), tree, args.out_dir,
                   classes_per_part=args.classes_per_part, cls_chunk=args.cls_chunk, use_nkb=args.nkb)


if __name__ == "__main__":
    main()
