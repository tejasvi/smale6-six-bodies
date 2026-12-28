"""One box near a zero weight: 120 solutions enclosed in discs, each with the numbers that Lean needs to check it.

The names follow the Lean library (`C41PfaffSmallN1Ops_v1`): sp, vp are the two unknowns, u12, u13, u23 the inverse distances, Ew the equation that is left,
mu2p, mu3p, w1p, w2p, w3p quantities of the masses. A disc passes when Newton's map takes it into itself (`Krawczyk`): |a Ew| + |1 - a Ew'| rad <= rad. Every
number of the text is found here with 50 digits or with the polynomials of `polynomials.py`, and the same whole-number test that Lean runs is run here first."""
import mpmath as mp
import roots
from polynomials import *
KD = 2                                  # order of the derivatives
mp.mp.dps = 80; W1 = mp.mpc(-0.5, mp.sqrt(3) / 2); mp.mp.dps = 50      # cube root of 1; everything else with 50 digits
_KEPT = {}

def pt_from_mpf(z):
    z = mp.mpc(z)
    rx = int(mp.nint(z.real * ONE))
    ix = int(mp.nint(z.imag * ONE))
    return (rx if rx >= 0 else 0, -rx if rx < 0 else 0, ix if ix >= 0 else 0, -ix if ix < 0 else 0)

def pt_im(p): return (p[2], p[3], 0, 0)

def tk_im(f): return ([[pt_im(p) for p in r] for r in f[0]], [pt_im(p) for p in f[1]], f[2])

def pt_mul_i(p): return (p[3], p[2], p[0], p[1])

def tk_mul_i(f): return ([[pt_mul_i(p) for p in r] for r in f[0]], [pt_mul_i(p) for p in f[1]], f[2])

def tk_re_pos(Dc, x): return cb_reNeg(tk_toCB(P, Dc, tk_neg(x)))

def tk_var_x(): return ([[(0, 0, 0, 0)], [(ONE, 0, 0, 0), (0, 0, 0, 0)]], [], 0)

def tk_var_y_shl(sy=0): return ([[(0, 0, 0, 0)], [(0, 0, 0, 0), (1 << (P + sy), 0, 0, 0)]], [], 0)

def sn1_dev(dx, dtau1, sy=0): return (dx, dtau1 if sy == 0 else cdivP(sy, dtau1), [])

def start_solutions(x0):
    """the solutions at tau1 = 0, kept for the next box with the same centre in x"""
    k = str(x0)
    if k not in _KEPT:
        if len(_KEPT) > 40: _KEPT.clear()
        _KEPT[k] = solve_tau1_0_roots(x0)
    return _KEPT[k]

def eval_base_sn1_num(x_mp, tau1_mp):
    """all quantities of the chart at one point, with 50 digits: x = u, tau1 = (N1 / N2)^(1/3)"""
    u = x_mp
    mu2p = tau1_mp ** 3
    aQ = 1 + mu2p * u
    disc = mu2p ** 2 + 4 * u * aQ
    sqDisc = mp.sqrt(disc)
    R2 = (mu2p + sqDisc) / (2 * aQ)
    vSq = R2 - u ** 2
    v = mp.sqrt(vSq)
    a2 = mp.mpc(u, v)
    a2p = 1 / a2; A2p = a2p ** 2
    N2 = R2 * (1 - u * R2); N1 = mu2p * N2
    Qf = 1 - 2 * u * R2 + R2 ** 3
    N3 = mp.cbrt(u * vSq * Qf ** 2)
    mu3p = N3 / N2
    S = N1 + N2 + N3
    w1p = N2 / S; w2p = N1 / S; w3p = N3 / S
    den3 = 1 + mu2p * a2
    a3p = -mu3p / den3; A3p = -(a3p ** 2)
    Aq = 1 - R2 ** 3
    qN3 = (Aq**2 * R2 * (4*R2**3 - 1) +
           N1 * (Aq * R2**2 * (16*R2**3 - 7) +
                 N1 * (24*R2**6 - 18*R2**3 + 1 +
                       N1 * (4*R2*(1 - 4*R2**3) + N1 * 4*R2**2))))
    mu3Hat = qN3 / (N2 ** 2 * (mu3p ** 2 + mu3p + 1))
    a3p4Hat = (mu3Hat - a2) * (mu3p**3 + mu3p**2*den3 + mu3p*den3**2 + den3**3) / (den3 ** 4)
    rhoBaseHat = ((3*mu3Hat - 2*a2) + mu2p*(3*mu3Hat**2 - a2**2) + mu2p**2*mu3Hat**3) / (den3 ** 2)
    botHat = (2*mu3Hat - 4*a2) + mu2p*(mu3Hat**2 - 6*a2**2) - 4*mu2p**2*a2**3 - mu2p**3*a2**4
    return dict(x=x_mp, tau1=tau1_mp, tau1_2=tau1_mp**2, u=u, aQ=aQ, disc=disc, invSqDisc=1/sqDisc,
                R2=R2, vSq=vSq, invV=1/v, v=v, a2=a2, a2p=a2p, A2p=A2p, N2=N2, N1=N1, Qf=Qf, N3=N3,
                mu2p=mu2p, mu3p=mu3p, S=S, w1p=w1p, w2p=w2p, w3p=w3p, den3=den3, invDen3=1/den3,
                a3p=a3p, A3p=A3p, mu3Sq=mu3p**2 + mu3p + 1, mu3Hat=mu3Hat,
                a3p4Hat=a3p4Hat, rhoBaseHat=rhoBaseHat, botHat=botHat)

def build_base_sn1(x0, tau1_0, dx, dtau1, sy):
    """the same quantities as polynomials over the box, with the approximate inverses and roots that the text hands to Lean"""
    Dc = sn1_dev(dx, dtau1, sy)
    x0_r = mp.mpf(x0[0] - x0[1]) / ONE; tau1_r = mp.mpf(tau1_0[0] - tau1_0[1]) / ONE
    b0 = eval_base_sn1_num(x0_r, tau1_r)

    one = tk_cst(P, False, 1); half = tk_half()
    c2 = tk_cst(P, False, 2); c3 = tk_cst(P, False, 3); c4 = tk_cst(P, False, 4)
    c6 = tk_cst(P, False, 6); c7 = tk_cst(P, False, 7); c16 = tk_cst(P, False, 16)
    c18 = tk_cst(P, False, 18); c24 = tk_cst(P, False, 24)
    x = tk_add(([[x0]], [], 0), tk_var_x())
    tau1 = tk_add(([[tau1_0]], [], 0), tk_var_y_shl(sy))
    tau1_2 = tk_sq(K, Dc, tau1)
    mu2p = tk_mul(P, K, Dc, tau1, tau1_2)
    u = x
    aQ = tk_add(one, tk_mul(P, K, Dc, mu2p, u))
    disc = tk_add(tk_sq(K, Dc, mu2p), tk_mul(P, K, Dc, c4, tk_mul(P, K, Dc, u, aQ)))
    if not (tk_re_pos(Dc, u) and tk_re_pos(Dc, aQ) and tk_re_pos(Dc, disc)): return None
    invAQCand = make_inv_cand(K, Dc, aQ)
    invSqDiscCand = make_rsqrt_cand(K, disc, b0["invSqDisc"])
    invAQ = cert_inv(K, Dc, aQ, invAQCand)
    invSqDisc = cert_rsqrt(K, Dc, disc, invSqDiscCand)
    if invAQ is None or invSqDisc is None or not tk_re_pos(Dc, invSqDisc): return None
    sqDisc = tk_mul(P, K, Dc, disc, invSqDisc)
    R2 = tk_mul(P, K, Dc, tk_mul(P, K, Dc, half, tk_add(mu2p, sqDisc)), invAQ)
    vSq = tk_sub(R2, tk_sq(K, Dc, u))
    if not (tk_re_pos(Dc, R2) and tk_re_pos(Dc, vSq)): return None
    invVCand = make_rsqrt_cand(K, vSq, b0["invV"])
    invV = cert_rsqrt(K, Dc, vSq, invVCand)
    if invV is None or not tk_re_pos(Dc, invV): return None
    v = tk_mul(P, K, Dc, vSq, invV)
    a2 = tk_add(u, tk_mul_i(v))
    N2 = tk_mul(P, K, Dc, R2, tk_sub(one, tk_mul(P, K, Dc, u, R2)))
    N1 = tk_mul(P, K, Dc, mu2p, N2)
    R2_2 = tk_sq(K, Dc, R2); R2_3 = tk_mul(P, K, Dc, R2, R2_2)
    Qf = tk_add(tk_sub(one, tk_mul(P, K, Dc, c2, tk_mul(P, K, Dc, u, R2))), R2_3)
    N3_3 = tk_mul(P, K, Dc, tk_mul(P, K, Dc, u, vSq), tk_sq(K, Dc, Qf))
    if not (tk_re_pos(Dc, N2) and tk_re_pos(Dc, Qf)): return None
    invA2Cand = make_inv_cand(K, Dc, a2)
    invN2Cand = make_inv_cand(K, Dc, N2)
    cbrtN3Cand = make_cbrt_cand(K, N3_3, b0["N3"])
    cbrtN3Cand = ([[(p[0], p[1], 0, 0) for p in r] for r in cbrtN3Cand[0]], [], 0)
    a2p = cert_inv(K, Dc, a2, invA2Cand)
    invN2 = cert_inv(K, Dc, N2, invN2Cand)
    N3 = cert_cbrt(K, Dc, N3_3, cbrtN3Cand)
    if None in (a2p, invN2, N3) or not tk_re_pos(Dc, N3): return None
    mu3p = tk_mul(P, K, Dc, N3, invN2)
    S = tk_add(tk_add(N1, N2), N3)
    den3 = tk_add(one, tk_mul(P, K, Dc, mu2p, a2))
    mu3Sq = tk_add(tk_add(tk_sq(K, Dc, mu3p), mu3p), one)
    invSCand = make_inv_cand(K, Dc, S)
    invDen3Cand = make_inv_cand(K, Dc, den3)
    invMu3SqCand = make_inv_cand(K, Dc, mu3Sq)
    invS = cert_inv(K, Dc, S, invSCand)
    invDen3 = cert_inv(K, Dc, den3, invDen3Cand)
    invMu3Sq = cert_inv(K, Dc, mu3Sq, invMu3SqCand)
    if None in (invS, invDen3, invMu3Sq): return None
    A2p = tk_sq(K, Dc, a2p)
    a3p = tk_neg(tk_mul(P, K, Dc, mu3p, invDen3))
    A3p = tk_neg(tk_sq(K, Dc, a3p))
    w1p = tk_mul(P, K, Dc, N2, invS)
    w2p = tk_mul(P, K, Dc, N1, invS)
    w3p = tk_mul(P, K, Dc, N3, invS)
    Aq = tk_sub(one, R2_3)
    q1 = tk_mul(P, K, Dc, tk_mul(P, K, Dc, tk_sq(K, Dc, Aq), R2), tk_sub(tk_mul(P, K, Dc, c4, R2_3), one))
    q2 = tk_mul(P, K, Dc, tk_mul(P, K, Dc, Aq, R2_2), tk_sub(tk_mul(P, K, Dc, c16, R2_3), c7))
    q3 = tk_add(tk_sub(tk_mul(P, K, Dc, c24, tk_sq(K, Dc, R2_3)), tk_mul(P, K, Dc, c18, R2_3)), one)
    q4 = tk_mul(P, K, Dc, tk_mul(P, K, Dc, c4, R2), tk_sub(one, tk_mul(P, K, Dc, c4, R2_3)))
    q5 = tk_mul(P, K, Dc, c4, R2_2)
    qN3 = tk_add(q1, tk_mul(P, K, Dc, N1, tk_add(q2, tk_mul(P, K, Dc, N1, tk_add(q3, tk_mul(P, K, Dc, N1, tk_add(q4, tk_mul(P, K, Dc, N1, q5))))))))
    mu3Hat = tk_mul(P, K, Dc, tk_mul(P, K, Dc, qN3, tk_sq(K, Dc, invN2)), invMu3Sq)
    invDen3_2 = tk_sq(K, Dc, invDen3); invDen3_4 = tk_sq(K, Dc, invDen3_2)
    m3_2 = tk_sq(K, Dc, mu3p); m3_3 = tk_mul(P, K, Dc, mu3p, m3_2)
    d2_2 = tk_sq(K, Dc, den3); d2_3 = tk_mul(P, K, Dc, den3, d2_2)
    sumD = tk_add(tk_add(m3_3, tk_mul(P, K, Dc, m3_2, den3)), tk_add(tk_mul(P, K, Dc, mu3p, d2_2), d2_3))
    a3p4Hat = tk_mul(P, K, Dc, tk_mul(P, K, Dc, tk_sub(mu3Hat, a2), sumD), invDen3_4)
    mh2 = tk_sq(K, Dc, mu3Hat); mh3 = tk_mul(P, K, Dc, mu3Hat, mh2)
    a2_2 = tk_sq(K, Dc, a2); a2_3 = tk_mul(P, K, Dc, a2, a2_2); a2_4 = tk_sq(K, Dc, a2_2)
    rbNum = tk_add(tk_add(tk_sub(tk_mul(P, K, Dc, c3, mu3Hat), tk_mul(P, K, Dc, c2, a2)),
                                tk_mul(P, K, Dc, mu2p, tk_sub(tk_mul(P, K, Dc, c3, mh2), a2_2))),
                      tk_mul(P, K, Dc, tk_sq(K, Dc, mu2p), mh3))
    rhoBaseHat = tk_mul(P, K, Dc, rbNum, invDen3_2)
    botHat = tk_sub(tk_sub(tk_add(tk_sub(tk_mul(P, K, Dc, c2, mu3Hat), tk_mul(P, K, Dc, c4, a2)),
                                           tk_mul(P, K, Dc, mu2p, tk_sub(mh2, tk_mul(P, K, Dc, c6, a2_2)))),
                                 tk_mul(P, K, Dc, c4, tk_mul(P, K, Dc, tk_sq(K, Dc, mu2p), a2_3))),
                       tk_mul(P, K, Dc, tk_cube(K, Dc, mu2p), a2_4))
    if not (cb_nz(tk_toCB(P, Dc, tk_sub(one, A2p))) and cb_nz(tk_toCB(P, Dc, tk_sub(one, A3p))) and
            cb_nz(tk_toCB(P, Dc, tk_sub(A2p, A3p))) and cb_nz(tk_toCB(P, Dc, a3p)) and
            cb_nz(tk_toCB(P, Dc, mu3p))):
        return None
    bc = dict(invAQCand=invAQCand, invSqDiscCand=invSqDiscCand, invVCand=invVCand, invA2Cand=invA2Cand,
              invN2Cand=invN2Cand, cbrtN3Cand=cbrtN3Cand, invSCand=invSCand, invDen3Cand=invDen3Cand,
              invMu3SqCand=invMu3SqCand)
    a3pDiffHat = tk_mul(P, K, Dc, tk_sub(a2, mu3Hat), invDen3)
    bm = dict(tau1=tau1, tau1_2=tau1_2, mu2p=mu2p, mu3p=mu3p, a2=a2, a2p=a2p, A2p=A2p, a3p=a3p, A3p=A3p,
              w1p=w1p, w2p=w2p, w3p=w3p, mu3Hat=mu3Hat, a3pDiffHat=a3pDiffHat,
              a3p4Hat=a3p4Hat, rhoBaseHat=rhoBaseHat, botHat=botHat)
    return Dc, bc, bm, b0

def drop_base_sn1(Kd, Dc, bm):
    return {k: drop_order(Kd, Dc, v) for k, v in bm.items()}

def eval_rho(K, Dc, bm, sp):
    return tk_neg(tk_add(tk_mul(P, K, Dc, tk_mul(P, K, Dc, bm["mu2p"], bm["A2p"]), tk_cube(K, Dc, sp)),
                               tk_mul(P, K, Dc, bm["mu3p"], bm["A3p"])))

def eval_t12(K, Dc, bm, sp, vp):
    return tk_mul(P, K, Dc, tk_sub(tk_cst(P, False, 1), bm["A2p"]),
                     tk_sub(tk_mul(P, K, Dc, bm["A2p"], tk_sq(K, Dc, sp)), tk_sq(K, Dc, vp)))

def eval_t13(K, Dc, bm, vp):
    return tk_neg(tk_mul(P, K, Dc, tk_sub(tk_cst(P, False, 1), bm["A3p"]),
                               tk_sub(bm["A3p"], tk_sq(K, Dc, vp))))

def eval_t23(K, Dc, bm, sp):
    return tk_neg(tk_mul(P, K, Dc, tk_sub(bm["A2p"], bm["A3p"]),
                               tk_sub(bm["A3p"], tk_mul(P, K, Dc, bm["A2p"], tk_sq(K, Dc, sp)))))

def eval_fac4hat(K, Dc, bm, sp, vp, invV2V1):
    one = tk_cst(P, False, 1)
    rhoHat = tk_sub(bm["rhoBaseHat"], tk_mul(P, K, Dc, bm["A2p"], tk_cube(K, Dc, sp)))
    return tk_sub(bm["a3p4Hat"], tk_mul(P, K, Dc, tk_mul(P, K, Dc, tk_add(vp, one), rhoHat), invV2V1))

def eval_ew(K, Dc, bm, sp, vp, u12, u13, u23):
    sp2 = tk_sq(K, Dc, sp); sp3 = tk_mul(P, K, Dc, sp, sp2)
    vp2 = tk_sq(K, Dc, vp); vp3 = tk_mul(P, K, Dc, vp, vp2)
    a2_3 = tk_cube(K, Dc, bm["a2p"]); a2_4 = tk_sq(K, Dc, bm["A2p"])
    a3_3 = tk_cube(K, Dc, bm["a3p"]); a3_4 = tk_sq(K, Dc, bm["A3p"])
    u12_3 = tk_cube(K, Dc, u12); u13_3 = tk_cube(K, Dc, u13); u23_3 = tk_cube(K, Dc, u23)
    fac1 = tk_sub(tk_mul(P, K, Dc, vp3, u12_3), tk_mul(P, K, Dc, a3_3, u23_3))
    fac2 = tk_sub(tk_mul(P, K, Dc, a2_4, sp2), vp2)
    fac3 = tk_sub(tk_mul(P, K, Dc, vp3, u13_3), tk_mul(P, K, Dc, tk_mul(P, K, Dc, sp3, a2_3), u23_3))
    fac4 = tk_sub(a3_4, vp2)
    return tk_sub(tk_mul(P, K, Dc, tk_mul(P, K, Dc, bm["a3p"], sp), tk_mul(P, K, Dc, fac1, fac2)),
                     tk_mul(P, K, Dc, bm["a2p"], tk_mul(P, K, Dc, fac3, fac4)))

def eval_ew_deriv(Kd, Dc, bm, sp, vp, invV, u12, u13, u23):
    one = tk_cst(P, False, 1); c2 = tk_cst(P, False, 2); c3 = tk_cst(P, False, 3)
    sp2 = tk_sq(Kd, Dc, sp); sp3 = tk_mul(P, Kd, Dc, sp, sp2)
    vp2 = tk_sq(Kd, Dc, vp); vp3 = tk_mul(P, Kd, Dc, vp, vp2)
    a2_3 = tk_cube(Kd, Dc, bm["a2p"]); a2_4 = tk_sq(Kd, Dc, bm["A2p"])
    a3_3 = tk_cube(Kd, Dc, bm["a3p"]); a3_4 = tk_sq(Kd, Dc, bm["A3p"])
    u12_2 = tk_sq(Kd, Dc, u12); u12_3 = tk_mul(P, Kd, Dc, u12, u12_2); u12_5 = tk_mul(P, Kd, Dc, u12_2, u12_3)
    u13_2 = tk_sq(Kd, Dc, u13); u13_3 = tk_mul(P, Kd, Dc, u13, u13_2); u13_5 = tk_mul(P, Kd, Dc, u13_2, u13_3)
    u23_2 = tk_sq(Kd, Dc, u23); u23_3 = tk_mul(P, Kd, Dc, u23, u23_2); u23_5 = tk_mul(P, Kd, Dc, u23_2, u23_3)
    dv = tk_neg(tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, bm["mu2p"], bm["A2p"]), sp2), tk_sq(Kd, Dc, invV)))
    du12_3 = tk_neg(tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, c3, u12_5),
        tk_mul(P, Kd, Dc, tk_sub(one, bm["A2p"]), tk_sub(tk_mul(P, Kd, Dc, bm["A2p"], sp), tk_mul(P, Kd, Dc, vp, dv)))))
    du13_3 = tk_neg(tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, c3, u13_5),
        tk_mul(P, Kd, Dc, tk_sub(one, bm["A3p"]), tk_mul(P, Kd, Dc, vp, dv))))
    du23_3 = tk_neg(tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, c3, u23_5),
        tk_mul(P, Kd, Dc, tk_sub(bm["A2p"], bm["A3p"]), tk_mul(P, Kd, Dc, bm["A2p"], sp))))
    fac1 = tk_sub(tk_mul(P, Kd, Dc, vp3, u12_3), tk_mul(P, Kd, Dc, a3_3, u23_3))
    dfac1 = tk_sub(tk_add(tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, c3, tk_mul(P, Kd, Dc, vp2, dv)), u12_3), tk_mul(P, Kd, Dc, vp3, du12_3)),
                      tk_mul(P, Kd, Dc, a3_3, du23_3))
    fac2 = tk_sub(tk_mul(P, Kd, Dc, a2_4, sp2), vp2)
    dfac2 = tk_sub(tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, c2, a2_4), sp), tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, c2, vp), dv))
    dt1 = tk_mul(P, Kd, Dc, bm["a3p"], tk_add(tk_mul(P, Kd, Dc, fac1, fac2),
        tk_mul(P, Kd, Dc, sp, tk_add(tk_mul(P, Kd, Dc, dfac1, fac2), tk_mul(P, Kd, Dc, fac1, dfac2)))))
    fac3 = tk_sub(tk_mul(P, Kd, Dc, vp3, u13_3), tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, sp3, a2_3), u23_3))
    dfac3 = tk_sub(tk_add(tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, c3, tk_mul(P, Kd, Dc, vp2, dv)), u13_3), tk_mul(P, Kd, Dc, vp3, du13_3)),
                      tk_add(tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, c3, tk_mul(P, Kd, Dc, sp2, a2_3)), u23_3),
                                tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, sp3, a2_3), du23_3)))
    fac4 = tk_sub(a3_4, vp2)
    dfac4 = tk_neg(tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, c2, vp), dv))
    dt2 = tk_mul(P, Kd, Dc, bm["a2p"], tk_add(tk_mul(P, Kd, Dc, dfac3, fac4), tk_mul(P, Kd, Dc, fac3, dfac4)))
    return tk_sub(dt1, dt2)

def kill_branch_sn1(Kd, Dc, bm, sp, vp, u12, u13, u23):
    """whether a solution is excluded on the whole box: either N3 conj(N5) is not real, or its sign or the size of a product of masses contradicts the equations"""
    vp3 = tk_cube(Kd, Dc, vp); sp3 = tk_cube(Kd, Dc, sp)
    a2_3 = tk_cube(Kd, Dc, bm["a2p"]); a3_3 = tk_cube(Kd, Dc, bm["a3p"])
    n3 = tk_neg(tk_mul(P, Kd, Dc, bm["A2p"], tk_sub(vp3, sp3)))
    u12_3 = tk_cube(Kd, Dc, u12); u13_3 = tk_cube(Kd, Dc, u13); u23_3 = tk_cube(Kd, Dc, u23)
    q12 = tk_mul(P, Kd, Dc, vp3, tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, a2_3, sp3), u12_3))
    q13 = tk_mul(P, Kd, Dc, vp3, tk_mul(P, Kd, Dc, a3_3, u13_3))
    q23 = tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, a2_3, a3_3), sp3), u23_3)
    n5 = tk_add(tk_add(tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, bm["A2p"], bm["A3p"]), tk_sub(q12, q13)),
                             tk_mul(P, Kd, Dc, bm["A2p"], tk_sub(q13, q23))),
                   tk_mul(P, Kd, Dc, bm["A3p"], tk_sub(q23, q12)))
    n53 = tk_mul(P, Kd, Dc, n5, tk_conj(n3))
    if cb_nz(tk_toCB(P, Dc, tk_im(n53))):
        return True
    one = tk_cst(P, False, 1)
    s2 = tk_sq(Kd, Dc, sp); v2 = tk_sq(Kd, Dc, vp)
    c1 = tk_add(tk_add(tk_mul(P, Kd, Dc, bm["w1p"], s2), tk_mul(P, Kd, Dc, bm["w2p"], v2)),
                   tk_mul(P, Kd, Dc, bm["w3p"], tk_mul(P, Kd, Dc, s2, v2)))
    sc6 = tk_sq(Kd, Dc, tk_cube(Kd, Dc, tk_conj(sp)))
    p12_3 = tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, a2_3, sp3), u12_3)
    p13_3 = tk_mul(P, Kd, Dc, a3_3, u13_3)
    sum12 = tk_add(tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, bm["w2p"], tk_sub(one, bm["A2p"])), p12_3),
                      tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, bm["w3p"], tk_sub(one, bm["A3p"])), p13_3))
    z1 = tk_add(tk_mul(P, Kd, Dc, n3, sum12), tk_mul(P, Kd, Dc, bm["w3p"], n5))
    e3 = tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, tk_cube(Kd, Dc, c1), sc6),
                   tk_mul(P, Kd, Dc, tk_sq(Kd, Dc, z1), tk_sq(Kd, Dc, tk_conj(n3))))
    if cb_nz(tk_toCB(P, Dc, tk_im(e3))) or cb_reNeg(tk_toCB(P, Dc, e3)):
        return True
    c9 = tk_cst(P, False, 9); c24 = tk_cst(P, False, 24)
    def eval_hold_A(a12, a13, a23):
        n5_ = tk_neg(n5) if a12 is not u12 else n5
        n53_ = tk_mul(P, Kd, Dc, n5_, tk_conj(n3))
        Rh = tk_normSq(Kd, Dc, n3); Sh = tk_normSq(Kd, Dc, n5_); Qh = tk_re(n53_)
        e3re = tk_re(e3)
        sNorm12 = tk_sq(Kd, Dc, tk_cube(Kd, Dc, tk_normSq(Kd, Dc, sp)))
        uM = tk_add(tk_add(tk_mul(P, Kd, Dc, bm["w1p"], bm["w2p"]), tk_mul(P, Kd, Dc, bm["w1p"], bm["w3p"])),
                       tk_mul(P, Kd, Dc, bm["w2p"], bm["w3p"]))
        w3Q = tk_mul(P, Kd, Dc, bm["w3p"], Qh)
        w32S = tk_mul(P, Kd, Dc, tk_sq(Kd, Dc, bm["w3p"]), Sh)
        lhs = tk_mul(P, Kd, Dc, e3re, tk_add(Rh, tk_mul(P, Kd, Dc, c9, w3Q)))
        rhsB = tk_add(tk_add(tk_mul(P, Kd, Dc, uM, Rh), tk_mul(P, Kd, Dc, c9, w3Q)),
                         tk_mul(P, Kd, Dc, c24, w32S))
        return tk_sub(lhs, tk_mul(P, Kd, Dc, sNorm12, tk_cube(Kd, Dc, rhsB)))
    okP = cb_reNeg(tk_toCB(P, Dc, n53)) or cb_reNeg(tk_toCB(P, Dc, eval_hold_A(u12, u13, u23)))
    if not okP: return False
    okN = cb_reNeg(tk_toCB(P, Dc, tk_neg(n53))) or cb_reNeg(tk_toCB(P, Dc, eval_hold_A(tk_neg(u12), tk_neg(u13), tk_neg(u23))))
    return okN

def eval_ew_smalls(K, Dc, bm, r, vp, invV2V1, u12, u13, u23):
    sp = tk_mul(P, K, Dc, bm["mu2p"], r)
    sp2 = tk_sq(K, Dc, sp); sp3 = tk_mul(P, K, Dc, sp, sp2)
    vp2 = tk_sq(K, Dc, vp); vp3 = tk_mul(P, K, Dc, vp, vp2)
    a2_3 = tk_cube(K, Dc, bm["a2p"]); a2_4 = tk_sq(K, Dc, bm["A2p"]); a3_3 = tk_cube(K, Dc, bm["a3p"])
    u12_3 = tk_cube(K, Dc, u12); u13_3 = tk_cube(K, Dc, u13); u23_3 = tk_cube(K, Dc, u23)
    fac1 = tk_sub(tk_mul(P, K, Dc, vp3, u12_3), tk_mul(P, K, Dc, a3_3, u23_3))
    fac2 = tk_sub(tk_mul(P, K, Dc, a2_4, sp2), vp2)
    fac3 = tk_sub(tk_mul(P, K, Dc, vp3, u13_3), tk_mul(P, K, Dc, tk_mul(P, K, Dc, sp3, a2_3), u23_3))
    f4h = eval_fac4hat(K, Dc, bm, sp, vp, invV2V1)
    return tk_sub(tk_mul(P, K, Dc, tk_mul(P, K, Dc, bm["a3p"], r), tk_mul(P, K, Dc, fac1, fac2)),
                     tk_mul(P, K, Dc, bm["a2p"], tk_mul(P, K, Dc, fac3, f4h)))

def eval_ew_smalls_deriv(Kd, Dc, bm, r, vp, invV, invV2V1, u12, u13, u23):
    one = tk_cst(P, False, 1); c2 = tk_cst(P, False, 2); c3 = tk_cst(P, False, 3)
    sp = tk_mul(P, Kd, Dc, bm["mu2p"], r)
    sp2 = tk_sq(Kd, Dc, sp); sp3 = tk_mul(P, Kd, Dc, sp, sp2)
    vp2 = tk_sq(Kd, Dc, vp); vp3 = tk_mul(P, Kd, Dc, vp, vp2)
    a2_3 = tk_cube(Kd, Dc, bm["a2p"]); a2_4 = tk_sq(Kd, Dc, bm["A2p"]); a3_3 = tk_cube(Kd, Dc, bm["a3p"])
    u12_2 = tk_sq(Kd, Dc, u12); u12_3 = tk_mul(P, Kd, Dc, u12, u12_2); u12_5 = tk_mul(P, Kd, Dc, u12_2, u12_3)
    u13_2 = tk_sq(Kd, Dc, u13); u13_3 = tk_mul(P, Kd, Dc, u13, u13_2); u13_5 = tk_mul(P, Kd, Dc, u13_2, u13_3)
    u23_2 = tk_sq(Kd, Dc, u23); u23_3 = tk_mul(P, Kd, Dc, u23, u23_2); u23_5 = tk_mul(P, Kd, Dc, u23_2, u23_3)
    mu2_2 = tk_sq(Kd, Dc, bm["mu2p"])
    dv = tk_neg(tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, mu2_2, bm["A2p"]), sp2), tk_sq(Kd, Dc, invV)))
    du12_3 = tk_neg(tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, c3, u12_5),
        tk_mul(P, Kd, Dc, tk_sub(one, bm["A2p"]), tk_sub(tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, bm["A2p"], bm["mu2p"]), sp), tk_mul(P, Kd, Dc, vp, dv)))))
    du13_3 = tk_neg(tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, c3, u13_5),
        tk_mul(P, Kd, Dc, tk_sub(one, bm["A3p"]), tk_mul(P, Kd, Dc, vp, dv))))
    du23_3 = tk_neg(tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, c3, u23_5),
        tk_mul(P, Kd, Dc, tk_sub(bm["A2p"], bm["A3p"]), tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, bm["A2p"], bm["mu2p"]), sp))))
    fac1 = tk_sub(tk_mul(P, Kd, Dc, vp3, u12_3), tk_mul(P, Kd, Dc, a3_3, u23_3))
    dfac1 = tk_sub(tk_add(tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, c3, tk_mul(P, Kd, Dc, vp2, dv)), u12_3), tk_mul(P, Kd, Dc, vp3, du12_3)),
                      tk_mul(P, Kd, Dc, a3_3, du23_3))
    fac2 = tk_sub(tk_mul(P, Kd, Dc, a2_4, sp2), vp2)
    dfac2 = tk_sub(tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, c2, tk_mul(P, Kd, Dc, a2_4, bm["mu2p"])), sp),
                      tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, c2, vp), dv))
    dt1 = tk_mul(P, Kd, Dc, bm["a3p"], tk_add(tk_mul(P, Kd, Dc, fac1, fac2),
        tk_mul(P, Kd, Dc, r, tk_add(tk_mul(P, Kd, Dc, dfac1, fac2), tk_mul(P, Kd, Dc, fac1, dfac2)))))
    fac3 = tk_sub(tk_mul(P, Kd, Dc, vp3, u13_3), tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, sp3, a2_3), u23_3))
    dfac3 = tk_sub(tk_add(tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, c3, tk_mul(P, Kd, Dc, vp2, dv)), u13_3), tk_mul(P, Kd, Dc, vp3, du13_3)),
                      tk_add(tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, c3, tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, bm["mu2p"], sp2), a2_3)), u23_3),
                                tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, sp3, a2_3), du23_3)))
    f4h = eval_fac4hat(Kd, Dc, bm, sp, vp, invV2V1)
    df4h = tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, c2, tk_mul(P, Kd, Dc, bm["mu2p"], bm["A2p"])), tk_mul(P, Kd, Dc, sp2, invV))
    dt2 = tk_mul(P, Kd, Dc, bm["a2p"], tk_add(tk_mul(P, Kd, Dc, dfac3, f4h), tk_mul(P, Kd, Dc, fac3, df4h)))
    return tk_sub(dt1, dt2)

def kill_old_sn1(Kd, Dc, bm, sp, vp, invV, u12, u23):
    """exclusion by the inequality between means, with another body as reference"""
    T = 1 << P; one = tk_cst(P, False, 1); M = lambda a, b: tk_mul(P, Kd, Dc, a, b); up = lambda f: cb_up(tk_toCB(P, Dc, f))
    sp2 = tk_sq(Kd, Dc, sp)
    c = up(tk_add(tk_add(bm["w2p"], M(bm["w1p"], M(sp2, tk_sq(Kd, Dc, invV)))), M(bm["w3p"], sp2)))
    z = up(M(M(bm["w1p"], tk_sub(bm["A2p"], one)), M(bm["a2p"], M(tk_cube(Kd, Dc, u12), tk_cube(Kd, Dc, vp))))) + \
        up(M(M(bm["w3p"], tk_sub(bm["A2p"], bm["A3p"])), M(bm["a2p"], M(tk_cube(Kd, Dc, bm["a3p"]), tk_cube(Kd, Dc, u23)))))
    uM = tk_add(tk_add(M(bm["w1p"], bm["w2p"]), M(bm["w1p"], bm["w3p"])), M(bm["w2p"], bm["w3p"]))
    b = tk_toCB(P, Dc, uM); u = max(0, b[0] - (b[1] + b[4] + 1))
    if not cb_reNeg(tk_toCB(P, Dc, tk_sub(tk_ofPt((u, 0, 0, 0)), uM))): return False
    c3 = c * c * c
    return c3 * (z * z) < u * u * u * (T * T) and c3 * (2 * z * T + 9 * (z * z)) <= 27 * (u * u) * (T * T * T) and c3 * (T + 18 * z) <= (72 * (u * u) + 243 * (u * T)) * (T * T) and 9 * c3 <= (1296 * u + 729 * T) * (T * T)

def kill_branch_smalls(Kd, Dc, bm, r, vp, u12, u13, u23):
    one = tk_cst(P, False, 1)
    sp = tk_mul(P, Kd, Dc, bm["mu2p"], r)
    if kill_branch_sn1(Kd, Dc, bm, sp, vp, u12, u13, u23): return True
    sp3 = tk_cube(Kd, Dc, sp); r2 = tk_sq(Kd, Dc, r)
    vp2 = tk_sq(Kd, Dc, vp); vp3 = tk_mul(P, Kd, Dc, vp, vp2)
    a2_3 = tk_cube(Kd, Dc, bm["a2p"]); a3_3 = tk_cube(Kd, Dc, bm["a3p"])
    u12_3 = tk_cube(Kd, Dc, u12); u13_3 = tk_cube(Kd, Dc, u13); u23_3 = tk_cube(Kd, Dc, u23)
    c1Hat = tk_add(tk_mul(P, Kd, Dc, bm["w1p"], tk_add(tk_mul(P, Kd, Dc, bm["mu2p"], r2), vp2)),
                      tk_mul(P, Kd, Dc, bm["w3p"], tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, bm["mu2p"], r2), vp2)))
    n3 = tk_neg(tk_mul(P, Kd, Dc, bm["A2p"], tk_sub(vp3, sp3)))
    tA = tk_mul(P, Kd, Dc, n3, tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, bm["w2p"], tk_sub(one, bm["A2p"])), tk_mul(P, Kd, Dc, a2_3, u12_3)))
    tB = tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, bm["A2p"], bm["w3p"]), tk_mul(P, Kd, Dc, tk_sub(one, bm["A3p"]), tk_mul(P, Kd, Dc, a3_3, u13_3)))
    tC = tk_mul(P, Kd, Dc, bm["w3p"], tk_add(
        tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, bm["A3p"], tk_sub(bm["A2p"], one)), tk_mul(P, Kd, Dc, vp3, tk_mul(P, Kd, Dc, a2_3, u12_3))),
        tk_mul(P, Kd, Dc, tk_sub(bm["A3p"], bm["A2p"]), tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, a2_3, a3_3), u23_3))))
    z1Hat = tk_add(tk_add(tA, tB), tC)
    e3h = tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, tk_cube(Kd, Dc, c1Hat), tk_sq(Kd, Dc, z1Hat)),
                    tk_sq(Kd, Dc, tk_conj(n3)))
    return cb_nz(tk_toCB(P, Dc, tk_im(e3h))) or cb_reNeg(tk_toCB(P, Dc, e3h))

def eval_rho_B(K, Dc, bm, z):
    return tk_neg(tk_add(tk_mul(P, K, Dc, bm["A2p"], tk_cube(K, Dc, z)), tk_mul(P, K, Dc, bm["mu3p"], bm["A3p"])))

def eval_t12_B(K, Dc, bm, z, vp):
    return tk_mul(P, K, Dc, tk_sub(tk_cst(P, False, 1), bm["A2p"]),
                     tk_sub(tk_mul(P, K, Dc, bm["A2p"], tk_sq(K, Dc, z)), tk_mul(P, K, Dc, bm["tau1_2"], tk_sq(K, Dc, vp))))

def eval_t23_B(K, Dc, bm, z):
    return tk_neg(tk_mul(P, K, Dc, tk_sub(bm["A2p"], bm["A3p"]),
                               tk_sub(tk_mul(P, K, Dc, bm["tau1_2"], bm["A3p"]), tk_mul(P, K, Dc, bm["A2p"], tk_sq(K, Dc, z)))))

def eval_ew_B(K, Dc, bm, z, vp, u12h, u13, u23h):
    z2 = tk_sq(K, Dc, z); z3 = tk_mul(P, K, Dc, z, z2)
    vp2 = tk_sq(K, Dc, vp); vp3 = tk_mul(P, K, Dc, vp, vp2)
    a2_3 = tk_cube(K, Dc, bm["a2p"]); a2_4 = tk_sq(K, Dc, bm["A2p"])
    a3_3 = tk_cube(K, Dc, bm["a3p"]); a3_4 = tk_sq(K, Dc, bm["A3p"])
    u12_3 = tk_cube(K, Dc, u12h); u13_3 = tk_cube(K, Dc, u13); u23_3 = tk_cube(K, Dc, u23h)
    fac1 = tk_sub(tk_mul(P, K, Dc, vp3, u12_3), tk_mul(P, K, Dc, a3_3, u23_3))
    fac2 = tk_sub(tk_mul(P, K, Dc, a2_4, z2), tk_mul(P, K, Dc, bm["tau1_2"], vp2))
    fac3 = tk_sub(tk_mul(P, K, Dc, vp3, u13_3), tk_mul(P, K, Dc, tk_mul(P, K, Dc, z3, a2_3), u23_3))
    fac4 = tk_sub(a3_4, vp2)
    return tk_sub(tk_mul(P, K, Dc, tk_mul(P, K, Dc, bm["a3p"], z), tk_mul(P, K, Dc, fac1, fac2)),
                     tk_mul(P, K, Dc, bm["a2p"], tk_mul(P, K, Dc, fac3, fac4)))

def eval_ew_B_deriv(Kd, Dc, bm, z, vp, invV, u12h, u13, u23h):
    one = tk_cst(P, False, 1); c2 = tk_cst(P, False, 2); c3 = tk_cst(P, False, 3)
    z2 = tk_sq(Kd, Dc, z); z3 = tk_mul(P, Kd, Dc, z, z2)
    vp2 = tk_sq(Kd, Dc, vp); vp3 = tk_mul(P, Kd, Dc, vp, vp2)
    a2_3 = tk_cube(Kd, Dc, bm["a2p"]); a2_4 = tk_sq(Kd, Dc, bm["A2p"])
    a3_3 = tk_cube(Kd, Dc, bm["a3p"]); a3_4 = tk_sq(Kd, Dc, bm["A3p"])
    u12_2 = tk_sq(Kd, Dc, u12h); u12_3 = tk_mul(P, Kd, Dc, u12h, u12_2); u12_5 = tk_mul(P, Kd, Dc, u12_2, u12_3)
    u13_2 = tk_sq(Kd, Dc, u13); u13_3 = tk_mul(P, Kd, Dc, u13, u13_2); u13_5 = tk_mul(P, Kd, Dc, u13_2, u13_3)
    u23_2 = tk_sq(Kd, Dc, u23h); u23_3 = tk_mul(P, Kd, Dc, u23h, u23_2); u23_5 = tk_mul(P, Kd, Dc, u23_2, u23_3)
    dv = tk_neg(tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, bm["A2p"], z2), tk_sq(Kd, Dc, invV)))
    du12_3 = tk_neg(tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, c3, u12_5),
        tk_mul(P, Kd, Dc, tk_sub(one, bm["A2p"]),
                  tk_sub(tk_mul(P, Kd, Dc, bm["A2p"], z), tk_mul(P, Kd, Dc, bm["tau1_2"], tk_mul(P, Kd, Dc, vp, dv))))))
    du13_3 = tk_neg(tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, c3, u13_5),
        tk_mul(P, Kd, Dc, tk_sub(one, bm["A3p"]), tk_mul(P, Kd, Dc, vp, dv))))
    du23_3 = tk_neg(tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, c3, u23_5),
        tk_mul(P, Kd, Dc, tk_sub(bm["A2p"], bm["A3p"]), tk_mul(P, Kd, Dc, bm["A2p"], z))))
    fac1 = tk_sub(tk_mul(P, Kd, Dc, vp3, u12_3), tk_mul(P, Kd, Dc, a3_3, u23_3))
    dfac1 = tk_sub(tk_add(tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, c3, tk_mul(P, Kd, Dc, vp2, dv)), u12_3), tk_mul(P, Kd, Dc, vp3, du12_3)),
                      tk_mul(P, Kd, Dc, a3_3, du23_3))
    fac2 = tk_sub(tk_mul(P, Kd, Dc, a2_4, z2), tk_mul(P, Kd, Dc, bm["tau1_2"], vp2))
    dfac2 = tk_sub(tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, c2, a2_4), z),
                      tk_mul(P, Kd, Dc, bm["tau1_2"], tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, c2, vp), dv)))
    dt1 = tk_mul(P, Kd, Dc, bm["a3p"], tk_add(tk_mul(P, Kd, Dc, fac1, fac2),
        tk_mul(P, Kd, Dc, z, tk_add(tk_mul(P, Kd, Dc, dfac1, fac2), tk_mul(P, Kd, Dc, fac1, dfac2)))))
    fac3 = tk_sub(tk_mul(P, Kd, Dc, vp3, u13_3), tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, z3, a2_3), u23_3))
    dfac3 = tk_sub(tk_add(tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, c3, tk_mul(P, Kd, Dc, vp2, dv)), u13_3), tk_mul(P, Kd, Dc, vp3, du13_3)),
                      tk_add(tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, c3, tk_mul(P, Kd, Dc, z2, a2_3)), u23_3),
                                tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, z3, a2_3), du23_3)))
    fac4 = tk_sub(a3_4, vp2)
    dfac4 = tk_neg(tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, c2, vp), dv))
    dt2 = tk_mul(P, Kd, Dc, bm["a2p"], tk_add(tk_mul(P, Kd, Dc, dfac3, fac4), tk_mul(P, Kd, Dc, fac3, dfac4)))
    return tk_sub(dt1, dt2)

def kill_branch_B(Kd, Dc, bm, z, vp, u12h, u13, u23h):
    z2 = tk_sq(Kd, Dc, z); z3 = tk_mul(P, Kd, Dc, z, z2)
    vp2 = tk_sq(Kd, Dc, vp); vp3 = tk_mul(P, Kd, Dc, vp, vp2)
    a2_3 = tk_cube(Kd, Dc, bm["a2p"]); a3_3 = tk_cube(Kd, Dc, bm["a3p"])
    u12_3 = tk_cube(Kd, Dc, u12h); u13_3 = tk_cube(Kd, Dc, u13); u23_3 = tk_cube(Kd, Dc, u23h)
    n3B = tk_neg(tk_mul(P, Kd, Dc, bm["A2p"], tk_sub(tk_mul(P, Kd, Dc, bm["mu2p"], vp3), z3)))
    q12 = tk_mul(P, Kd, Dc, vp3, tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, a2_3, z3), u12_3))
    q13 = tk_mul(P, Kd, Dc, vp3, tk_mul(P, Kd, Dc, a3_3, u13_3))
    q23 = tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, a2_3, a3_3), z3), u23_3)
    n5B = tk_add(tk_add(tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, bm["A2p"], bm["A3p"]), tk_sub(q12, q13)),
                              tk_mul(P, Kd, Dc, bm["A2p"], tk_sub(q13, q23))),
                    tk_mul(P, Kd, Dc, bm["A3p"], tk_sub(q23, q12)))
    n3Bc = tk_conj(n3B)
    n53 = tk_mul(P, Kd, Dc, n5B, n3Bc)
    if cb_nz(tk_toCB(P, Dc, tk_im(n53))):
        return True
    one = tk_cst(P, False, 1)
    c1B = tk_add(tk_add(tk_mul(P, Kd, Dc, bm["w1p"], z2),
                              tk_mul(P, Kd, Dc, bm["w2p"], tk_mul(P, Kd, Dc, bm["tau1_2"], vp2))),
                    tk_mul(P, Kd, Dc, bm["w3p"], tk_mul(P, Kd, Dc, z2, vp2)))
    sum12B = tk_add(tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, bm["w2p"], tk_sub(one, bm["A2p"])),
                                 tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, a2_3, z3), u12_3)),
                       tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, bm["w3p"], tk_sub(one, bm["A3p"])),
                                 tk_mul(P, Kd, Dc, a3_3, u13_3)))
    z1B = tk_add(tk_mul(P, Kd, Dc, n3B, sum12B), tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, bm["mu2p"], bm["w3p"]), n5B))
    zc6 = tk_sq(Kd, Dc, tk_cube(Kd, Dc, tk_conj(z)))
    e3B = tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, tk_cube(Kd, Dc, c1B), zc6),
                    tk_mul(P, Kd, Dc, tk_sq(Kd, Dc, z1B), tk_sq(Kd, Dc, n3Bc)))
    if cb_nz(tk_toCB(P, Dc, tk_im(e3B))) or cb_reNeg(tk_toCB(P, Dc, e3B)):
        return True
    c9 = tk_cst(P, False, 9); c24 = tk_cst(P, False, 24)
    e3re = tk_re(e3B)
    RhB = tk_normSq(Kd, Dc, n3B)
    uM = tk_add(tk_add(tk_mul(P, Kd, Dc, bm["w1p"], bm["w2p"]), tk_mul(P, Kd, Dc, bm["w1p"], bm["w3p"])),
                   tk_mul(P, Kd, Dc, bm["w2p"], bm["w3p"]))
    mw3 = tk_mul(P, Kd, Dc, bm["mu2p"], bm["w3p"])
    zN12 = tk_sq(Kd, Dc, tk_cube(Kd, Dc, tk_normSq(Kd, Dc, z)))
    def eval_hold_hat_B(neg_flag):
        u12_ = tk_neg(u12h) if neg_flag else u12h
        u13_ = tk_neg(u13) if neg_flag else u13
        u23_ = tk_neg(u23h) if neg_flag else u23h
        u12_3_ = tk_neg(u12_3) if neg_flag else u12_3
        u13_2_ = tk_sq(Kd, Dc, u13_)
        u13_3_ = tk_mul(P, Kd, Dc, u13_, u13_2_)
        n5_ = tk_neg(n5B) if neg_flag else n5B
        half = tk_half(); c2 = tk_cst(P, False, 2); c3 = tk_cst(P, False, 3)
        c9 = tk_cst(P, False, 9); c24 = tk_cst(P, False, 24)
        oneVp2 = tk_add(one, vp2)
        A3pDiff = tk_neg(tk_mul(P, Kd, Dc, tk_sub(bm["a3p"], one), bm["a3pDiffHat"]))
        c1_0 = tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, bm["w1p"], z2), oneVp2)
        c1_1 = tk_mul(P, Kd, Dc, bm["w1p"], tk_add(
            tk_mul(P, Kd, Dc, bm["tau1_2"], vp2),
            tk_mul(P, Kd, Dc, bm["mu3Hat"], tk_mul(P, Kd, Dc, z2, vp2))))
        c1B_ = tk_add(c1_0, tk_mul(P, Kd, Dc, bm["mu2p"], c1_1))
        a3_3_diff = tk_mul(P, Kd, Dc, bm["a3pDiffHat"], tk_add(tk_sub(tk_sq(Kd, Dc, bm["a3p"]), bm["a3p"]), one))
        fA3_diff = tk_sub(tk_add(tk_mul(P, Kd, Dc, c2, a3_3_diff), A3pDiff),
                             tk_mul(P, Kd, Dc, bm["mu2p"], tk_mul(P, Kd, Dc, A3pDiff, a3_3_diff)))
        w3A3_diff = tk_mul(P, Kd, Dc, bm["w1p"], tk_add(
            tk_sub(fA3_diff, tk_mul(P, Kd, Dc, c2, bm["mu3Hat"])),
            tk_mul(P, Kd, Dc, bm["mu2p"], tk_mul(P, Kd, Dc, bm["mu3Hat"], fA3_diff))))
        z1_0 = tk_neg(tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, c2, bm["w1p"]), tk_mul(P, Kd, Dc, n3B, u13_3_)))
        z1_1 = tk_add(tk_mul(P, Kd, Dc, n3B, tk_add(
            tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, bm["w1p"], tk_sub(one, bm["A2p"])),
                      tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, a2_3, z3), u12_3_)),
            tk_mul(P, Kd, Dc, w3A3_diff, u13_3_))),
            tk_mul(P, Kd, Dc, bm["w3p"], n5_))
        z1B_ = tk_add(z1_0, tk_mul(P, Kd, Dc, bm["mu2p"], z1_1))
        c3_diff = tk_add(tk_add(
            tk_mul(P, Kd, Dc, c3, tk_mul(P, Kd, Dc, tk_sq(Kd, Dc, c1_0), c1_1)),
            tk_mul(P, Kd, Dc, c3, tk_mul(P, Kd, Dc, bm["mu2p"], tk_mul(P, Kd, Dc, c1_0, tk_sq(Kd, Dc, c1_1))))),
            tk_mul(P, Kd, Dc, tk_sq(Kd, Dc, bm["mu2p"]), tk_cube(Kd, Dc, c1_1)))
        z2_diff = tk_add(tk_mul(P, Kd, Dc, c2, tk_mul(P, Kd, Dc, z1_0, z1_1)),
                            tk_mul(P, Kd, Dc, bm["mu2p"], tk_sq(Kd, Dc, z1_1)))
        cz_diff = tk_add(tk_mul(P, Kd, Dc, tk_cube(Kd, Dc, c1_0), z2_diff),
                            tk_mul(P, Kd, Dc, c3_diff, tk_sq(Kd, Dc, z1B_)))
        T13_diff = tk_neg(tk_sub(tk_add(tk_mul(P, Kd, Dc, A3pDiff, oneVp2),
                                                 tk_mul(P, Kd, Dc, c2, A3pDiff)),
                                       tk_mul(P, Kd, Dc, bm["mu2p"], tk_sq(Kd, Dc, A3pDiff))))
        xU = tk_neg(tk_mul(P, Kd, Dc, T13_diff, u13_2_))
        mxU = tk_mul(P, Kd, Dc, bm["mu2p"], xU)
        U13_diff = tk_mul(P, Kd, Dc, xU, tk_add(tk_add(c3, tk_mul(P, Kd, Dc, c3, mxU)), tk_sq(Kd, Dc, mxU)))
        w1_2 = tk_sq(Kd, Dc, bm["w1p"]); w1_4 = tk_sq(Kd, Dc, w1_2)
        w1_5 = tk_mul(P, Kd, Dc, bm["w1p"], w1_4); w1_6 = tk_mul(P, Kd, Dc, w1_2, w1_4)
        oneM3 = tk_add(one, bm["mu3Hat"])
        uM_diff = tk_mul(P, Kd, Dc, bm["w1p"], tk_add(tk_mul(P, Kd, Dc, oneM3, bm["w1p"]), bm["w3p"]))
        uM3_diff = tk_mul(P, Kd, Dc, uM_diff, tk_add(tk_add(tk_sq(Kd, Dc, uM), tk_mul(P, Kd, Dc, uM, w1_2)), w1_4))
        w5_uM3_diff2 = tk_sub(tk_mul(P, Kd, Dc, w1_6, oneM3), tk_mul(P, Kd, Dc, c2, uM3_diff))
        RhB2 = tk_sq(Kd, Dc, RhB)
        e3_diff2 = tk_add(
            tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, zN12, RhB2),
                      tk_add(tk_mul(P, Kd, Dc, w1_5, U13_diff), w5_uM3_diff2)),
            tk_mul(P, Kd, Dc, c2, tk_mul(P, Kd, Dc, cz_diff, tk_mul(P, Kd, Dc, zc6, tk_sq(Kd, Dc, n3Bc)))))
        e3B_ = tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, tk_cube(Kd, Dc, c1B_), zc6),
                         tk_mul(P, Kd, Dc, tk_sq(Kd, Dc, z1B_), tk_sq(Kd, Dc, n3Bc)))
        QhB = tk_re(tk_mul(P, Kd, Dc, n5_, n3Bc))
        ShB = tk_normSq(Kd, Dc, n5_)
        w3Q9 = tk_mul(P, Kd, Dc, c9, tk_mul(P, Kd, Dc, bm["w3p"], QhB))
        delR = tk_add(w3Q9, tk_mul(P, Kd, Dc, c24, tk_mul(P, Kd, Dc, bm["mu2p"], tk_mul(P, Kd, Dc, tk_sq(Kd, Dc, bm["w3p"]), ShB))))
        uMR = tk_mul(P, Kd, Dc, uM, RhB)
        mdelR = tk_mul(P, Kd, Dc, bm["mu2p"], delR)
        rhsCub = tk_mul(P, Kd, Dc, delR, tk_add(tk_add(
            tk_mul(P, Kd, Dc, c3, tk_sq(Kd, Dc, uMR)),
            tk_mul(P, Kd, Dc, c3, tk_mul(P, Kd, Dc, uMR, mdelR))),
            tk_sq(Kd, Dc, mdelR)))
        return tk_sub(
            tk_add(tk_mul(P, Kd, Dc, tk_re(e3_diff2), RhB),
                      tk_mul(P, Kd, Dc, c2, tk_mul(P, Kd, Dc, tk_re(e3B_), w3Q9))),
            tk_mul(P, Kd, Dc, c2, tk_mul(P, Kd, Dc, zN12, rhsCub)))
    okP = cb_reNeg(tk_toCB(P, Dc, n53)) or cb_reNeg(tk_toCB(P, Dc, eval_hold_hat_B(False)))
    if not okP: return False
    okN = cb_reNeg(tk_toCB(P, Dc, tk_neg(n53))) or cb_reNeg(tk_toCB(P, Dc, eval_hold_hat_B(True)))
    return okN

def pmul(a, b):
    o = [mp.mpc(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): o[i + j] += x * y
    return o

def ppow(a, k):
    r = [mp.mpc(1)]
    for _ in range(k): r = pmul(r, a)
    return r

def padd(a, b, s=1):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + s * (b[i] if i < len(b) else 0) for i in range(n)]

def solve_tau1_0_roots(x0_mp):
    """the 120 solutions at tau1 = 0: 48 single, 6 pairs, 2 groups of four, 4 small ones, 48 that go to infinity"""
    b0 = eval_base_sn1_num(x0_mp, mp.mpf(0))
    a2, a2p, A2p, mu3h = b0["a2"], b0["a2p"], b0["A2p"], b0["mu3Hat"]
    simples = []
    for vp in (W1, W1 ** 2):
        T12 = [(1 - A2p) * (-vp ** 2), (1 - A2p) * A2p]
        T23 = [(1 + A2p), (1 + A2p) * A2p]
        P2 = pmul([0, 1], ppow([-vp ** 2, A2p ** 2], 2))
        Q2 = pmul([0, vp ** 4], ppow([1, -A2p ** 2], 2))
        u13_0 = 1 / mp.sqrt(2 * (1 + vp ** 2))
        C2 = (a2p * u13_0 ** 3 * (1 - vp ** 2)) ** 2
        T12_3 = ppow(T12, 3); T23_3 = ppow(T23, 3)
        L = padd(padd(pmul(P2, T23_3), pmul(Q2, T12_3), -1), [C2 * c for c in pmul(T12_3, T23_3)], -1)
        R = [4 * C2 * c for c in pmul(pmul(Q2, ppow(T12_3, 2)), T23_3)]
        PolyW = padd(ppow(L, 2), R, -1)
        while len(PolyW) > 1 and abs(PolyW[-1]) < 1e-35: PolyW.pop()
        for wr in mp.polyroots(list(reversed(PolyW)), maxsteps=2000, extraprec=60):
            s0 = mp.sqrt(wr)
            for sp in (s0, -s0):
                u12_0 = 1 / mp.sqrt((1 - A2p) * (A2p * sp ** 2 - vp ** 2))
                u23 = 1 / mp.sqrt((1 + A2p) * (1 + A2p * sp ** 2))
                best = (mp.mpf("1e99"), None)
                for s12 in (1, -1):
                    for s13 in (1, -1):
                        ew = (-sp * ((s12 * u12_0) ** 3 + u23 ** 3) * (A2p ** 2 * sp ** 2 - vp ** 2)
                              - a2p * ((s13 * u13_0) ** 3 - sp ** 3 * a2p ** 3 * u23 ** 3) * (1 - vp ** 2))
                        if abs(ew) < best[0]: best = (abs(ew), (s12 * u12_0, s13 * u13_0))
                assert best[0] < mp.mpf("1e-25"), f"simple res {best[0]}"
                simples.append(dict(sp=sp, vp=vp, u12=best[1][0], u13=best[1][1], u23=u23))
    assert len(simples) == 48
    pairs = []
    for m in range(3):
        k = (W1 ** m) * (1 + A2p) / (1 - A2p); w = (1 + k) / (1 - k); s0 = mp.sqrt(w / A2p)
        for sp in (s0, -s0):
            u23 = 1 / mp.sqrt((1 + A2p) * (1 + A2p * sp ** 2))
            u12_a = 1 / mp.sqrt((1 - A2p) * (A2p * sp ** 2 - 1))
            u12 = u12_a if abs(u12_a ** 3 + u23 ** 3) < abs((-u12_a) ** 3 + u23 ** 3) else -u12_a
            pairs.append(dict(sp=sp, vp=mp.mpc(1), u12=u12, u13=mp.mpc("0.5"), u23=u23))
    cl4s = []
    for sp in (1 / A2p, -1 / A2p):
        u12 = 1 / mp.sqrt((1 - A2p) * (1 / A2p - 1))
        u23 = 1 / mp.sqrt((1 + A2p) * (1 + 1 / A2p))
        cl4s.append(dict(sp=sp, vp=mp.mpc(1), u12=u12, u13=mp.mpc("0.5"), u23=u23))
    f4h = 2 * mu3h - mp.mpf(8) / 3 * a2
    u12_s = 1 / mp.sqrt(A2p - 1); u23_s = 1 / mp.sqrt(A2p + 1); u13_s = mp.mpc("0.5")
    smalls = []
    for s12 in (1, -1):
        for s13 in (1, -1):
            u12 = s12 * u12_s; u13 = s13 * u13_s
            r = a2p * u13 ** 3 * f4h / (u12 ** 3 + u23_s ** 3)
            smalls.append(dict(r=r, vp=mp.mpc(1), u12=u12, u13=u13, u23=u23_s))
    c12_0 = ((1 - A2p) * A2p) ** (-mp.mpf("1.5"))
    c23_0 = ((1 + A2p) * A2p) ** (-mp.mpf("1.5"))
    chartBs = []
    for s12 in (1, -1):
        c12 = s12 * c12_0
        L = pmul([0, 0, 1], pmul([1, 0, -1], [1, 0, -1]))
        R = pmul([8 * a2p ** 6], pmul(ppow([1, 0, 1], 3), ppow([c23_0, c12], 2)))
        P8 = padd(L, R, -1)
        for vp in mp.polyroots(list(reversed(P8)), maxsteps=2000, extraprec=60):
            z0 = mp.cbrt((1 - vp ** 3) / A2p)
            for k in range(3):
                z = z0 * (W1 ** k)
                u12h_0 = 1 / mp.sqrt((1 - A2p) * A2p * z ** 2)
                u23h_0 = 1 / mp.sqrt((1 + A2p) * A2p * z ** 2)
                u13_0 = 1 / mp.sqrt(2 * (1 + vp ** 2))
                best = (mp.mpf("1e99"), None)
                for su12 in (1, -1):
                    for su13 in (1, -1):
                        u12h = su12 * u12h_0; u13 = su13 * u13_0; u23h = u23h_0
                        ew = (-z * (vp ** 3 * u12h ** 3 + u23h ** 3) * (A2p ** 2 * z ** 2)
                              - a2p * (vp ** 3 * u13 ** 3 - z ** 3 * a2p ** 3 * u23h ** 3) * (1 - vp ** 2))
                        if abs(ew) < best[0]: best = (abs(ew), (u12h, u13, u23h))
                assert best[0] < mp.mpf("1e-25"), f"chartB res {best[0]}"
                chartBs.append(dict(z=z, vp=vp, u12h=best[1][0], u13=best[1][1], u23h=best[1][2]))
    assert len(chartBs) == 48
    return simples, pairs, cl4s, smalls, chartBs

def polish_chartA(b, sp, vp, u12, u13, u23, sgn12=1, sgn13=1):
    A2p, A3p, a2p, a3p, mu2p, mu3p = b["A2p"], b["A3p"], b["a2p"], b["a3p"], b["mu2p"], b["mu3p"]
    for _ in range(40):
        rho = -(mu2p * A2p * sp ** 3 + mu3p * A3p)
        vp = min((mp.cbrt(rho) * (W1 ** m) for m in range(3)), key=lambda z: abs(z - vp))
        t12 = (1 - A2p) * (A2p * sp ** 2 - vp ** 2)
        t13 = -(1 - A3p) * (A3p - vp ** 2)
        t23 = -(A2p - A3p) * (A3p - A2p * sp ** 2)
        u12 = min((1 / mp.sqrt(t12), -1 / mp.sqrt(t12)), key=lambda z: abs(z - u12))
        u13 = min((1 / mp.sqrt(t13), -1 / mp.sqrt(t13)), key=lambda z: abs(z - u13))
        u23 = min((1 / mp.sqrt(t23), -1 / mp.sqrt(t23)), key=lambda z: abs(z - u23))
        u12s = sgn12 * u12; u13s = sgn13 * u13
        ew = (a3p * sp * (vp ** 3 * u12s ** 3 - a3p ** 3 * u23 ** 3) * (A2p ** 2 * sp ** 2 - vp ** 2)
              - a2p * (vp ** 3 * u13s ** 3 - sp ** 3 * a2p ** 3 * u23 ** 3) * (a3p ** 4 - vp ** 2))
        if abs(ew) < mp.mpf("1e-44"): break
        dv = -mu2p * A2p * sp ** 2 / (vp ** 2)
        du12_3 = -3 * u12s ** 5 * (1 - A2p) * (A2p * sp - vp * dv)
        du13_3 = -3 * u13s ** 5 * (1 - A3p) * vp * dv
        du23_3 = -3 * u23 ** 5 * (A2p - A3p) * A2p * sp
        fac1 = vp ** 3 * u12s ** 3 - a3p ** 3 * u23 ** 3
        dfac1 = 3 * vp ** 2 * dv * u12s ** 3 + vp ** 3 * du12_3 - a3p ** 3 * du23_3
        fac2 = A2p ** 2 * sp ** 2 - vp ** 2; dfac2 = 2 * A2p ** 2 * sp - 2 * vp * dv
        dt1 = a3p * (fac1 * fac2 + sp * (dfac1 * fac2 + fac1 * dfac2))
        fac3 = vp ** 3 * u13s ** 3 - sp ** 3 * a2p ** 3 * u23 ** 3
        dfac3 = 3 * vp ** 2 * dv * u13s ** 3 + vp ** 3 * du13_3 - (3 * sp ** 2 * a2p ** 3 * u23 ** 3 + sp ** 3 * a2p ** 3 * du23_3)
        fac4 = a3p ** 4 - vp ** 2; dfac4 = -2 * vp * dv
        dew = dt1 - a2p * (dfac3 * fac4 + fac3 * dfac4)
        step = ew / dew
        ms = max(mp.mpf("0.02"), mp.mpf("0.15") * abs(sp))
        if abs(step) > ms: step = step * ms / abs(step)
        sp -= step
    return sp, vp, u12, u13, u23

def polish_smalls(b, r, vp, u12, u13, u23):
    A2p, A3p, a2p, a3p, mu2p, mu3p = b["A2p"], b["A3p"], b["a2p"], b["a3p"], b["mu2p"], b["mu3p"]
    a3p4Hat, rhoBaseHat = b["a3p4Hat"], b["rhoBaseHat"]
    for _ in range(40):
        sp = mu2p * r
        rho = -(mu2p * A2p * sp ** 3 + mu3p * A3p)
        vp = min((mp.cbrt(rho) * (W1 ** m) for m in range(3)), key=lambda z: abs(z - vp))
        t12 = (1 - A2p) * (A2p * sp ** 2 - vp ** 2)
        t13 = -(1 - A3p) * (A3p - vp ** 2)
        t23 = -(A2p - A3p) * (A3p - A2p * sp ** 2)
        u12 = min((1 / mp.sqrt(t12), -1 / mp.sqrt(t12)), key=lambda z: abs(z - u12))
        u13 = min((1 / mp.sqrt(t13), -1 / mp.sqrt(t13)), key=lambda z: abs(z - u13))
        u23 = min((1 / mp.sqrt(t23), -1 / mp.sqrt(t23)), key=lambda z: abs(z - u23))
        f4h = a3p4Hat - (vp + 1) * (rhoBaseHat - A2p * sp ** 3) / (vp ** 2 + vp + 1)
        ew = (a3p * r * (vp ** 3 * u12 ** 3 - a3p ** 3 * u23 ** 3) * (A2p ** 2 * sp ** 2 - vp ** 2)
              - a2p * (vp ** 3 * u13 ** 3 - sp ** 3 * a2p ** 3 * u23 ** 3) * f4h)
        if abs(ew) < mp.mpf("1e-44"): break
        dv = -(mu2p ** 2) * A2p * sp ** 2 / (vp ** 2)
        du12_3 = -3 * u12 ** 5 * (1 - A2p) * (A2p * mu2p * sp - vp * dv)
        du13_3 = -3 * u13 ** 5 * (1 - A3p) * vp * dv
        du23_3 = -3 * u23 ** 5 * (A2p - A3p) * A2p * mu2p * sp
        fac1 = vp ** 3 * u12 ** 3 - a3p ** 3 * u23 ** 3
        dfac1 = 3 * vp ** 2 * dv * u12 ** 3 + vp ** 3 * du12_3 - a3p ** 3 * du23_3
        fac2 = A2p ** 2 * sp ** 2 - vp ** 2; dfac2 = 2 * A2p ** 2 * mu2p * sp - 2 * vp * dv
        dt1 = a3p * (fac1 * fac2 + r * (dfac1 * fac2 + fac1 * dfac2))
        fac3 = vp ** 3 * u13 ** 3 - sp ** 3 * a2p ** 3 * u23 ** 3
        dfac3 = 3 * vp ** 2 * dv * u13 ** 3 + vp ** 3 * du13_3 - (3 * mu2p * sp ** 2 * a2p ** 3 * u23 ** 3 + sp ** 3 * a2p ** 3 * du23_3)
        df4h = 2 * mu2p * A2p * sp ** 2 / vp
        dew = dt1 - a2p * (dfac3 * f4h + fac3 * df4h)
        step = ew / dew
        ms = max(mp.mpf("0.05"), mp.mpf("0.15") * abs(r))
        if abs(step) > ms: step = step * ms / abs(step)
        r -= step
    return r, vp, u12, u13, u23

def polish_chartB(b, z, vp, u12h, u13, u23h):
    A2p, A3p, a2p, a3p, mu3p, t1_2 = b["A2p"], b["A3p"], b["a2p"], b["a3p"], b["mu3p"], b["tau1_2"]
    for _ in range(40):
        rho = -(A2p * z ** 3 + mu3p * A3p)
        vp = min((mp.cbrt(rho) * (W1 ** m) for m in range(3)), key=lambda w: abs(w - vp))
        t12 = (1 - A2p) * (A2p * z ** 2 - t1_2 * vp ** 2)
        t13 = -(1 - A3p) * (A3p - vp ** 2)
        t23 = -(A2p - A3p) * (t1_2 * A3p - A2p * z ** 2)
        u12h = min((1 / mp.sqrt(t12), -1 / mp.sqrt(t12)), key=lambda w: abs(w - u12h))
        u13 = min((1 / mp.sqrt(t13), -1 / mp.sqrt(t13)), key=lambda w: abs(w - u13))
        u23h = min((1 / mp.sqrt(t23), -1 / mp.sqrt(t23)), key=lambda w: abs(w - u23h))
        ew = (a3p * z * (vp ** 3 * u12h ** 3 - a3p ** 3 * u23h ** 3) * (A2p ** 2 * z ** 2 - t1_2 * vp ** 2)
              - a2p * (vp ** 3 * u13 ** 3 - z ** 3 * a2p ** 3 * u23h ** 3) * (a3p ** 4 - vp ** 2))
        if abs(ew) < mp.mpf("1e-44"): break
        dv = -A2p * z ** 2 / (vp ** 2)
        du12_3 = -3 * u12h ** 5 * (1 - A2p) * (A2p * z - t1_2 * vp * dv)
        du13_3 = -3 * u13 ** 5 * (1 - A3p) * vp * dv
        du23_3 = -3 * u23h ** 5 * (A2p - A3p) * A2p * z
        fac1 = vp ** 3 * u12h ** 3 - a3p ** 3 * u23h ** 3
        dfac1 = 3 * vp ** 2 * dv * u12h ** 3 + vp ** 3 * du12_3 - a3p ** 3 * du23_3
        fac2 = A2p ** 2 * z ** 2 - t1_2 * vp ** 2; dfac2 = 2 * A2p ** 2 * z - 2 * t1_2 * vp * dv
        dt1 = a3p * (fac1 * fac2 + z * (dfac1 * fac2 + fac1 * dfac2))
        fac3 = vp ** 3 * u13 ** 3 - z ** 3 * a2p ** 3 * u23h ** 3
        dfac3 = 3 * vp ** 2 * dv * u13 ** 3 + vp ** 3 * du13_3 - (3 * z ** 2 * a2p ** 3 * u23h ** 3 + z ** 3 * a2p ** 3 * du23_3)
        fac4 = a3p ** 4 - vp ** 2; dfac4 = -2 * vp * dv
        dew = dt1 - a2p * (dfac3 * fac4 + fac3 * dfac4)
        step = ew / dew
        ms = max(mp.mpf("0.02"), mp.mpf("0.15") * abs(z))
        if abs(step) > ms: step = step * ms / abs(step)
        z -= step
    return z, vp, u12h, u13, u23h

def disc_min_abs(Dc, c, r):
    sep = distInf(cen(c), (0, 0, 0, 0))
    sub = cbRad(P, Dc, c) + r
    return sep - sub if sep > sub else 0

def certify(x0, tau1_0, dx, dtau1, split):
    """the certificate of the box with centre (x0, tau1_0) and half widths dx, dtau1; split: a pair with a large disc is written as two single solutions. Gives (certificate, "PASS") or (None, where it failed)"""
    Kd = KD; sy = 0
    while sy < 12 and (dtau1 >> sy) + 1 > dx: sy += 1
    res = build_base_sn1(x0, tau1_0, dx, dtau1, sy)
    if res is None: return None, "base"
    Dc, bc, bm, b0 = res
    bmD = drop_base_sn1(Kd, Dc, bm)
    if not cb_nz(tk_toCB(P, Dc, tk_sub(tk_sq(Kd, Dc, bmD["A2p"]), tk_sq(Kd, Dc, bmD["mu2p"])))):
        return None, "okTop"
    if not cb_nz(tk_toCB(P, Dc, bmD["botHat"])):
        return None, "okBot"

    x0_r = mp.mpf(x0[0] - x0[1]) / ONE; tau1_r = mp.mpf(tau1_0[0] - tau1_0[1]) / ONE
    dx_r = mp.mpf(dx) / ONE; dY_r = mp.mpf(Dc[1]) / ONE
    tau1_lo_zero = (tau1_0[0] <= dtau1)
    grid = roots.Grid(float(x0_r), float(tau1_r), float(dx_r), float(dY_r), sy)
    if not grid.ok: return None, "the solutions could not be followed"
    if grid.touching: return None, grid.touching
    def fs_get(label, polish, **kw):
        tk, st = grid.get(label); return tk, polish(b0, *[mp.mpc(z.real, z.imag) for z in st], **kw)
    simples0, pairs0, cl4s0, smalls0, chartBs0 = start_solutions(x0_r)
    omgT, omg2T = tk_omg(), tk_omg2()
    one = tk_cst(P, False, 1)

    def check_other_v_A(spD, vD, u23D, sp_n, vp_n):
        out = {}
        for m_idx, (omT, omC) in ((1, (omgT, W1)), (2, (omg2T, W1 ** 2))):
            vm = tk_mul(P, Kd, Dc, omT, vD); vm_n = omC * vp_n
            t12m = eval_t12(Kd, Dc, bmD, spD, vm); t13m = eval_t13(Kd, Dc, bmD, vm)
            c12m = make_rsqrt_cand(Kd, t12m, 1 / mp.sqrt((1 - b0["A2p"]) * (b0["A2p"] * sp_n ** 2 - vm_n ** 2)))
            c13m = make_rsqrt_cand(Kd, t13m, 1 / mp.sqrt(-(1 - b0["A3p"]) * (b0["A3p"] - vm_n ** 2)))
            u12m = cert_rsqrt(Kd, Dc, t12m, c12m); u13m = cert_rsqrt(Kd, Dc, t13m, c13m)
            if u12m is None or u13m is None: return None
            chkm = lambda a12, a13: cb_nz(tk_toCB(P, Dc, eval_ew(Kd, Dc, bmD, spD, vm, a12, a13, u23D))) or kill_branch_sn1(Kd, Dc, bmD, spD, vm, a12, a13, u23D)
            if not (chkm(u12m, u13m) and chkm(u12m, tk_neg(u13m)) and chkm(tk_neg(u12m), u13m) and chkm(tk_neg(u12m), tk_neg(u13m))):
                return None
            out[f"u12_m{m_idx}"] = c12m; out[f"u13_m{m_idx}"] = c13m
        return out

    def certify_one_simple(spC, st0, tag, sgn12=1, sgn13=1):
        sp_c, vp_c, u12_c, u13_c, u23_c = st0
        u12_c = sgn12 * u12_c; u13_c = sgn13 * u13_c
        vCand = make_cbrt_cand(K, eval_rho(K, Dc, bm, spC), vp_c)
        vC = cert_cbrt(K, Dc, eval_rho(K, Dc, bm, spC), vCand)
        if vC is None: return None, f"{tag}_vC"
        u12Cand = make_rsqrt_cand(K, eval_t12(K, Dc, bm, spC, vC), u12_c)
        u13Cand = make_rsqrt_cand(K, eval_t13(K, Dc, bm, vC), u13_c)
        u23Cand = make_rsqrt_cand(K, eval_t23(K, Dc, bm, spC), u23_c)
        u12C = cert_rsqrt(K, Dc, eval_t12(K, Dc, bm, spC, vC), u12Cand)
        u13C = cert_rsqrt(K, Dc, eval_t13(K, Dc, bm, vC), u13Cand)
        u23C = cert_rsqrt(K, Dc, eval_t23(K, Dc, bm, spC), u23Cand)
        if None in (u12C, u13C, u23C): return None, f"{tag}_uC"
        invVCand = make_inv_cand(Kd, Dc, drop_order(Kd, Dc, vC))
        invVc = cert_inv(Kd, Dc, drop_order(Kd, Dc, vC), invVCand)
        if invVc is None: return None, f"{tag}_iV"
        dEwc = eval_ew_deriv(Kd, Dc, bmD, drop_order(Kd, Dc, spC), drop_order(Kd, Dc, vC), invVc,
                             drop_order(Kd, Dc, u12C), drop_order(Kd, Dc, u13C), drop_order(Kd, Dc, u23C))
        aInv = make_inv_cand(K, Dc, dEwc)
        ewC = eval_ew(K, Dc, bm, spC, vC, u12C, u13C, u23C)
        aEw = cb_up(tk_toCB(P, Dc, tk_mul(P, K, Dc, aInv, ewC)))
        rad = max(int(aEw * 1.35) + 64, 1 << (P - 28))
        kraw_ok = False
        for _attempt in range(4):
            spBox = (spC[0], [], rad)
            vB = cert_cbrt(K, Dc, eval_rho(K, Dc, bm, spBox), vCand)
            if vB is None: return None, f"{tag}_vB"
            u12B = cert_rsqrt(K, Dc, eval_t12(K, Dc, bm, spBox, vB), u12Cand)
            u13B = cert_rsqrt(K, Dc, eval_t13(K, Dc, bm, vB), u13Cand)
            u23B = cert_rsqrt(K, Dc, eval_t23(K, Dc, bm, spBox), u23Cand)
            if None in (u12B, u13B, u23B): return None, f"{tag}_uB"
            spD = drop_order(Kd, Dc, spBox); vD = drop_order(Kd, Dc, vB)
            u12D = drop_order(Kd, Dc, u12B); u13D = drop_order(Kd, Dc, u13B); u23D = drop_order(Kd, Dc, u23B)
            invVD = cert_inv(Kd, Dc, vD, invVCand)
            if invVD is None: return None, f"{tag}_iVD"
            dEw = eval_ew_deriv(Kd, Dc, bmD, spD, vD, invVD, u12D, u13D, u23D)
            kLip = cb_up(tk_toCB(P, Dc, tk_sub(one, tk_mul(P, Kd, Dc, drop_order(Kd, Dc, aInv), dEw))))
            if kLip < ONE and aEw + ((kLip * rad) >> P) + 1 <= rad:
                kraw_ok = True
                break
            if _attempt < 3 and kLip < int(0.92 * ONE):
                rad = int(aEw / (1.0 - kLip / ONE) * 1.15) + 64
            else:
                break
        if not (kraw_ok and cb_nz(tk_toCB(P, Dc, spD)) and cb_nz(tk_toCB(P, Dc, vD))):
            return None, f"{tag}_kraw({kLip/ONE:.3f})"
        chk0 = lambda a12, a13: cb_nz(tk_toCB(P, Dc, eval_ew(Kd, Dc, bmD, spD, vD, a12, a13, u23D))) or kill_branch_sn1(Kd, Dc, bmD, spD, vD, a12, a13, u23D)
        if not (kill_branch_sn1(Kd, Dc, bmD, spD, vD, u12D, u13D, u23D) and
                chk0(u12D, tk_neg(u13D)) and chk0(tk_neg(u12D), u13D) and chk0(tk_neg(u12D), tk_neg(u13D))):
            return None, f"{tag}_killM0"
        om = check_other_v_A(spD, vD, u23D, sp_c, vp_c)
        if om is None: return None, f"{tag}_m12"
        return dict(spC=spC, rad=rad, aInv=aInv, vCand=vCand, invVCand=invVCand,
                    u12Cand=u12Cand, u13Cand=u13Cand, u23Cand=u23Cand, **om), "OK"

    def build_kill_sub(outerC, outerRad, vOut, u12Out, u13Out, u23Out, spSub, stSub, s12, s13):
        _, v_s, u12_s, u13_s, u23_s = stSub
        vCs = make_cbrt_cand(K, eval_rho(K, Dc, bm, spSub), v_s)
        vS = cert_cbrt(K, Dc, eval_rho(K, Dc, bm, spSub), vCs)
        if vS is None: return None
        u12Cs = make_rsqrt_cand(K, eval_t12(K, Dc, bm, spSub, vS), u12_s)
        u13Cs = make_rsqrt_cand(K, eval_t13(K, Dc, bm, vS), u13_s)
        u23Cs = make_rsqrt_cand(K, eval_t23(K, Dc, bm, spSub), u23_s)
        u12S = cert_rsqrt(K, Dc, eval_t12(K, Dc, bm, spSub, vS), u12Cs)
        u13S = cert_rsqrt(K, Dc, eval_t13(K, Dc, bm, vS), u13Cs)
        u23S = cert_rsqrt(K, Dc, eval_t23(K, Dc, bm, spSub), u23Cs)
        if None in (u12S, u13S, u23S): return None
        invVCs = make_inv_cand(Kd, Dc, drop_order(Kd, Dc, vS))
        invVS = cert_inv(Kd, Dc, drop_order(Kd, Dc, vS), invVCs)
        if invVS is None: return None
        a12S = tk_neg(u12S) if s12 else u12S
        a13S = tk_neg(u13S) if s13 else u13S
        dS = eval_ew_deriv(Kd, Dc, bmD, drop_order(Kd, Dc, spSub), drop_order(Kd, Dc, vS), invVS,
                           drop_order(Kd, Dc, a12S), drop_order(Kd, Dc, a13S), drop_order(Kd, Dc, u23S))
        aInvS = make_inv_cand(K, Dc, dS)
        aEwS = cb_up(tk_toCB(P, Dc, tk_mul(P, K, Dc, aInvS, eval_ew(K, Dc, bm, spSub, vS, a12S, a13S, u23S))))
        radS = max(int(aEwS * 1.35) + 64, 1 << (P - 28))
        if cb_up(tk_toCB(P, Dc, tk_sub(spSub, outerC))) + radS > outerRad:
            return None
        subBox = (spSub[0], [], radS)
        vB = cert_cbrt(K, Dc, eval_rho(K, Dc, bm, subBox), vCs)
        if vB is None: return None
        u12B = cert_rsqrt(K, Dc, eval_t12(K, Dc, bm, subBox, vB), u12Cs)
        u13B = cert_rsqrt(K, Dc, eval_t13(K, Dc, bm, vB), u13Cs)
        u23B = cert_rsqrt(K, Dc, eval_t23(K, Dc, bm, subBox), u23Cs)
        if None in (u12B, u13B, u23B): return None
        spD_ = drop_order(Kd, Dc, subBox); vD_ = drop_order(Kd, Dc, vB)
        u12D_ = drop_order(Kd, Dc, u12B); u13D_ = drop_order(Kd, Dc, u13B); u23D_ = drop_order(Kd, Dc, u23B)
        invVD_ = cert_inv(Kd, Dc, vD_, invVCs)
        if invVD_ is None: return None
        a12D_ = tk_neg(u12D_) if s12 else u12D_
        a13D_ = tk_neg(u13D_) if s13 else u13D_
        dEw_ = eval_ew_deriv(Kd, Dc, bmD, spD_, vD_, invVD_, a12D_, a13D_, u23D_)
        kL_ = cb_up(tk_toCB(P, Dc, tk_sub(one, tk_mul(P, Kd, Dc, drop_order(Kd, Dc, aInvS), dEw_))))
        if not (kL_ < ONE and aEwS + ((kL_ * radS) >> P) + 1 <= radS):
            return None
        if not (cb_nz(tk_toCB(P, Dc, tk_sub(vD_, tk_mul(P, Kd, Dc, omgT, vOut)))) and
                cb_nz(tk_toCB(P, Dc, tk_sub(vD_, tk_mul(P, Kd, Dc, omg2T, vOut)))) and
                cb_nz(tk_toCB(P, Dc, tk_add(u12D_, u12Out))) and
                cb_nz(tk_toCB(P, Dc, tk_add(u13D_, u13Out))) and
                cb_nz(tk_toCB(P, Dc, tk_add(u23D_, u23Out)))):
            return None
        if not kill_branch_sn1(Kd, Dc, bmD, spD_, vD_, a12D_, a13D_, u23D_):
            return None
        return dict(spC=spSub, rad=radS, aInv=aInvS, vCand=vCs, invVCand=invVCs,
                    u12Cand=u12Cs, u13Cand=u13Cs, u23Cand=u23Cs)

    # 48 solutions with v near a primitive cube root of 1
    simple_certs = []
    for idx, sr in enumerate(simples0):
        spC, st0 = fs_get("s%d" % idx, polish_chartA)
        sc, msg = certify_one_simple(spC, st0, f"s{idx}")
        if sc is None: return None, msg
        simple_certs.append(sc)

    # 6 pairs with v near 1: one disc over both, or two single solutions
    pair_certs = []
    for idx, pr in enumerate(pairs0):
        spCP, stP0 = fs_get("p%dP" % idx, polish_chartA, sgn12=1, sgn13=1); spCM, stM0 = fs_get("p%dM" % idx, polish_chartA, sgn12=1, sgn13=-1)
        def try_pair():
            spC = ([[pt_from_mpf(((mp.mpc(p1[0]-p1[1], p1[2]-p1[3]) + mp.mpc(p2[0]-p2[1], p2[2]-p2[3])) / 2) / ONE)
                     for p1, p2 in zip(r1, r2)] for r1, r2 in zip(spCP[0], spCM[0])], [], 0)
            sp_c, vp_c, u12_c, u13_c, u23_c = stP0
            vCand = make_cbrt_cand(K, eval_rho(K, Dc, bm, spC), vp_c)
            vC = cert_cbrt(K, Dc, eval_rho(K, Dc, bm, spC), vCand)
            if vC is None: return None, f"p{idx}_vC"
            u12Cand = make_rsqrt_cand(K, eval_t12(K, Dc, bm, spC, vC), u12_c)
            u13Cand = make_rsqrt_cand(K, eval_t13(K, Dc, bm, vC), u13_c)
            u23Cand = make_rsqrt_cand(K, eval_t23(K, Dc, bm, spC), u23_c)
            u12C = cert_rsqrt(K, Dc, eval_t12(K, Dc, bm, spC, vC), u12Cand)
            u13C = cert_rsqrt(K, Dc, eval_t13(K, Dc, bm, vC), u13Cand)
            u23C = cert_rsqrt(K, Dc, eval_t23(K, Dc, bm, spC), u23Cand)
            if None in (u12C, u13C, u23C): return None, f"p{idx}_uC"
            invVCand = make_inv_cand(Kd, Dc, drop_order(Kd, Dc, vC))
            invVc = cert_inv(Kd, Dc, drop_order(Kd, Dc, vC), invVCand)
            if invVc is None: return None, f"p{idx}_iV"
            dPc = eval_ew_deriv(Kd, Dc, bmD, drop_order(Kd, Dc, spC), drop_order(Kd, Dc, vC), invVc,
                                drop_order(Kd, Dc, u12C), drop_order(Kd, Dc, u13C), drop_order(Kd, Dc, u23C))
            dMc = eval_ew_deriv(Kd, Dc, bmD, drop_order(Kd, Dc, spC), drop_order(Kd, Dc, vC), invVc,
                                drop_order(Kd, Dc, u12C), tk_neg(drop_order(Kd, Dc, u13C)), drop_order(Kd, Dc, u23C))
            aInvP = make_inv_cand(K, Dc, dPc); aInvM = make_inv_cand(K, Dc, dMc)
            ewP = eval_ew(K, Dc, bm, spC, vC, u12C, u13C, u23C)
            ewM = eval_ew(K, Dc, bm, spC, vC, u12C, tk_neg(u13C), u23C)
            aEwP = cb_up(tk_toCB(P, Dc, tk_mul(P, K, Dc, aInvP, ewP)))
            aEwM = cb_up(tk_toCB(P, Dc, tk_mul(P, K, Dc, aInvM, ewM)))
            rad = max(int(max(aEwP, aEwM) * 1.25) + 64, 1 << (P - 28))
            kraw_ok = False
            for _attempt in range(4):
                spBox = (spC[0], [], rad)
                vB = cert_cbrt(K, Dc, eval_rho(K, Dc, bm, spBox), vCand)
                if vB is None: return None, f"p{idx}_vB"
                u12B = cert_rsqrt(K, Dc, eval_t12(K, Dc, bm, spBox, vB), u12Cand)
                u13B = cert_rsqrt(K, Dc, eval_t13(K, Dc, bm, vB), u13Cand)
                u23B = cert_rsqrt(K, Dc, eval_t23(K, Dc, bm, spBox), u23Cand)
                if None in (u12B, u13B, u23B): return None, f"p{idx}_uB"
                spD = drop_order(Kd, Dc, spBox); vD = drop_order(Kd, Dc, vB)
                u12D = drop_order(Kd, Dc, u12B); u13D = drop_order(Kd, Dc, u13B); u23D = drop_order(Kd, Dc, u23B)
                v2v1 = tk_add(tk_add(tk_sq(Kd, Dc, vD), vD), one)
                invV2V1Cand = make_inv_cand(Kd, Dc, v2v1)
                invVD = cert_inv(Kd, Dc, vD, invVCand); invV2V1 = cert_inv(Kd, Dc, v2v1, invV2V1Cand)
                if None in (invVD, invV2V1): return None, f"p{idx}_iVD"
                dP = eval_ew_deriv(Kd, Dc, bmD, spD, vD, invVD, u12D, u13D, u23D)
                dM = eval_ew_deriv(Kd, Dc, bmD, spD, vD, invVD, u12D, tk_neg(u13D), u23D)
                kLipP = cb_up(tk_toCB(P, Dc, tk_sub(one, tk_mul(P, Kd, Dc, drop_order(Kd, Dc, aInvP), dP))))
                kLipM = cb_up(tk_toCB(P, Dc, tk_sub(one, tk_mul(P, Kd, Dc, drop_order(Kd, Dc, aInvM), dM))))
                if (kLipP < ONE and aEwP + ((kLipP * rad) >> P) + 1 <= rad and
                    kLipM < ONE and aEwM + ((kLipM * rad) >> P) + 1 <= rad):
                    kraw_ok = True
                    break
                km = max(kLipP, kLipM)
                if _attempt < 3 and km < int(0.92 * ONE):
                    rad = int(max(aEwP, aEwM) / (1.0 - km / ONE) * 1.15) + 64
                else:
                    break
            if not kraw_ok:
                return None, f"p{idx}_kraw({kLipP/ONE:.3f},{kLipM/ONE:.3f})"
            f4h = eval_fac4hat(Kd, Dc, bmD, spD, vD, invV2V1)
            if not (cb_nz(tk_toCB(P, Dc, spD)) and cb_nz(tk_toCB(P, Dc, vD)) and
                    cb_nz(tk_toCB(P, Dc, u13D)) and cb_nz(tk_toCB(P, Dc, f4h))):
                return None, f"p{idx}_dist"
            chk0 = lambda a12, a13: cb_nz(tk_toCB(P, Dc, eval_ew(Kd, Dc, bmD, spD, vD, a12, a13, u23D))) or kill_branch_sn1(Kd, Dc, bmD, spD, vD, a12, a13, u23D)
            killP_sub = None; killM_sub = None
            if not kill_branch_sn1(Kd, Dc, bmD, spD, vD, u12D, u13D, u23D):
                killP_sub = build_kill_sub(spC, rad, vD, u12D, u13D, u23D, spCP, stP0, False, False)
                if killP_sub is None: return None, f"p{idx}_killP"
            if not kill_branch_sn1(Kd, Dc, bmD, spD, vD, u12D, tk_neg(u13D), u23D):
                killM_sub = build_kill_sub(spC, rad, vD, u12D, u13D, u23D, spCM, stM0, False, True)
                if killM_sub is None: return None, f"p{idx}_killM"
            if not (chk0(tk_neg(u12D), u13D) and chk0(tk_neg(u12D), tk_neg(u13D))):
                return None, f"p{idx}_killM0"
            om = check_other_v_A(spD, vD, u23D, sp_c, vp_c)
            if om is None: return None, f"p{idx}_m12"
            return dict(spC=spC, rad=rad, aInvP=aInvP, aInvM=aInvM, vCand=vCand, invVCand=invVCand,
                        invV2V1Cand=invV2V1Cand, u12Cand=u12Cand, u13Cand=u13Cand, u23Cand=u23Cand,
                        killP=killP_sub, killM=killM_sub, **om), "OK"
        pc, pmsg = try_pair()
        if split and pc is not None and not tau1_lo_zero and pc["rad"] > (ONE >> 11):      # a large disc over a pair whose two solutions stand apart: two single ones
            scP, mP = certify_one_simple(spCP, stP0, f"p{idx}P", sgn12=1, sgn13=1)
            scM, mM = certify_one_simple(spCM, stM0, f"p{idx}M", sgn12=1, sgn13=-1) if scP is not None else (None, "")
            if scP is not None and scM is not None and scP["rad"] + scM["rad"] < distInf(cen(scP["spC"]), cen(scM["spC"])) - cbRad(P, Dc, tk_sub(scP["spC"], scM["spC"])):
                simple_certs.append(scP); simple_certs.append(scM); continue
        if pc is not None:
            pair_certs.append(pc)
        elif not tau1_lo_zero:
            scP, mP = certify_one_simple(spCP, stP0, f"p{idx}P", sgn12=1, sgn13=1)
            scM, mM = certify_one_simple(spCM, stM0, f"p{idx}M", sgn12=1, sgn13=-1)
            if scP is not None and scM is not None:
                simple_certs.append(scP); simple_certs.append(scM)
            else:
                return None, f"{pmsg}|prom({mP},{mM})"
        else:
            return None, pmsg

    # 2 groups of four with v near 1
    cl4_certs = []
    for idx, cl in enumerate(cl4s0):
        sgn_l = [(1, 1), (1, -1), (-1, 1), (-1, -1)]
        sp_m = []; st_m = []
        for s12, s13 in sgn_l:
            spH, st0 = fs_get("c%d_%d" % (idx, len(sp_m)), polish_chartA, sgn12=s12, sgn13=s13)
            sp_m.append(spH); st_m.append(st0)
        def try_cl4():
            spC = ([[pt_from_mpf(sum(mp.mpc(sp_m[q][0][d][j][0]-sp_m[q][0][d][j][1], sp_m[q][0][d][j][2]-sp_m[q][0][d][j][3]) for q in range(4)) / (4 * ONE))
                     for j in range(d + 1)] for d in range(K + 1)], [], 0)
            sp_c, vp_c, u12_c, u13_c, u23_c = st_m[0]
            vCand = make_cbrt_cand(K, eval_rho(K, Dc, bm, spC), vp_c)
            vC = cert_cbrt(K, Dc, eval_rho(K, Dc, bm, spC), vCand)
            if vC is None: return None, f"c{idx}_vC"
            u12Cand = make_rsqrt_cand(K, eval_t12(K, Dc, bm, spC, vC), u12_c)
            u13Cand = make_rsqrt_cand(K, eval_t13(K, Dc, bm, vC), u13_c)
            u23Cand = make_rsqrt_cand(K, eval_t23(K, Dc, bm, spC), u23_c)
            u12C = cert_rsqrt(K, Dc, eval_t12(K, Dc, bm, spC, vC), u12Cand)
            u13C = cert_rsqrt(K, Dc, eval_t13(K, Dc, bm, vC), u13Cand)
            u23C = cert_rsqrt(K, Dc, eval_t23(K, Dc, bm, spC), u23Cand)
            if None in (u12C, u13C, u23C): return None, f"c{idx}_uC"
            invVCand = make_inv_cand(Kd, Dc, drop_order(Kd, Dc, vC))
            invVc = cert_inv(Kd, Dc, drop_order(Kd, Dc, vC), invVCand)
            if invVc is None: return None, f"c{idx}_iV"
            aInvs = {}; aEws = {}
            for nm, s12, s13 in [("PP", 1, 1), ("PM", 1, -1), ("MP", -1, 1), ("MM", -1, -1)]:
                a12C = u12C if s12 == 1 else tk_neg(u12C)
                a13C = u13C if s13 == 1 else tk_neg(u13C)
                dC = eval_ew_deriv(Kd, Dc, bmD, drop_order(Kd, Dc, spC), drop_order(Kd, Dc, vC), invVc,
                                   drop_order(Kd, Dc, a12C), drop_order(Kd, Dc, a13C), drop_order(Kd, Dc, u23C))
                ai = make_inv_cand(K, Dc, dC); aInvs[nm] = ai
                ew = eval_ew(K, Dc, bm, spC, vC, a12C, a13C, u23C)
                aEws[nm] = cb_up(tk_toCB(P, Dc, tk_mul(P, K, Dc, ai, ew)))
            rad = max(int(max(aEws.values()) * 1.25) + 64, 1 << (P - 28))
            kraw_ok = False
            for _attempt in range(4):
                spBox = (spC[0], [], rad)
                vB = cert_cbrt(K, Dc, eval_rho(K, Dc, bm, spBox), vCand)
                if vB is None: return None, f"c{idx}_vB"
                u12B = cert_rsqrt(K, Dc, eval_t12(K, Dc, bm, spBox, vB), u12Cand)
                u13B = cert_rsqrt(K, Dc, eval_t13(K, Dc, bm, vB), u13Cand)
                u23B = cert_rsqrt(K, Dc, eval_t23(K, Dc, bm, spBox), u23Cand)
                if None in (u12B, u13B, u23B): return None, f"c{idx}_uB"
                spD = drop_order(Kd, Dc, spBox); vD = drop_order(Kd, Dc, vB)
                u12D = drop_order(Kd, Dc, u12B); u13D = drop_order(Kd, Dc, u13B); u23D = drop_order(Kd, Dc, u23B)
                v2v1 = tk_add(tk_add(tk_sq(Kd, Dc, vD), vD), one)
                invV2V1Cand = make_inv_cand(Kd, Dc, v2v1)
                invVD = cert_inv(Kd, Dc, vD, invVCand); invV2V1 = cert_inv(Kd, Dc, v2v1, invV2V1Cand)
                if None in (invVD, invV2V1): return None, f"c{idx}_iVD"
                kmax = 0; ok_all = True; bad_nm = None
                for nm, s12, s13 in [("PP", 1, 1), ("PM", 1, -1), ("MP", -1, 1), ("MM", -1, -1)]:
                    a12D = u12D if s12 == 1 else tk_neg(u12D); a13D = u13D if s13 == 1 else tk_neg(u13D)
                    dS = eval_ew_deriv(Kd, Dc, bmD, spD, vD, invVD, a12D, a13D, u23D)
                    kL = cb_up(tk_toCB(P, Dc, tk_sub(one, tk_mul(P, Kd, Dc, drop_order(Kd, Dc, aInvs[nm]), dS))))
                    if kL > kmax: kmax = kL
                    if not (kL < ONE and aEws[nm] + ((kL * rad) >> P) + 1 <= rad):
                        ok_all = False; bad_nm = (nm, kL)
                if ok_all:
                    kraw_ok = True
                    break
                if _attempt < 3 and kmax < int(0.92 * ONE):
                    rad = int(max(aEws.values()) / (1.0 - kmax / ONE) * 1.15) + 64
                else:
                    break
            if not kraw_ok:
                return None, f"c{idx}_kraw_{bad_nm[0]}({bad_nm[1]/ONE:.3f})"
            kill_subs = {}
            for q, (nm, s12, s13) in enumerate([("PP", 1, 1), ("PM", 1, -1), ("MP", -1, 1), ("MM", -1, -1)]):
                a12D = u12D if s12 == 1 else tk_neg(u12D); a13D = u13D if s13 == 1 else tk_neg(u13D)
                if kill_branch_sn1(Kd, Dc, bmD, spD, vD, a12D, a13D, u23D):
                    kill_subs[f"kill{nm}"] = None
                else:
                    ks = build_kill_sub(spC, rad, vD, u12D, u13D, u23D, sp_m[q], st_m[q], s12 == -1, s13 == -1)
                    if ks is None: return None, f"c{idx}_kill_{nm}"
                    kill_subs[f"kill{nm}"] = ks
            f4h = eval_fac4hat(Kd, Dc, bmD, spD, vD, invV2V1)
            vp3 = tk_cube(Kd, Dc, vD); sp3 = tk_cube(Kd, Dc, spD)
            a2_3 = tk_cube(Kd, Dc, bmD["a2p"]); a3_3 = tk_cube(Kd, Dc, bmD["a3p"])
            u12_3 = tk_cube(Kd, Dc, u12D); u13_3 = tk_cube(Kd, Dc, u13D); u23_3 = tk_cube(Kd, Dc, u23D)
            fac3P = tk_sub(tk_mul(P, Kd, Dc, vp3, u13_3), tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, sp3, a2_3), u23_3))
            fac3M = tk_add(tk_mul(P, Kd, Dc, vp3, u13_3), tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, sp3, a2_3), u23_3))
            detP = tk_sub(tk_mul(P, Kd, Dc, a3_3, u13_3), tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, sp3, a2_3), u12_3))
            detM = tk_add(tk_mul(P, Kd, Dc, a3_3, u13_3), tk_mul(P, Kd, Dc, tk_mul(P, Kd, Dc, sp3, a2_3), u12_3))
            if not all(cb_nz(tk_toCB(P, Dc, x)) for x in (spD, vD, u12D, u13D, u23D, f4h, fac3P, fac3M, detP, detM)):
                return None, f"c{idx}_dist"
            om = check_other_v_A(spD, vD, u23D, sp_c, vp_c)
            if om is None: return None, f"c{idx}_m12"
            return dict(spC=spC, rad=rad, aInvPP=aInvs["PP"], aInvPM=aInvs["PM"], aInvMP=aInvs["MP"], aInvMM=aInvs["MM"],
                        vCand=vCand, invVCand=invVCand, invV2V1Cand=invV2V1Cand,
                        u12Cand=u12Cand, u13Cand=u13Cand, u23Cand=u23Cand, **kill_subs, **om), "OK"
        cc, cmsg = try_cl4()
        if cc is not None:
            cl4_certs.append(cc)
        elif not tau1_lo_zero:
            prom = []; bad_m = None
            for q, (s12, s13) in enumerate(sgn_l):
                scQ, mQ = certify_one_simple(sp_m[q], st_m[q], f"c{idx}_{q}", sgn12=s12, sgn13=s13)
                if scQ is None: bad_m = mQ; break
                prom.append(scQ)
            if bad_m is None:
                simple_certs.extend(prom)
            else:
                return None, f"{cmsg}|prom({bad_m})"
        else:
            return None, cmsg

    # 4 solutions that go to 0 with tau1^3
    smalls_certs = []
    for idx, sm in enumerate(smalls0):
        rC, st0 = fs_get("r%d" % idx, polish_smalls)
        r_c, vp_c, u12_c, u13_c, u23_c = st0
        spC = tk_mul(P, K, Dc, bm["mu2p"], rC)
        vCand = make_cbrt_cand(K, eval_rho(K, Dc, bm, spC), vp_c)
        vC = cert_cbrt(K, Dc, eval_rho(K, Dc, bm, spC), vCand)
        if vC is None: return None, f"r{idx}_vC"
        u12Cand = make_rsqrt_cand(K, eval_t12(K, Dc, bm, spC, vC), u12_c)
        u13Cand = make_rsqrt_cand(K, eval_t13(K, Dc, bm, vC), u13_c)
        u23Cand = make_rsqrt_cand(K, eval_t23(K, Dc, bm, spC), u23_c)
        u12C = cert_rsqrt(K, Dc, eval_t12(K, Dc, bm, spC, vC), u12Cand)
        u13C = cert_rsqrt(K, Dc, eval_t13(K, Dc, bm, vC), u13Cand)
        u23C = cert_rsqrt(K, Dc, eval_t23(K, Dc, bm, spC), u23Cand)
        if None in (u12C, u13C, u23C): return None, f"r{idx}_uC"
        v2v1C = tk_add(tk_add(tk_sq(K, Dc, vC), vC), one)
        invV2V1Cand = make_inv_cand(K, Dc, v2v1C)
        invV2V1C = cert_inv(K, Dc, v2v1C, invV2V1Cand)
        invVCand = make_inv_cand(Kd, Dc, drop_order(Kd, Dc, vC))
        invVc = cert_inv(Kd, Dc, drop_order(Kd, Dc, vC), invVCand)
        if None in (invV2V1C, invVc): return None, f"r{idx}_iV"
        dEwc = eval_ew_smalls_deriv(Kd, Dc, bmD, drop_order(Kd, Dc, rC), drop_order(Kd, Dc, vC), invVc,
                                    drop_order(Kd, Dc, invV2V1C), drop_order(Kd, Dc, u12C), drop_order(Kd, Dc, u13C), drop_order(Kd, Dc, u23C))
        aInv = make_inv_cand(K, Dc, dEwc)
        ewC = eval_ew_smalls(K, Dc, bm, rC, vC, invV2V1C, u12C, u13C, u23C)
        aEw = cb_up(tk_toCB(P, Dc, tk_mul(P, K, Dc, aInv, ewC)))
        rad = max(int(aEw * 1.35) + 64, 1 << (P - 28))
        kraw_ok = False
        for _attempt in range(4):
            rBox = (rC[0], [], rad); spBox = tk_mul(P, K, Dc, bm["mu2p"], rBox)
            vB = cert_cbrt(K, Dc, eval_rho(K, Dc, bm, spBox), vCand)
            if vB is None: return None, f"r{idx}_vB"
            u12B = cert_rsqrt(K, Dc, eval_t12(K, Dc, bm, spBox, vB), u12Cand)
            u13B = cert_rsqrt(K, Dc, eval_t13(K, Dc, bm, vB), u13Cand)
            u23B = cert_rsqrt(K, Dc, eval_t23(K, Dc, bm, spBox), u23Cand)
            if None in (u12B, u13B, u23B): return None, f"r{idx}_uB"
            rD = drop_order(Kd, Dc, rBox); spD = tk_mul(P, Kd, Dc, bmD["mu2p"], rD); vD = drop_order(Kd, Dc, vB)
            u12D = drop_order(Kd, Dc, u12B); u13D = drop_order(Kd, Dc, u13B); u23D = drop_order(Kd, Dc, u23B)
            invVD = cert_inv(Kd, Dc, vD, invVCand)
            invV2V1D = cert_inv(Kd, Dc, tk_add(tk_add(tk_sq(Kd, Dc, vD), vD), one), drop_order(Kd, Dc, invV2V1Cand))
            if None in (invVD, invV2V1D): return None, f"r{idx}_iVD"
            dEw = eval_ew_smalls_deriv(Kd, Dc, bmD, rD, vD, invVD, invV2V1D, u12D, u13D, u23D)
            kLip = cb_up(tk_toCB(P, Dc, tk_sub(one, tk_mul(P, Kd, Dc, drop_order(Kd, Dc, aInv), dEw))))
            if kLip < ONE and aEw + ((kLip * rad) >> P) + 1 <= rad:
                kraw_ok = True
                break
            if _attempt < 3 and kLip < int(0.92 * ONE):
                rad = int(aEw / (1.0 - kLip / ONE) * 1.15) + 64
            else:
                break
        if not (kraw_ok and cb_nz(tk_toCB(P, Dc, rD)) and cb_nz(tk_toCB(P, Dc, vD))):
            return None, f"r{idx}_kraw({kLip/ONE:.3f})"
        chk0 = lambda a12, a13: cb_nz(tk_toCB(P, Dc, eval_ew_smalls(Kd, Dc, bmD, rD, vD, invV2V1D, a12, a13, u23D))) or kill_branch_smalls(Kd, Dc, bmD, rD, vD, a12, a13, u23D)
        if not (kill_old_sn1(Kd, Dc, bmD, spD, vD, invVD, u12D, u23D) or (kill_branch_smalls(Kd, Dc, bmD, rD, vD, u12D, u13D, u23D) and
                chk0(u12D, tk_neg(u13D)) and chk0(tk_neg(u12D), u13D) and chk0(tk_neg(u12D), tk_neg(u13D)))):
            return None, f"r{idx}_killM0"
        om = check_other_v_A(spD, vD, u23D, b0["mu2p"] * r_c, vp_c)
        if om is None: return None, f"r{idx}_m12"
        smalls_certs.append(dict(rC=rC, rad=rad, aInv=aInv, vCand=vCand, invVCand=invVCand, invV2V1Cand=invV2V1Cand,
                                 u12Cand=u12Cand, u13Cand=u13Cand, u23Cand=u23Cand, **om))

    # 48 solutions that go to infinity: z = tau1 s
    chartB_certs = []
    for idx, br in enumerate(chartBs0):
        zC, st0 = fs_get("b%d" % idx, polish_chartB)
        z_c, vp_c, u12_c, u13_c, u23_c = st0
        vCand = make_cbrt_cand(K, eval_rho_B(K, Dc, bm, zC), vp_c)
        vC = cert_cbrt(K, Dc, eval_rho_B(K, Dc, bm, zC), vCand)
        if vC is None: return None, f"b{idx}_vC"
        u12Cand = make_rsqrt_cand(K, eval_t12_B(K, Dc, bm, zC, vC), u12_c)
        u13Cand = make_rsqrt_cand(K, eval_t13(K, Dc, bm, vC), u13_c)
        u23Cand = make_rsqrt_cand(K, eval_t23_B(K, Dc, bm, zC), u23_c)
        u12C = cert_rsqrt(K, Dc, eval_t12_B(K, Dc, bm, zC, vC), u12Cand)
        u13C = cert_rsqrt(K, Dc, eval_t13(K, Dc, bm, vC), u13Cand)
        u23C = cert_rsqrt(K, Dc, eval_t23_B(K, Dc, bm, zC), u23Cand)
        if None in (u12C, u13C, u23C): return None, f"b{idx}_uC"
        invVCand = make_inv_cand(Kd, Dc, drop_order(Kd, Dc, vC))
        invVc = cert_inv(Kd, Dc, drop_order(Kd, Dc, vC), invVCand)
        if invVc is None: return None, f"b{idx}_iV"
        dEwc = eval_ew_B_deriv(Kd, Dc, bmD, drop_order(Kd, Dc, zC), drop_order(Kd, Dc, vC), invVc,
                               drop_order(Kd, Dc, u12C), drop_order(Kd, Dc, u13C), drop_order(Kd, Dc, u23C))
        aInv = make_inv_cand(K, Dc, dEwc)
        ewC = eval_ew_B(K, Dc, bm, zC, vC, u12C, u13C, u23C)
        aEw = cb_up(tk_toCB(P, Dc, tk_mul(P, K, Dc, aInv, ewC)))
        rad = max(int(aEw * 1.35) + 64, 1 << (P - 28))
        kraw_ok = False
        for _attempt in range(4):
            zBox = (zC[0], [], rad)
            vB = cert_cbrt(K, Dc, eval_rho_B(K, Dc, bm, zBox), vCand)
            if vB is None: return None, f"b{idx}_vB"
            u12B = cert_rsqrt(K, Dc, eval_t12_B(K, Dc, bm, zBox, vB), u12Cand)
            u13B = cert_rsqrt(K, Dc, eval_t13(K, Dc, bm, vB), u13Cand)
            u23B = cert_rsqrt(K, Dc, eval_t23_B(K, Dc, bm, zBox), u23Cand)
            if None in (u12B, u13B, u23B): return None, f"b{idx}_uB"
            zD = drop_order(Kd, Dc, zBox); vD = drop_order(Kd, Dc, vB)
            u12D = drop_order(Kd, Dc, u12B); u13D = drop_order(Kd, Dc, u13B); u23D = drop_order(Kd, Dc, u23B)
            invVD = cert_inv(Kd, Dc, vD, invVCand)
            if invVD is None: return None, f"b{idx}_iVD"
            dEw = eval_ew_B_deriv(Kd, Dc, bmD, zD, vD, invVD, u12D, u13D, u23D)
            kLip = cb_up(tk_toCB(P, Dc, tk_sub(one, tk_mul(P, Kd, Dc, drop_order(Kd, Dc, aInv), dEw))))
            if kLip < ONE and aEw + ((kLip * rad) >> P) + 1 <= rad:
                kraw_ok = True
                break
            if _attempt < 3 and kLip < int(0.92 * ONE):
                rad = int(aEw / (1.0 - kLip / ONE) * 1.15) + 64
            else:
                break
        if not (kraw_ok and cb_nz(tk_toCB(P, Dc, zD)) and cb_nz(tk_toCB(P, Dc, vD))):
            return None, f"b{idx}_kraw({kLip/ONE:.3f})"
        chk0 = lambda a12, a13: cb_nz(tk_toCB(P, Dc, eval_ew_B(Kd, Dc, bmD, zD, vD, a12, a13, u23D))) or kill_branch_B(Kd, Dc, bmD, zD, vD, a12, a13, u23D)
        if not (kill_branch_B(Kd, Dc, bmD, zD, vD, u12D, u13D, u23D) and
                chk0(u12D, tk_neg(u13D)) and chk0(tk_neg(u12D), u13D) and chk0(tk_neg(u12D), tk_neg(u13D))):
            return None, f"b{idx}_killM0"
        omB = {}
        for m_idx, (omT, omC) in ((1, (omgT, W1)), (2, (omg2T, W1 ** 2))):
            vm = tk_mul(P, Kd, Dc, omT, vD); vm_n = omC * vp_c
            t12m = eval_t12_B(Kd, Dc, bmD, zD, vm); t13m = eval_t13(Kd, Dc, bmD, vm)
            c12m = make_rsqrt_cand(Kd, t12m, 1 / mp.sqrt((1 - b0["A2p"]) * (b0["A2p"] * z_c ** 2 - b0["tau1_2"] * vm_n ** 2)))
            c13m = make_rsqrt_cand(Kd, t13m, 1 / mp.sqrt(-(1 - b0["A3p"]) * (b0["A3p"] - vm_n ** 2)))
            u12m = cert_rsqrt(Kd, Dc, t12m, c12m); u13m = cert_rsqrt(Kd, Dc, t13m, c13m)
            if u12m is None or u13m is None: return None, f"b{idx}_m{m_idx}_u"
            chkm = lambda a12, a13: cb_nz(tk_toCB(P, Dc, eval_ew_B(Kd, Dc, bmD, zD, vm, a12, a13, u23D))) or kill_branch_B(Kd, Dc, bmD, zD, vm, a12, a13, u23D)
            if not (chkm(u12m, u13m) and chkm(u12m, tk_neg(u13m)) and chkm(tk_neg(u12m), u13m) and chkm(tk_neg(u12m), tk_neg(u13m))):
                return None, f"b{idx}_m{m_idx}_kill"
            omB[f"u12h_m{m_idx}"] = c12m; omB[f"u13_m{m_idx}"] = c13m
        chartB_certs.append(dict(zC=zC, rad=rad, aInv=aInv, vCand=vCand, invVCand=invVCand,
                                 u12hCand=u12Cand, u13Cand=u13Cand, u23hCand=u23Cand, **omB))

    # all discs apart from each other, also between the three charts
    sp_discs = [(c["spC"], c["rad"]) for c in simple_certs] + [(c["spC"], c["rad"]) for c in pair_certs] + [(c["spC"], c["rad"]) for c in cl4_certs]
    r_discs = [(c["rC"], c["rad"]) for c in smalls_certs]
    z_discs = [(c["zC"], c["rad"]) for c in chartB_certs]
    def check_disj(discs):
        for i in range(len(discs)):
            c1, r1 = discs[i]
            for j in range(i + 1, len(discs)):
                c2_, r2 = discs[j]
                sep = distInf(cen(c1), cen(c2_)) - cbRad(P, Dc, tk_sub(c1, c2_))
                if not (r1 + r2 < sep): return False, (i, j)
        return True, None
    ok, ij = check_disj(sp_discs)
    if not ok: return None, f"spDisj{ij}"
    ok, ij = check_disj(r_discs)
    if not ok: return None, f"rDisj{ij}"
    ok, ij = check_disj(z_discs)
    if not ok: return None, f"zDisj{ij}"
    maxMu2p = cb_up(tk_toCB(P, Dc, bmD["mu2p"]))
    maxR = max(cb_up(tk_toCB(P, Dc, (c[0], [], r))) for c, r in r_discs)
    minSp = min(disc_min_abs(Dc, c, r) for c, r in sp_discs)
    if not (minSp > 0 and maxR * maxMu2p < (minSp << P)):
        ok_pw = True
        for rc, rr in r_discs:
            rB = tk_mul(P, Kd, Dc, bmD["mu2p"], drop_order(Kd, Dc, (rc[0], [], rr)))
            for sc, sr in sp_discs:
                if not cb_nz(tk_toCB(P, Dc, tk_sub(rB, drop_order(Kd, Dc, (sc[0], [], sr))))):
                    ok_pw = False; break
            if not ok_pw: break
        if not ok_pw:
            return None, "okSmallSp"
    maxTau1 = cb_up(tk_toCB(P, Dc, bmD["tau1"]))
    maxSp = max(cb_up(tk_toCB(P, Dc, (c[0], [], r))) for c, r in sp_discs)
    minZ = min(disc_min_abs(Dc, c, r) for c, r in z_discs)
    if not (minZ > 0 and maxSp * maxTau1 < (minZ << P) and maxR * maxMu2p * maxTau1 < (minZ << (2 * P))):
        ok_pw = True
        zD_balls = [drop_order(Kd, Dc, (zc[0], [], zr)) for zc, zr in z_discs]
        for sc, sr in sp_discs:
            sB = tk_mul(P, Kd, Dc, bmD["tau1"], drop_order(Kd, Dc, (sc[0], [], sr)))
            for zB in zD_balls:
                if not cb_nz(tk_toCB(P, Dc, tk_sub(sB, zB))):
                    ok_pw = False; break
            if not ok_pw: break
        if ok_pw:
            t1m2 = tk_mul(P, Kd, Dc, bmD["tau1"], bmD["mu2p"])
            for rc, rr in r_discs:
                sB = tk_mul(P, Kd, Dc, t1m2, drop_order(Kd, Dc, (rc[0], [], rr)))
                for zB in zD_balls:
                    if not cb_nz(tk_toCB(P, Dc, tk_sub(sB, zB))):
                        ok_pw = False; break
                if not ok_pw: break
        if not ok_pw:
            return None, "okSpZ"

    return dict(x0=x0, tau1_0=tau1_0, dx=dx, dtau1=dtau1, sy=sy,
                base=bc, simples=simple_certs, pairs=pair_certs, cl4s=cl4_certs,
                smalls=smalls_certs, chartBs=chartB_certs), "PASS"

def fmt_base_cert_sn1(bc):
    return (f"BaseCertSN1.mk {fmt_tk_c(bc['invAQCand'])} {fmt_tk_c(bc['invSqDiscCand'])} "
            f"{fmt_tk_c(bc['invVCand'])} {fmt_tk_c(bc['invA2Cand'])} {fmt_tk_c(bc['invN2Cand'])} "
            f"{fmt_tk_c(bc['cbrtN3Cand'])} {fmt_tk_c(bc['invSCand'])} "
            f"{fmt_tk_c(bc['invDen3Cand'])} {fmt_tk_c(bc['invMu3SqCand'])}")

def fmt_simple_cert_sn1(c):
    return (f"SN1SimpleCert.mk {fmt_tk_c(c['spC'])} {c['rad']} {fmt_tk_c(c['aInv'])} "
            f"{fmt_tk_c(c['vCand'])} {fmt_tk_c(c['invVCand'])} {fmt_tk_c(c['u12Cand'])} {fmt_tk_c(c['u13Cand'])} "
            f"{fmt_tk_c(c['u23Cand'])} {fmt_tk_c(c['u12_m1'])} {fmt_tk_c(c['u13_m1'])} "
            f"{fmt_tk_c(c['u12_m2'])} {fmt_tk_c(c['u13_m2'])}")

def fmt_kill_sub_opt(ks):
    if ks is None: return "none"
    return (f"(some (SN1KillSub.mk {fmt_tk_c(ks['spC'])} {ks['rad']} {fmt_tk_c(ks['aInv'])} "
            f"{fmt_tk_c(ks['vCand'])} {fmt_tk_c(ks['invVCand'])} "
            f"{fmt_tk_c(ks['u12Cand'])} {fmt_tk_c(ks['u13Cand'])} {fmt_tk_c(ks['u23Cand'])}))")

def fmt_pair_cert_sn1(c):
    return (f"SN1PairCert.mk {fmt_tk_c(c['spC'])} {c['rad']} {fmt_tk_c(c['aInvP'])} {fmt_tk_c(c['aInvM'])} "
            f"{fmt_tk_c(c['vCand'])} {fmt_tk_c(c['invVCand'])} {fmt_tk_c(c['invV2V1Cand'])} "
            f"{fmt_tk_c(c['u12Cand'])} {fmt_tk_c(c['u13Cand'])} {fmt_tk_c(c['u23Cand'])} "
            f"{fmt_tk_c(c['u12_m1'])} {fmt_tk_c(c['u13_m1'])} {fmt_tk_c(c['u12_m2'])} {fmt_tk_c(c['u13_m2'])} "
            f"{fmt_kill_sub_opt(c.get('killP'))} {fmt_kill_sub_opt(c.get('killM'))}")

def fmt_cl4_cert_sn1(c):
    return (f"SN1Cl4Cert.mk {fmt_tk_c(c['spC'])} {c['rad']} "
            f"{fmt_tk_c(c['aInvPP'])} {fmt_tk_c(c['aInvPM'])} {fmt_tk_c(c['aInvMP'])} {fmt_tk_c(c['aInvMM'])} "
            f"{fmt_tk_c(c['vCand'])} {fmt_tk_c(c['invVCand'])} {fmt_tk_c(c['invV2V1Cand'])} "
            f"{fmt_tk_c(c['u12Cand'])} {fmt_tk_c(c['u13Cand'])} {fmt_tk_c(c['u23Cand'])} "
            f"{fmt_tk_c(c['u12_m1'])} {fmt_tk_c(c['u13_m1'])} {fmt_tk_c(c['u12_m2'])} {fmt_tk_c(c['u13_m2'])} "
            f"{fmt_kill_sub_opt(c.get('killPP'))} {fmt_kill_sub_opt(c.get('killPM'))} "
            f"{fmt_kill_sub_opt(c.get('killMP'))} {fmt_kill_sub_opt(c.get('killMM'))}")

def fmt_smalls_cert_sn1(c):
    return (f"SN1SmallSCert.mk {fmt_tk_c(c['rC'])} {c['rad']} {fmt_tk_c(c['aInv'])} "
            f"{fmt_tk_c(c['vCand'])} {fmt_tk_c(c['invVCand'])} {fmt_tk_c(c['invV2V1Cand'])} "
            f"{fmt_tk_c(c['u12Cand'])} {fmt_tk_c(c['u13Cand'])} {fmt_tk_c(c['u23Cand'])} "
            f"{fmt_tk_c(c['u12_m1'])} {fmt_tk_c(c['u13_m1'])} {fmt_tk_c(c['u12_m2'])} {fmt_tk_c(c['u13_m2'])}")

def fmt_chartb_cert_sn1(c):
    return (f"SN1ChartBCert.mk {fmt_tk_c(c['zC'])} {c['rad']} {fmt_tk_c(c['aInv'])} "
            f"{fmt_tk_c(c['vCand'])} {fmt_tk_c(c['invVCand'])} {fmt_tk_c(c['u12hCand'])} {fmt_tk_c(c['u13Cand'])} "
            f"{fmt_tk_c(c['u23hCand'])} {fmt_tk_c(c['u12h_m1'])} {fmt_tk_c(c['u13_m1'])} "
            f"{fmt_tk_c(c['u12h_m2'])} {fmt_tk_c(c['u13_m2'])}")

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
    return f"(mk {co_s} [] {f[2]})"

def box_text(name, i, c, chunk=12):
    """the Lean text of box i of the square `name`"""
    ns = 'Smale6AllMasses.%s.' % name; cut = lambda L: [L[k:k + chunk] for k in range(0, len(L), chunk)]; S, B = cut(c['simples']), cut(c['chartBs'])
    L = ['x0_%d : Pt := %s' % (i, fmt_pt_c(c['x0'])), 'dx_%d : Nat := %d' % (i, c['dx']), 'tau1_%d : Pt := %s' % (i, fmt_pt_c(c['tau1_0'])), 'dtau1_%d : Nat := %d' % (i, c['dtau1']), 'sy_%d : Nat := %d' % (i, c['sy']), 'bc_%d : BaseCertSN1 := %s' % (i, fmt_base_cert_sn1(c['base']))]
    def parts(one, many, kind, L2): return ['%s_%d_%d : List %s := [%s]' % (many, i, k, kind, ', '.join('%s_%d_%d' % (one, i, k * chunk + q) for q in range(len(p)))) for k, p in enumerate(L2)]
    L += ['sm_%d_%d : SN1SimpleCert := %s' % (i, k, fmt_simple_cert_sn1(x)) for k, x in enumerate(c['simples'])] + parts('sm', 'simples', 'SN1SimpleCert', S)
    for key, one, kind, f in (('pairs', 'pr', 'SN1PairCert', fmt_pair_cert_sn1), ('cl4s', 'cl', 'SN1Cl4Cert', fmt_cl4_cert_sn1), ('smalls', 'sr', 'SN1SmallSCert', fmt_smalls_cert_sn1)):
        L += ['%s_%d_%d : %s := %s' % (one, i, k, kind, f(x)) for k, x in enumerate(c[key])] + ['%s_%d : List %s := [%s]' % (key, i, kind, ', '.join('%s_%d_%d' % (one, i, k) for k in range(len(c[key]))))]
    L += ['cb_%d_%d : SN1ChartBCert := %s' % (i, k, fmt_chartb_cert_sn1(x)) for k, x in enumerate(c['chartBs'])] + parts('cb', 'chartBs', 'SN1ChartBCert', B)
    j = lambda n, L2: ' ++ '.join('%s_%d_%d' % (n, i, k) for k in range(len(L2))) or '[]'
    L.append('cert_%d : SmallN1BoxCert := SmallN1BoxCert.mk bc_%d (%s) pairs_%d cl4s_%d smalls_%d (%s)' % (i, i, j('simples', S), i, i, i, j('chartBs', B)))
    return '\n'.join(['import C41PfaffSmallN1Ops_v1', 'import %s_Anc' % name, 'namespace %sD%d' % (ns, i), 'open TTR41CX.T1 Smale6AllMasses.C41PfaffOps Smale6AllMasses.C41PfaffTreeOps Smale6AllMasses.C41PfaffSmallTOps Smale6AllMasses.C41PfaffSmallN1Ops %sAnc' % ns] + ['noncomputable def ' + l for l in L] + ['end %sD%d' % (ns, i), ''])
