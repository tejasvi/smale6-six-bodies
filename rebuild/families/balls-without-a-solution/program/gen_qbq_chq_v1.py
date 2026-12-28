"""Writes the file ChQ<angle> of one ball of the second form, where Q/P lies in a disc: preQ (Y = P/Q, the three roots Q), refineQ (Q near 1 is
pinned to v; then the hypotheses of the lemma q1 of Top<angle>), omegaQ (the other two roots are excluded), chainQ (all together).
The numbers come from qform_num_v1. Called with the angle."""
import sys, os, math, json
sys.set_int_max_str_digits(0)
from fractions import Fraction as Fr
import importlib.util

THETA = int(sys.argv[1])
_argv = list(sys.argv); sys.argv = [sys.argv[0], str(THETA)]
spec = importlib.util.spec_from_file_location("gth", os.path.join(os.path.dirname(os.path.abspath(__file__)), "gen_qb_theta_v1.py"))
gth = importlib.util.module_from_spec(spec); spec.loader.exec_module(gth)
sys.argv = _argv
cl2, chain_mod = gth.cl2, gth.chain_mod
BALL, QBM = gth.BALL, gth.QBM
assert BALL.get("QFORM")
T0, DEXP, DRAT, MB, NB = BALL["T0"], BALL["DEXP"], BALL["DRAT"], BALL["MB"], BALL["NB"]
q, r_, qi, lean_expr = cl2.q, cl2.r_, cl2.qi, cl2.lean_expr
lit_qi, lit_q = cl2.lit_list_qi, cl2.lit_list_q
d, DEL = chain_mod.d, chain_mod.DEL
MU2, MU3 = chain_mod.MU2, chain_mod.MU3
S3LO, S3HI = chain_mod.S3LO, chain_mod.S3HI
TN = gth.TN
RM, RS, AMIN = gth.RM, gth.RS, gth.AMIN
HDR = cl2.HDR
U = gth.U
iT = 1 / T0


def basics(T, I):
    T.append("  have hz_mu2 : ‖(mu2 : ℂ) - toI ⟨%s, (0 : ℚ)⟩‖ ≤ ((%s : ℚ) : ℝ) := by rw [norm_real_sub_toI]; push_cast; linarith [hm]" % (q(MU2), q(DEL)))
    T.append("  have hz_u : ‖u - %s‖ ≤ ((%s : ℚ) : ℝ) := by push_cast; linarith [hu]" % (U, q(d)))
    T.append("  have hz_mu3 : ‖(mu3 : ℂ) - toI ⟨%s, (0 : ℚ)⟩‖ ≤ ((%s : ℚ) : ℝ) := by rw [norm_real_sub_toI]; push_cast; linarith [hmu3b]" % (q(MU3), q(RM["mu3"])))
    T.append("  have h1c : toI ⟨(1 : ℚ), (0 : ℚ)⟩ = 1 := by apply Complex.ext <;> simp [toI]")
    T.append("  have hz_v : ‖v - toI ⟨(1 : ℚ), (0 : ℚ)⟩‖ ≤ ((%s : ℚ) : ℝ) := by rw [h1c]; push_cast; linarith [hv]" % q(RM["v"]))
    T.append("  have hucn : ‖%s‖ = %s := by rw [norm_toI_pyth _ (%s) (by norm_num) (by norm_num)]; norm_num" % (U, r_(T0), q(T0)))
    T.append("  have hun : %s ≤ ‖u‖ := by have := sub_r_le_norm u _ _ hu; rw [hucn] at this; linarith" % r_(I["ulo"]))
    T.append("  have huu : ‖u‖ ≤ %s := by have := norm_le_add_r u _ _ hu; rw [hucn] at this; linarith" % r_(I["uhi"]))
    T.append("  have hvn : %s ≤ ‖v‖ := by have := sub_r_le_norm v 1 _ hv; rw [norm_one] at this; linarith" % r_(I["vlo"]))
    T.append("  have hvu : ‖v‖ ≤ %s := by have := norm_le_add_r v 1 _ hv; rw [norm_one] at this; linarith" % r_(I["vhi"]))
    T.append("  have hmlo : %s ≤ mu3 := by linarith [(abs_le.mp hmu3b).1]" % r_(I["mu3lo"]))
    T.append("  have hmhi : mu3 ≤ %s := by linarith [(abs_le.mp hmu3b).2]" % r_(I["mu3hi"]))
    T.append("  have hm2hi : |mu2| ≤ %s := by rw [abs_le]; constructor <;> linarith [(abs_le.mp hm).1, (abs_le.mp hm).2]" % r_(I["mu2hi"]))
    T.append("  have hm3a : |mu3| ≤ %s := by rw [abs_le]; constructor <;> linarith" % r_(I["mu3hi"]))
    T.append("  have hPcn : ‖toI %s‖ = %s := by rw [norm_toI_pyth _ (%s) (by norm_num) (by norm_num)]; norm_num" % (qi(I["Pc"]), r_(iT), q(iT)))


def hu2m1_block(T, I):
    T.append("  have hu2m1 : %s ≤ ‖u ^ 2 - 1‖ := by" % r_(I["u2m1"]))
    T.append("    have h1 := sq_dist u (%s) _ hu" % U)
    T.append("    rw [hucn] at h1")
    T.append("    have hc : ‖(%s) ^ 2 - 1‖ = %s := by" % (U, r_(1 + T0 ** 2)))
    T.append("      rw [show (%s) ^ 2 - 1 = ((%s : ℝ) : ℂ) by apply Complex.ext <;> simp [toI, sq, Complex.mul_re, Complex.mul_im] <;> norm_num]" % (U, r_(-(1 + T0 ** 2))))
    T.append("      rw [Complex.norm_real, Real.norm_eq_abs]; norm_num")
    T.append("    have h2 : ‖(u ^ 2 - 1) - ((%s) ^ 2 - 1)‖ ≤ %s * (2 * %s + %s) := by rw [show (u ^ 2 - 1) - ((%s) ^ 2 - 1) = u ^ 2 - (%s) ^ 2 by ring]; exact h1" % (
        U, r_(d), r_(T0), r_(d), U, U))
    T.append("    have h3 := sub_r_le_norm (u ^ 2 - 1) _ _ h2")
    T.append("    rw [hc] at h3")
    T.append("    linarith")


def p_near_block(T, I, sfx, hPb, RPx, Plo, Phi, P2m1):
    """|P - Pc| <= RPx (hypothesis hPb): hPn / hPu / hP2m1 (suffix sfx)"""
    Pcq = qi(I["Pc"])
    T.append("  have hPn%s : %s ≤ ‖P‖ := by have := sub_r_le_norm P _ _ %s; rw [hPcn] at this; linarith" % (sfx, r_(Plo), hPb))
    T.append("  have hPu%s : ‖P‖ ≤ %s := by have := norm_le_add_r P _ _ %s; rw [hPcn] at this; linarith" % (sfx, r_(Phi), hPb))
    Pc2q = qi((I["Pc2"][0] - 1, I["Pc2"][1]))
    T.append("  have hP2m1%s : %s ≤ ‖P ^ 2 - 1‖ := by" % (sfx, r_(P2m1)))
    T.append("    have h1 := sq_dist P (toI %s) _ %s" % (Pcq, hPb))
    T.append("    rw [hPcn] at h1")
    T.append("    have hc : ((%s : ℚ) : ℝ) ≤ ‖(toI %s) ^ 2 - 1‖ := by" % (q(I["P2m1c"]), Pcq))
    T.append("      rw [show (toI %s) ^ 2 - 1 = toI %s by apply Complex.ext <;> simp [toI, sq, Complex.mul_re, Complex.mul_im] <;> norm_num]" % (Pcq, Pc2q))
    T.append("      exact modLower_one _ _ (by norm_num) (by norm_num)")
    T.append("    have h2 : ‖(P ^ 2 - 1) - ((toI %s) ^ 2 - 1)‖ ≤ %s * (2 * %s + %s) := by rw [show (P ^ 2 - 1) - ((toI %s) ^ 2 - 1) = P ^ 2 - (toI %s) ^ 2 by ring]; exact h1" % (
        Pcq, r_(RPx), r_(iT), r_(RPx), Pcq, Pcq))
    T.append("    have h3 := sub_r_le_norm (P ^ 2 - 1) _ _ h2")
    T.append("    push_cast at hc")
    T.append("    linarith")


def x12_block(T, sfx, P2m1, uhi, Phi, R12, u2m1):
    T.append("  have hX12%s : ‖X12‖ ≤ %s := by" % (sfx, r_(R12)))
    T.append("    have hd : X12 ^ 2 * ((u ^ 2 - 1) * (P ^ 2 - 1)) = 3 * u ^ 2 * P ^ 2 := by linear_combination h_d12")
    T.append("    have hA2 : %s * %s ≤ ‖(u ^ 2 - 1) * (P ^ 2 - 1)‖ := by rw [norm_mul]; exact mul_le_mul hu2m1 hP2m1%s (by norm_num) (by linarith)" % (
        r_(u2m1), r_(P2m1), sfx))
    T.append("    have hB2 : ‖3 * u ^ 2 * P ^ 2‖ ≤ 3 * %s ^ 2 * %s ^ 2 := by" % (r_(uhi), r_(Phi)))
    T.append("      rw [norm_mul, norm_mul, norm_pow, norm_pow]")
    T.append("      have h3 : ‖(3 : ℂ)‖ = 3 := by norm_num")
    T.append("      rw [h3]")
    T.append("      have a1 := pow_le_pow_left₀ (norm_nonneg u) huu 2")
    T.append("      have a2 := pow_le_pow_left₀ (norm_nonneg P) hPu%s 2" % sfx)
    T.append("      nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖P‖]")
    T.append("    exact x_from_d X12 _ _ (%s * %s) (3 * %s ^ 2 * %s ^ 2) %s hd (by norm_num) hA2 hB2 (by norm_num) (by norm_num)" % (
        r_(u2m1), r_(P2m1), r_(uhi), r_(Phi), r_(R12)))


def thin_block(T, I, sfx, Plo, Phi, Qhi, R12, K, hQu):
    BH = "(1 + %s * %s ^ 3 * %s + %s * %s ^ 3 * %s)" % (r_(I["mu2hi"]), r_(I["uhi"]), r_(Phi), r_(I["mu3hi"]), r_(I["vhi"]), r_(Qhi))
    T.append("  have hBH%s := bh_bound mu2 mu3 u v P Q %s %s %s %s %s %s hm2hi hm3a huu hvu hPu%s %s" % (
        sfx, r_(I["mu2hi"]), r_(I["mu3hi"]), r_(I["uhi"]), r_(I["vhi"]), r_(Phi), r_(Qhi), sfx, hQu))
    T.append("  have hK%s : ‖v ^ 2 - Q ^ 2‖ * ‖X13‖ ^ 3 ≤ %s := by" % (sfx, r_(K)))
    T.append("    have h := thin_bound mu2 mu3 u v P Q X12 X13 _ _ %s %s %s %s %s %s %s %s %s %s %s %s hthin (sqrt3_hi.trans (by norm_num)) (by norm_num) hmlo hm2hi (by norm_num) hun huu hvu (by norm_num) hPn%s hPu%s %s hBH%s (by norm_num) hA hX12%s" % (
        r_(S3HI), r_(I["mu3lo"]), r_(I["mu2hi"]), r_(I["ulo"]), r_(I["uhi"]), r_(I["vhi"]), r_(Plo), r_(Phi), r_(Qhi), BH, r_(AMIN), r_(R12),
        sfx, sfx, hQu, sfx, sfx))
    T.append("    exact h.trans (by norm_num)")


PRE_HYPS = ("    (h_cub : 1 + (mu2 : ℂ) * u * P ^ 3 + (mu3 : ℂ) * v * Q ^ 3 = 0)\n"
            "    (h_row1 : 3 * u ^ 2 * v ^ 2 * th * (bp : ℂ) + th * ((mu2 : ℂ) * (u ^ 2 - 1) * v ^ 2 * X12 ^ 3 + (mu3 : ℂ) * (v ^ 2 - 1) * u ^ 2 * X13 ^ 3) - 3 * u ^ 2 * v ^ 2 = 0)")
THIN_HYPS = ("    (h_d12 : X12 ^ 2 * (u ^ 2 - 1) * (P ^ 2 - 1) - 3 * u ^ 2 * P ^ 2 = 0)\n"
             "    (h_d13 : X13 ^ 2 * (v ^ 2 - 1) * (Q ^ 2 - 1) - 3 * v ^ 2 * Q ^ 2 = 0)\n"
             "    (h_row1 : 3 * u ^ 2 * v ^ 2 * th * (bp : ℂ) + th * ((mu2 : ℂ) * (u ^ 2 - 1) * v ^ 2 * X12 ^ 3 + (mu3 : ℂ) * (v ^ 2 - 1) * u ^ 2 * X13 ^ 3) - 3 * u ^ 2 * v ^ 2 = 0)\n"
             "    (h_row2 : 3 * P ^ 2 * Q ^ 2 * (eta0 - th * (bp : ℂ) + 1) - th * ((mu2 : ℂ) * (P ^ 2 - 1) * Q ^ 2 * X12 ^ 3 + (mu3 : ℂ) * (Q ^ 2 - 1) * P ^ 2 * X13 ^ 3) = 0)\n"
             "    (h_lock : (Real.sqrt 3 : ℂ) * th * (1 + (mu2 : ℂ) * u ^ 3 * P + (mu3 : ℂ) * v ^ 3 * Q) = (alpha ^ 3 - 1) * eta0)")


def common_hyps(I):
    return ("    (hQ0 : Q ≠ 0) (hmu3 : 0 < mu3) (hm : |mu2 - %s| ≤ %s) (hu : ‖u - %s‖ ≤ %s)\n"
            "    (hmu3b : |mu3 - %s| ≤ %s) (hv : ‖v - 1‖ ≤ %s)" % (r_(MU2), r_(DEL), U, r_(d), r_(MU3), r_(RM["mu3"]), r_(RM["v"])))


def emit_preQ(I, QN):
    cq = qi(I["cth"]); invq = qi(I["invc"]); Pcq = qi(I["Pc"])
    DQ = I["DQ"]
    T = []
    T.append("theorem preQ (mu2 mu3 bp : ℝ) (u v P Q X12 X13 th : ℂ)")
    T.append(PRE_HYPS)
    T.append(common_hyps(I))
    T.append("    (hY : ‖Q / P - toI %s‖ ≤ %s) :" % (cq, r_(d)))
    T.append("    ‖P / Q - toI %s‖ ≤ %s ∧ ‖Q ^ 3 - 1‖ ≤ %s ∧ (‖Q - 1‖ ≤ %s ∨ ‖Q - wE‖ ≤ %s ∨ ‖Q - wE ^ 2‖ ≤ %s) ∧ th ≠ 0 := by" % (
        Pcq, r_(I["RY"]), r_(QN["EQ3q"]), r_(QN["R1Qq"]), r_(QN["R1Qq"]), r_(QN["R1Qq"])))
    basics(T, I)
    T.append("  -- Y = P / Q")
    T.append("  have hcn : ((%s : ℚ) : ℝ) ≤ ‖toI %s‖ := modLower_one _ _ (by norm_num) (by norm_num)" % (q(I["cn"]), cq))
    T.append("  have hcn' : %s ≤ ‖toI %s‖ := by have := hcn; push_cast at this; exact this" % (r_(I["cn"]), cq))
    T.append("  have hYinv := inv_near (Q / P) (toI %s) %s %s (by norm_num) hcn' (by norm_num) hY" % (cq, r_(d), r_(I["cn"])))
    T.append("  rw [one_div_div, inv_toI %s %s (by decide +kernel)] at hYinv" % (cq, invq))
    dq = (I["invc"][0] - I["Pc"][0], I["invc"][1] - I["Pc"][1])
    T.append("  have hgP : ‖toI %s - toI %s‖ ≤ ((%s : ℚ) : ℝ) := by" % (invq, Pcq, q(I["gapP"])))
    T.append("    rw [show toI %s - toI %s = toI %s by apply Complex.ext <;> simp [toI] <;> norm_num]" % (invq, Pcq, qi(dq)))
    T.append("    exact modUpper_one _ _ (by norm_num) (by norm_num)")
    T.append("  have hYb : ‖P / Q - toI %s‖ ≤ %s := by" % (Pcq, r_(I["RY"])))
    T.append("    calc ‖P / Q - toI %s‖ ≤ ‖P / Q - toI %s‖ + ‖toI %s - toI %s‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _" % (Pcq, invq, invq, Pcq))
    T.append("      _ ≤ %s / (%s * (%s - %s)) + ((%s : ℚ) : ℝ) := add_le_add hYinv hgP" % (r_(d), r_(I["cn"]), r_(I["cn"]), r_(d), q(I["gapP"])))
    T.append("      _ ≤ %s := by push_cast; norm_num" % r_(I["RY"]))
    T.append("  have hz_Y : ‖P / Q - toI %s‖ ≤ ((%s : ℚ) : ℝ) := by push_cast; linarith [hYb]" % (Pcq, q(RM["P"])))
    T.append("  -- G = 1 + mu2 u Y^3 + mu3 v, the ball's ddmFQ at Y")
    T.append("  have hFQ := ddmFQ mu2 u (P / Q) mu3 v %s %s %s %s (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) hz_mu2 hz_u hz_Y hz_mu3 hz_v" % (
        lit_qi(I["cenQ"]), lit_qi(I["gQ_"]), lit_q(I["mgQ"]), qi(I["fcQ"])))
    T.append("  have hBFQ : (ddmBFQ %s : ℚ) ≤ %s := by decide +kernel" % (lit_q(I["mgQ"]), q(I["BFQ"])))
    # parenthesised: lean_expr renders a bare sum, and `1 - G` must subtract the whole of G (qq270b: `1 - a + b + c` parse)
    G = "(" + lean_expr(DQ.F, DQ.z, ["(mu2 : ℂ)", "u", "(P / Q)", "(mu3 : ℂ)", "v"]) + ")"
    T.append("  have hfcn : ‖toI %s‖ ≤ ((%s : ℚ) : ℝ) := modUpper_one _ _ (by norm_num) (by norm_num)" % (qi(I["fcQ"]), q(I["gQ"])))
    T.append("  have hGn : ‖%s‖ ≤ ((%s : ℚ) : ℝ) + ((%s : ℚ) : ℝ) := norm_le_of_sub _ _ _ _ (hFQ.trans (Rat.cast_le.mpr hBFQ)) hfcn" % (G, q(I["gQ"]), q(I["BFQ"])))
    T.append("  have hGid : (Q ^ 3 - 1) * (1 - %s) = %s := by" % (G, G))
    T.append("    have hPY : P = P / Q * Q := (div_mul_cancel₀ P hQ0).symm")
    T.append("    have hc' : 1 + (mu2 : ℂ) * u * (P / Q * Q) ^ 3 + (mu3 : ℂ) * v * Q ^ 3 = 0 := by rw [← hPY]; exact h_cub")
    T.append("    linear_combination (-1 : ℂ) * hc'")
    g = QN["g"]
    T.append("  have h1G : %s ≤ ‖1 - %s‖ := by" % (r_(1 - g), G))
    T.append("    have h := sub_r_le_norm (1 - %s) 1 (((%s : ℚ) : ℝ) + ((%s : ℚ) : ℝ)) (by rw [show (1 - %s) - 1 = -(%s) by ring, norm_neg]; exact hGn)" % (
        G, q(I["gQ"]), q(I["BFQ"]), G, G))
    T.append("    rw [norm_one] at h; push_cast at h; linarith")
    T.append("  have hQ3 : ‖Q ^ 3 - 1‖ ≤ %s := by" % r_(QN["EQ3q"]))
    T.append("    have h1 : ‖Q ^ 3 - 1‖ * ‖1 - %s‖ ≤ ((%s : ℚ) : ℝ) + ((%s : ℚ) : ℝ) := by rw [← norm_mul, hGid]; exact hGn" % (G, q(I["gQ"]), q(I["BFQ"])))
    T.append("    exact (div_bound _ _ _ _ (by norm_num) h1G (norm_nonneg _) h1).trans (by push_cast; norm_num)")
    T.append("  have hQ3' : ‖Q ^ 3 - (1 : ℂ) ^ 3‖ ≤ %s := by rw [one_pow]; exact hQ3" % r_(QN["EQ3q"]))
    T.append("  have hroots := cube_loc wE_rel Q 1 1 %s (by norm_num) (by simp) hQ3'" % r_(QN["EQ3q"]))
    R = r_(QN["R1Qq"])
    T.append("  have hr' : ‖Q - 1‖ ≤ %s ∨ ‖Q - wE‖ ≤ %s ∨ ‖Q - wE ^ 2‖ ≤ %s := by" % (R, R, R))
    T.append("    rcases hroots with h | h | h")
    T.append("    · left; exact h.trans (by norm_num)")
    T.append("    · right; left; rw [one_mul] at h; exact h.trans (by norm_num)")
    T.append("    · right; right; rw [one_mul] at h; exact h.trans (by norm_num)")
    T.append("  have hth : th ≠ 0 := by")
    T.append("    intro h0")
    T.append("    rw [h0] at h_row1")
    T.append("    have h2 : u ^ 2 * v ^ 2 = 0 := by linear_combination -(1 / 3 : ℂ) * h_row1")
    T.append("    have h3 : ‖u‖ ^ 2 * ‖v‖ ^ 2 = 0 := by rw [← norm_pow, ← norm_pow, ← norm_mul, h2, norm_zero]")
    T.append("    have hu0 : 0 < ‖u‖ := by linarith")
    T.append("    have hv0 : 0 < ‖v‖ := by linarith")
    T.append("    have h4 : 0 < ‖u‖ ^ 2 * ‖v‖ ^ 2 := by positivity")
    T.append("    linarith")
    T.append("  exact ⟨hYb, hQ3, hr', hth⟩\n")
    return "\n".join(T)


def x13_lower(T, I, sfx, R1, Mq, B2, s2, qcen, hq, hQn):
    """from h_d13 with |v^2 - 1| <= RS, |Q^2 - 1| <= Mq (hq1<sfx>), |v| >= vlo, |Q| >= 1 - R1: |X13|^2 >= B2, |X13| >= s2, |X13|^3 >= B2 s2"""
    T.append("  have hX2%s : %s ≤ ‖X13‖ ^ 2 := by" % (sfx, r_(B2)))
    T.append("    have hd : X13 ^ 2 * ((v ^ 2 - 1) * (Q ^ 2 - 1)) = 3 * v ^ 2 * Q ^ 2 := by linear_combination h_d13")
    T.append("    have h1 : ‖X13‖ ^ 2 * (‖v ^ 2 - 1‖ * ‖Q ^ 2 - 1‖) = 3 * ‖v‖ ^ 2 * ‖Q‖ ^ 2 := by")
    T.append("      have := congrArg norm hd")
    T.append("      simp only [norm_mul, norm_pow] at this")
    T.append("      have h3 : ‖(3 : ℂ)‖ = 3 := by norm_num")
    T.append("      rw [h3] at this; linarith")
    T.append("    have h2 : 3 * (%s) ^ 2 * (1 - %s) ^ 2 ≤ 3 * ‖v‖ ^ 2 * ‖Q‖ ^ 2 := by" % (r_(I["vlo"]), r_(R1)))
    T.append("      have a1 := pow_le_pow_left₀ (by norm_num) hvn 2")
    T.append("      have a2 := pow_le_pow_left₀ (by norm_num) %s 2" % hQn)
    T.append("      nlinarith [sq_nonneg ‖v‖, sq_nonneg ‖Q‖]")
    T.append("    have h3 : ‖v ^ 2 - 1‖ * ‖Q ^ 2 - 1‖ ≤ %s * %s := mul_le_mul hs hq1%s (norm_nonneg _) (by norm_num)" % (r_(RS), r_(Mq), sfx))
    T.append("    have h4 : 3 * (%s) ^ 2 * (1 - %s) ^ 2 ≤ ‖X13‖ ^ 2 * (%s * %s) := by" % (r_(I["vlo"]), r_(R1), r_(RS), r_(Mq)))
    T.append("      calc _ ≤ 3 * ‖v‖ ^ 2 * ‖Q‖ ^ 2 := h2")
    T.append("        _ = ‖X13‖ ^ 2 * (‖v ^ 2 - 1‖ * ‖Q ^ 2 - 1‖) := h1.symm")
    T.append("        _ ≤ ‖X13‖ ^ 2 * (%s * %s) := mul_le_mul_of_nonneg_left h3 (by positivity)" % (r_(RS), r_(Mq)))
    T.append("    have h5 : %s * (%s * %s) ≤ 3 * (%s) ^ 2 * (1 - %s) ^ 2 := by norm_num" % (r_(B2), r_(RS), r_(Mq), r_(I["vlo"]), r_(R1)))
    T.append("    have h6 : %s * (%s * %s) ≤ ‖X13‖ ^ 2 * (%s * %s) := h5.trans h4" % (r_(B2), r_(RS), r_(Mq), r_(RS), r_(Mq)))
    T.append("    exact le_of_mul_le_mul_right h6 (by norm_num)")
    T.append("  have hX1%s : %s ≤ ‖X13‖ := by" % (sfx, r_(s2)))
    T.append("    have h1 : (%s) ^ 2 ≤ ‖X13‖ ^ 2 := le_trans (by norm_num) hX2%s" % (r_(s2), sfx))
    T.append("    exact le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) h1")
    T.append("  have hX3%s : %s * %s ≤ ‖X13‖ ^ 3 := by" % (sfx, r_(B2), r_(s2)))
    T.append("    calc %s * %s ≤ ‖X13‖ ^ 2 * ‖X13‖ := mul_le_mul hX2%s hX1%s (by norm_num) (by positivity)" % (r_(B2), r_(s2), sfx, sfx))
    T.append("      _ = ‖X13‖ ^ 3 := by ring")


def emit_refineQ(I, QN):
    Pcq = qi(I["Pc"])
    T = []
    T.append("theorem refineQ (mu2 mu3 bp : ℝ) (u v P Q X12 X13 th eta0 alpha : ℂ)")
    T.append(THIN_HYPS)
    T.append(common_hyps(I))
    T.append("    (hs : ‖v ^ 2 - 1‖ ≤ %s) (hA : %s ≤ ‖alpha ^ 3 - 1‖) (hYb : ‖P / Q - toI %s‖ ≤ %s) (hq : ‖Q - 1‖ ≤ %s) (hth : th ≠ 0) :" % (
        r_(RS), r_(AMIN), Pcq, r_(I["RY"]), r_(QN["R1Qq"])))
    T.append("    ‖P - toI %s‖ ≤ %s ∧ ‖X12‖ ≤ %s ∧ ‖Q - 1‖ ≤ %s ∧ ‖v ^ 2 - Q ^ 2‖ * ‖X13‖ ^ 3 ≤ %s := by" % (
        Pcq, r_(I["RPq1"]), r_(I["R12q1"]), r_(I["RQq1"]), r_(I["Kq1"])))
    basics(T, I)
    hu2m1_block(T, I)
    T.append("  have hA1 : alpha ^ 3 - 1 ≠ 0 := by intro h0; rw [h0, norm_zero] at hA; norm_num at hA")
    T.append("  have hthin := thin_identity mu2 mu3 bp u v P Q X12 X13 th eta0 alpha h_row1 h_row2 h_lock hA1 hth")
    T.append("  -- P from Y = P / Q and Q")
    T.append("  have hPgen : ‖P - toI %s‖ ≤ %s * ‖Q‖ + %s * ‖Q - 1‖ := by" % (Pcq, r_(I["RY"]), r_(iT)))
    T.append("    have e : P - toI %s = (P / Q - toI %s) * Q + toI %s * (Q - 1) := by rw [sub_mul, div_mul_cancel₀ P hQ0]; ring" % (Pcq, Pcq, Pcq))
    T.append("    rw [e]")
    T.append("    calc ‖(P / Q - toI %s) * Q + toI %s * (Q - 1)‖ ≤ ‖(P / Q - toI %s) * Q‖ + ‖toI %s * (Q - 1)‖ := norm_add_le _ _" % (Pcq, Pcq, Pcq, Pcq))
    T.append("      _ = ‖P / Q - toI %s‖ * ‖Q‖ + ‖toI %s‖ * ‖Q - 1‖ := by rw [norm_mul, norm_mul]" % (Pcq, Pcq))
    T.append("      _ ≤ %s * ‖Q‖ + %s * ‖Q - 1‖ := by rw [hPcn]; exact add_le_add (mul_le_mul_of_nonneg_right hYb (norm_nonneg _)) le_rfl" % (
        r_(I["RY"]), r_(iT)))
    T.append("  -- coarse (Q ~ 1 within R1Qq)")
    T.append("  have hQn_c : %s ≤ ‖Q‖ := by have := sub_r_le_norm Q 1 _ hq; rw [norm_one] at this; linarith" % r_(QN["Qlo_c"]))
    T.append("  have hQu_c : ‖Q‖ ≤ %s := by have := norm_le_add_r Q 1 _ hq; rw [norm_one] at this; linarith" % r_(QN["Qhi_c"]))
    T.append("  have hPb_c : ‖P - toI %s‖ ≤ %s := by" % (Pcq, r_(QN["RPc"])))
    T.append("    have h := hPgen")
    T.append("    have h2 : %s * ‖Q‖ ≤ %s * %s := mul_le_mul_of_nonneg_left hQu_c (by norm_num)" % (r_(I["RY"]), r_(I["RY"]), r_(QN["Qhi_c"])))
    T.append("    have h3 : %s * ‖Q - 1‖ ≤ %s * %s := mul_le_mul_of_nonneg_left hq (by norm_num)" % (r_(iT), r_(iT), r_(QN["R1Qq"])))
    T.append("    have h4 : %s * %s + %s * %s ≤ %s := by norm_num" % (r_(I["RY"]), r_(QN["Qhi_c"]), r_(iT), r_(QN["R1Qq"]), r_(QN["RPc"])))
    T.append("    linarith")
    p_near_block(T, I, "_c", "hPb_c", QN["RPc"], QN["Plo_c"], QN["Phi_c"], QN["P2m1_c"])
    x12_block(T, "_c", QN["P2m1_c"], I["uhi"], QN["Phi_c"], QN["R12_c"], I["u2m1"])
    thin_block(T, I, "_c", QN["Plo_c"], QN["Phi_c"], QN["Qhi_c"], QN["R12_c"], QN["K_c"], "hQu_c")
    T.append("  -- |X13| large, Q pinned to v")
    T.append("  have hq1_c : ‖Q ^ 2 - 1‖ ≤ %s := by have h := sq_dist Q 1 _ hq; rw [norm_one, one_pow] at h; exact h.trans (by norm_num)" % r_(QN["Mq_c"]))
    x13_lower(T, I, "_c", QN["R1Qq"], QN["Mq_c"], QN["B2_c"], QN["s2_c"], None, "hq", "hQn_c")
    T.append("  have hVQ : ‖v ^ 2 - Q ^ 2‖ ≤ %s := by" % r_(QN["VQ_c"]))
    T.append("    have h1 : ‖v ^ 2 - Q ^ 2‖ * (%s * %s) ≤ %s := le_trans (mul_le_mul_of_nonneg_left hX3_c (norm_nonneg _)) hK_c" % (
        r_(QN["B2_c"]), r_(QN["s2_c"]), r_(QN["K_c"])))
    T.append("    exact (div_bound _ _ _ _ (by norm_num) (le_refl _) (norm_nonneg _) h1).trans (by norm_num)")
    T.append("  have hsum : %s ≤ ‖v + Q‖ := by" % r_(QN["SUMlo"]))
    T.append("    have h : ‖(v + Q) - 2‖ ≤ %s + %s := by" % (r_(RM["v"]), r_(QN["R1Qq"])))
    T.append("      calc ‖(v + Q) - 2‖ = ‖(v - 1) + (Q - 1)‖ := by congr 1; ring")
    T.append("        _ ≤ ‖v - 1‖ + ‖Q - 1‖ := norm_add_le _ _")
    T.append("        _ ≤ %s + %s := add_le_add hv hq" % (r_(RM["v"]), r_(QN["R1Qq"])))
    T.append("    have h2 := sub_r_le_norm (v + Q) 2 _ h")
    T.append("    have h3 : ‖(2 : ℂ)‖ = 2 := by norm_num")
    T.append("    rw [h3] at h2; linarith")
    T.append("  have hQv : ‖Q - v‖ ≤ %s := by" % r_(QN["tinyQ"]))
    T.append("    have e : (Q - v) * (v + Q) = -(v ^ 2 - Q ^ 2) := by ring")
    T.append("    have h1 : ‖Q - v‖ * ‖v + Q‖ ≤ %s := by rw [← norm_mul, e, norm_neg]; exact hVQ" % r_(QN["VQ_c"]))
    T.append("    exact (div_bound _ _ _ _ (by norm_num) hsum (norm_nonneg _) h1).trans (by norm_num)")
    T.append("  have hQ1v : ‖Q - 1‖ ≤ %s := by" % r_(QN["RQv"]))
    T.append("    calc ‖Q - 1‖ = ‖(Q - v) + (v - 1)‖ := by congr 1; ring")
    T.append("      _ ≤ ‖Q - v‖ + ‖v - 1‖ := norm_add_le _ _")
    T.append("      _ ≤ %s := by linarith [hQv, hv]" % r_(QN["RQv"]))
    T.append("  -- the hypotheses of %s.Q1Top%s.q1" % (NB, TN))
    T.append("  have hQu_v : ‖Q‖ ≤ 1 + %s := by have := norm_le_add_r Q 1 _ hQ1v; rw [norm_one] at this; linarith" % r_(QN["RQv"]))
    T.append("  have hPb : ‖P - toI %s‖ ≤ %s := by" % (Pcq, r_(I["RPq1"])))
    T.append("    have h := hPgen")
    T.append("    have h2 : %s * ‖Q‖ ≤ %s * (1 + %s) := mul_le_mul_of_nonneg_left hQu_v (by norm_num)" % (r_(I["RY"]), r_(I["RY"]), r_(QN["RQv"])))
    T.append("    have h3 : %s * ‖Q - 1‖ ≤ %s * %s := mul_le_mul_of_nonneg_left hQ1v (by norm_num)" % (r_(iT), r_(iT), r_(QN["RQv"])))
    T.append("    have h4 : %s * (1 + %s) + %s * %s ≤ %s := by norm_num" % (r_(I["RY"]), r_(QN["RQv"]), r_(iT), r_(QN["RQv"]), r_(I["RPq1"])))
    T.append("    linarith")
    T.append("  have hQr : ‖Q - 1‖ ≤ %s := hQ1v.trans (by norm_num)" % r_(I["RQq1"]))
    p_near_block(T, I, "_z", "hPb", I["RPq1"], I["Ploq1"], I["Phiq1"], I["P2m1q1"])
    x12_block(T, "_z", I["P2m1q1"], I["uhi"], I["Phiq1"], I["R12q1"], I["u2m1"])
    T.append("  have hq_z : ‖Q - 1‖ ≤ %s := hQ1v.trans (by norm_num)" % r_(I["R1Q"]))
    T.append("  have hQu_z : ‖Q‖ ≤ %s := by have := norm_le_add_r Q 1 _ hq_z; rw [norm_one] at this; linarith" % r_(I["Qhi"]))
    thin_block(T, I, "_z", I["Ploq1"], I["Phiq1"], I["Qhi"], I["R12q1"], I["Kq1"], "hQu_z")
    T.append("  exact ⟨hPb, hX12_z, hQr, hK_z⟩\n")
    return "\n".join(T)


def emit_omega_killQ(QN):
    """= gen_qb_theta_v1.emit_omega with the Q-form constants (R1Qq, Kw)"""
    R1, K, L0, Mq, B2, s2 = QN["R1Qq"], QN["K_w"], QN["L0w"], QN["Mqw"], QN["B2w"], QN["s2w"]
    vlo = 1 - RM["v"]
    T = []
    T.append("theorem omega_killQ (v Q X13 t : ℂ) (ht : t ^ 2 + t + 1 = 0) (hq : ‖Q - t‖ ≤ %s) (hs : ‖v ^ 2 - 1‖ ≤ %s)" % (r_(R1), r_(RS)))
    T.append("    (hvn : %s ≤ ‖v‖) (h_d13 : X13 ^ 2 * (v ^ 2 - 1) * (Q ^ 2 - 1) - 3 * v ^ 2 * Q ^ 2 = 0)" % r_(vlo))
    T.append("    (hK : ‖v ^ 2 - Q ^ 2‖ * ‖X13‖ ^ 3 ≤ %s) : False := by" % r_(K))
    T.append("  have htn : ‖t‖ = 1 := norm_root t ht")
    T.append("  have hQ2 : ‖Q ^ 2 - t ^ 2‖ ≤ %s * (2 * 1 + %s) := by have := sq_dist Q t _ hq; rw [htn] at this; exact this" % (r_(R1), r_(R1)))
    T.append("  have hQn : 1 - %s ≤ ‖Q‖ := by have := sub_r_le_norm Q t _ hq; rw [htn] at this; linarith" % r_(R1))
    T.append("  have h1t : ‖1 - t ^ 2‖ = Real.sqrt 3 := norm_one_sub_sq_root t ht")
    T.append("  have hlo := sqrt3_lo")
    T.append("  have hhi := sqrt3_hi")
    T.append("  have hL0 : %s ≤ ‖v ^ 2 - Q ^ 2‖ := by" % r_(L0))
    T.append("    have e : (1 : ℂ) - t ^ 2 = -(v ^ 2 - 1) + (v ^ 2 - Q ^ 2) + (Q ^ 2 - t ^ 2) := by ring")
    T.append("    have h2 : ‖(1 : ℂ) - t ^ 2‖ ≤ ‖v ^ 2 - 1‖ + ‖v ^ 2 - Q ^ 2‖ + ‖Q ^ 2 - t ^ 2‖ := by")
    T.append("      rw [e]")
    T.append("      calc ‖-(v ^ 2 - 1) + (v ^ 2 - Q ^ 2) + (Q ^ 2 - t ^ 2)‖ ≤ ‖-(v ^ 2 - 1) + (v ^ 2 - Q ^ 2)‖ + ‖Q ^ 2 - t ^ 2‖ := norm_add_le _ _")
    T.append("        _ ≤ ‖-(v ^ 2 - 1)‖ + ‖v ^ 2 - Q ^ 2‖ + ‖Q ^ 2 - t ^ 2‖ := by linarith [norm_add_le (-(v ^ 2 - 1)) (v ^ 2 - Q ^ 2)]")
    T.append("        _ = ‖v ^ 2 - 1‖ + ‖v ^ 2 - Q ^ 2‖ + ‖Q ^ 2 - t ^ 2‖ := by rw [norm_neg]")
    T.append("    rw [h1t] at h2")
    T.append("    have : %s ≤ Real.sqrt 3 - %s - %s * (2 * 1 + %s) := by linarith" % (r_(L0), r_(RS), r_(R1), r_(R1)))
    T.append("    linarith")
    T.append("  have hq1 : ‖Q ^ 2 - 1‖ ≤ %s := by" % r_(Mq))
    T.append("    have e : Q ^ 2 - 1 = (Q ^ 2 - t ^ 2) - (1 - t ^ 2) := by ring")
    T.append("    rw [e]")
    T.append("    have := norm_sub_le (Q ^ 2 - t ^ 2) (1 - t ^ 2)")
    T.append("    rw [h1t] at this")
    T.append("    linarith")
    I_ = dict(vlo=vlo)
    TT = []
    x13_lower(TT, I_, "", R1, Mq, B2, s2, None, "hq", "hQn")
    # x13_lower names its |Q^2 - 1| hypothesis hq1<sfx> = hq1 here
    T.extend(TT)
    T.append("  have hfin : %s * (%s * %s) ≤ ‖v ^ 2 - Q ^ 2‖ * ‖X13‖ ^ 3 := mul_le_mul hL0 hX3 (by norm_num) (norm_nonneg _)" % (r_(L0), r_(B2), r_(s2)))
    T.append("  have : %s < %s * (%s * %s) := by norm_num" % (r_(K), r_(L0), r_(B2), r_(s2)))
    T.append("  linarith\n")
    return "\n".join(T)


def emit_omegaQ(I, QN):
    Pcq = qi(I["Pc"])
    T = []
    T.append("theorem omegaQ (mu2 mu3 bp : ℝ) (u v P Q X12 X13 th eta0 alpha t : ℂ) (ht : t ^ 2 + t + 1 = 0)")
    T.append(THIN_HYPS)
    T.append(common_hyps(I))
    T.append("    (hs : ‖v ^ 2 - 1‖ ≤ %s) (hA : %s ≤ ‖alpha ^ 3 - 1‖) (hYb : ‖P / Q - toI %s‖ ≤ %s) (hq : ‖Q - t‖ ≤ %s) (hth : th ≠ 0) : False := by" % (
        r_(RS), r_(AMIN), Pcq, r_(I["RY"]), r_(QN["R1Qq"])))
    basics(T, I)
    hu2m1_block(T, I)
    T.append("  have hA1 : alpha ^ 3 - 1 ≠ 0 := by intro h0; rw [h0, norm_zero] at hA; norm_num at hA")
    T.append("  have hthin := thin_identity mu2 mu3 bp u v P Q X12 X13 th eta0 alpha h_row1 h_row2 h_lock hA1 hth")
    T.append("  have htn : ‖t‖ = 1 := norm_root t ht")
    T.append("  have hQn_w : 1 - %s ≤ ‖Q‖ := by have := sub_r_le_norm Q t _ hq; rw [htn] at this; linarith" % r_(QN["R1Qq"]))
    T.append("  have hQu_w : ‖Q‖ ≤ %s := by have := norm_le_add_r Q t _ hq; rw [htn] at this; linarith" % r_(QN["Qhi_w"]))
    T.append("  have hYn : %s - %s ≤ ‖P / Q‖ := by have := sub_r_le_norm (P / Q) _ _ hYb; rw [hPcn] at this; linarith" % (r_(iT), r_(I["RY"])))
    T.append("  have hYu : ‖P / Q‖ ≤ %s + %s := by have := norm_le_add_r (P / Q) _ _ hYb; rw [hPcn] at this; linarith" % (r_(iT), r_(I["RY"])))
    T.append("  have hPQ : ‖P‖ = ‖P / Q‖ * ‖Q‖ := by rw [← norm_mul, div_mul_cancel₀ P hQ0]")
    T.append("  have hPn_w : %s ≤ ‖P‖ := by" % r_(QN["Plo_w"]))
    T.append("    rw [hPQ]")
    T.append("    calc %s ≤ (%s - %s) * (1 - %s) := by norm_num" % (r_(QN["Plo_w"]), r_(iT), r_(I["RY"]), r_(QN["R1Qq"])))
    T.append("      _ ≤ ‖P / Q‖ * ‖Q‖ := mul_le_mul hYn hQn_w (by norm_num) (norm_nonneg _)")
    T.append("  have hPu_w : ‖P‖ ≤ %s := by" % r_(QN["Phi_w"]))
    T.append("    rw [hPQ]")
    T.append("    calc ‖P / Q‖ * ‖Q‖ ≤ (%s + %s) * (1 + %s) := mul_le_mul hYu (by linarith [hQu_w]) (norm_nonneg _) (by norm_num)" % (
        r_(iT), r_(I["RY"]), r_(QN["R1Qq"])))
    T.append("      _ ≤ %s := by norm_num" % r_(QN["Phi_w"]))
    T.append("  have hP2m1_w : %s ≤ ‖P ^ 2 - 1‖ := by" % r_(QN["P2m1_w"]))
    T.append("    have h1 : ‖P ^ 2‖ - ‖(1 : ℂ)‖ ≤ ‖P ^ 2 - 1‖ := norm_sub_norm_le _ _")
    T.append("    rw [norm_pow, norm_one] at h1")
    T.append("    have h2 : (%s) ^ 2 ≤ ‖P‖ ^ 2 := pow_le_pow_left₀ (by norm_num) hPn_w 2" % r_(QN["Plo_w"]))
    T.append("    have h3 : %s ≤ (%s) ^ 2 - 1 := by norm_num" % (r_(QN["P2m1_w"]), r_(QN["Plo_w"])))
    T.append("    linarith")
    x12_block(T, "_w", QN["P2m1_w"], I["uhi"], QN["Phi_w"], QN["R12_w"], I["u2m1"])
    thin_block(T, I, "_w", QN["Plo_w"], QN["Phi_w"], QN["Qhi_w"], QN["R12_w"], QN["K_w"], "hQu_w")
    T.append("  exact omega_killQ v Q X13 t ht hq hs hvn h_d13 hK_w\n")
    return "\n".join(T)


def emit_chainQ(I, QN):
    cq = qi(I["cth"])
    T = []
    T.append("theorem chainQ (mu2 mu3 bp r : ℝ) (u v l3 P Q X12 X13 X23 th eta0 alpha zeta : ℂ)")
    T.append("    (h_b1 : 1 + (mu2 : ℂ) * u + (mu3 : ℂ) * l3 * v = 0)")
    T.append("    (h_b2 : u ^ 2 * v ^ 2 + (mu2 : ℂ) * v ^ 2 + (mu3 : ℂ) * u ^ 2 = 0)")
    T.append("    (h_cub : 1 + (mu2 : ℂ) * u * P ^ 3 + (mu3 : ℂ) * v * Q ^ 3 = 0)")
    T.append("    (h_d12 : X12 ^ 2 * (u ^ 2 - 1) * (P ^ 2 - 1) - 3 * u ^ 2 * P ^ 2 = 0)")
    T.append("    (h_d13 : X13 ^ 2 * (v ^ 2 - 1) * (Q ^ 2 - 1) - 3 * v ^ 2 * Q ^ 2 = 0)")
    T.append("    (h_d23 : X23 ^ 2 * (v ^ 2 - u ^ 2) * (Q ^ 2 - P ^ 2) - 3 * u ^ 2 * v ^ 2 * P ^ 2 * Q ^ 2 = 0)")
    T.append("    (h_lk1 : X23 ^ 5 * (v ^ 2 - u ^ 2) ^ 2 - u ^ 2 * X13 ^ 5 * (v ^ 2 - 1) ^ 2 * (1 + (mu3 : ℂ) * Q ^ 5 * v) + (mu3 : ℂ) * v ^ 3 * Q ^ 5 * X12 ^ 5 * (u ^ 2 - 1) ^ 2 - 9 * (bp : ℂ) * u ^ 2 * v ^ 5 * Q ^ 5 = 0)")
    T.append("    (h_row1 : 3 * u ^ 2 * v ^ 2 * th * (bp : ℂ) + th * ((mu2 : ℂ) * (u ^ 2 - 1) * v ^ 2 * X12 ^ 3 + (mu3 : ℂ) * (v ^ 2 - 1) * u ^ 2 * X13 ^ 3) - 3 * u ^ 2 * v ^ 2 = 0)")
    T.append("    (h_roww : th * ((mu3 : ℂ) * (v ^ 2 - u ^ 2) * X23 ^ 3 - (u ^ 2 - 1) * v ^ 2 * X12 ^ 3) - 3 * v ^ 2 + 3 * v ^ 2 * u ^ 3 * P ^ 3 * th * (bp : ℂ) = 0)")
    T.append("    (h_row2 : 3 * P ^ 2 * Q ^ 2 * (eta0 - th * (bp : ℂ) + 1) - th * ((mu2 : ℂ) * (P ^ 2 - 1) * Q ^ 2 * X12 ^ 3 + (mu3 : ℂ) * (Q ^ 2 - 1) * P ^ 2 * X13 ^ 3) = 0)")
    T.append("    (h_comy : P ^ 2 * Q ^ 2 * ((1 + (mu2 : ℂ) + (mu3 : ℂ)) * eta0 - (1 + (mu2 : ℂ) * u ^ 3 * P + (mu3 : ℂ) * v ^ 3 * Q) * th * (bp : ℂ)) + P ^ 2 * Q ^ 2 + (mu2 : ℂ) * Q ^ 2 + (mu3 : ℂ) * P ^ 2 = 0)")
    T.append("    (h_lock : (Real.sqrt 3 : ℂ) * th * (1 + (mu2 : ℂ) * u ^ 3 * P + (mu3 : ℂ) * v ^ 3 * Q) = (alpha ^ 3 - 1) * eta0)")
    T.append("    (hl3 : Complex.normSq l3 = 1) (hl3im : l3.im < 0) (hmu3 : 0 < mu3) (hbp : 0 < bp) (hr : 0 < r)")
    T.append("    (hr3 : r ^ 3 = (1 - l3.re) / (1 + l3.re))")
    T.append("    (hal2 : (r : ℂ) * alpha ^ 2 = (1 + (r : ℂ)) * (1 + (r : ℂ) * zeta)) (hzt3 : zeta ^ 3 = 1) (hQ0 : Q ≠ 0)")
    T.append("    (hm1 : %s ≤ mu2) (hm2 : mu2 ≤ %s) (hu : ‖u - %s‖ ≤ %s) (hY : ‖Q / P - toI %s‖ ≤ %s) : False := by" % (
        r_(MU2 - DEL), r_(MU2 + DEL), U, r_(d), cq, r_(d)))
    T.append("  have hm : |mu2 - %s| ≤ %s := abs_le.mpr ⟨by linarith, by linarith⟩" % (r_(MU2), r_(DEL)))
    T.append("  obtain ⟨hmu3b, hv, hs, hl3b, hA⟩ := front mu2 mu3 r u v l3 alpha zeta h_b1 h_b2 hl3 hl3im hmu3 hr hr3 hal2 hzt3 hm hu")
    T.append("  obtain ⟨hYb, hQ3q, hroots, hth⟩ := preQ mu2 mu3 bp u v P Q X12 X13 th h_cub h_row1 hQ0 hmu3 hm hu hmu3b hv hY")
    T.append("  rcases hroots with hq | hq | hq")
    T.append("  · obtain ⟨hPb, hX12, hQr, hK⟩ := refineQ mu2 mu3 bp u v P Q X12 X13 th eta0 alpha h_d12 h_d13 h_row1 h_row2 h_lock hQ0 hmu3 hm hu hmu3b hv hs hA hYb hq hth")
    T.append("    exact %s.Q1Top%s.q1 mu2 mu3 bp u v l3 P Q X12 X13 X23 th eta0 alpha h_b1 h_b2 h_cub h_d13 h_d23 h_lk1 h_row1 h_roww h_row2 h_comy h_lock" % (NB, TN))
    T.append("      hl3 hmu3 hbp hm hu hmu3b hv hs hl3b hA hPb hX12 hth hQr hK")
    T.append("  · exact omegaQ mu2 mu3 bp u v P Q X12 X13 th eta0 alpha wE wE_rel h_d12 h_d13 h_row1 h_row2 h_lock hQ0 hmu3 hm hu hmu3b hv hs hA hYb hq hth")
    T.append("  · exact omegaQ mu2 mu3 bp u v P Q X12 X13 th eta0 alpha (wE ^ 2) wE2_rel h_d12 h_d13 h_row1 h_row2 h_lock hQ0 hmu3 hm hu hmu3b hv hs hA hYb hq hth\n")
    return "\n".join(T)


def main():
    I = gth.compute()
    QN = I["QN"]
    assert QN is not None
    L = ["import %s.Top%s\n" % (MB, TN), HDR,
         "/-! %s.ChQ%s (eqMass1, 2026-12-14; generated by py_q/gen_qbq_chq_v1.py, ball t = %s, d = 2^-%d, mu2 window %s d, theta = %d deg):\n"
         "the NSRegQOne chain in the ZoomQh form |Q/P - c| <= d: preQ (Y = P/Q, G, |Q^3 - 1| <= g/(1 - g), roots), refineQ (Q ~ 1: Q pinned to\n"
         "v through the thin bound, then the hypotheses of %s.Q1Top%s.q1), omegaQ (Q ~ w, w^2), chainQ. -/\n" % (MB, TN, T0, DEXP, DRAT, THETA, NB, TN),
         "namespace %s.Q1ChQ%s\n\nopen EqMass.Kit EqMass.Kit2 EqMass.Kit3 EqMass.Q1Kit EqMass.Q1P EqMass.Q1C EqMass.Q1C2 EqMass.Q1C3 EqMass.Q1C4 "
         "EqMass.Q1C5 EqMass.Q1C6 EqMass.Q1C7 %s.Q1D %s.Q1Fr EqMass.Q1Cv EqMass.Q1CB EqMass.Q1B\n\nnoncomputable section\n" % (NB, TN, NB, NB)]
    L.append(emit_preQ(I, QN))
    L.append(emit_refineQ(I, QN))
    L.append(emit_omega_killQ(QN))
    L.append(emit_omegaQ(I, QN))
    L.append(emit_chainQ(I, QN))
    L.append("end\n\nend %s.Q1ChQ%s\n\n#print axioms %s.Q1ChQ%s.chainQ\n" % (NB, TN, NB, TN))
    open(QBM.mod_path(BALL, "ChQ%s" % TN), "w").write("\n".join(L).replace("generated by py_q/", "generated by %s/" % BALL["PYDIR"]))
    json.dump({k: str(v) for k, v in QN.items() if isinstance(v, Fr)}, open(BALL["RDIR"] + "/chq_%s.json" % TN, "w"), indent=0)
    print("wrote %s.ChQ%s" % (MB, TN))


if __name__ == "__main__":
    main()
    print("done")
