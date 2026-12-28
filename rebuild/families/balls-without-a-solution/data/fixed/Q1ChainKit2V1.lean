import EqMass.Q1ChainKitV1
import EqMass.Q1PolyV1

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

/-! EqMass.Q1ChainKit2V1 (eqMass1, 2026-12-13): more generic lemmas for the NSRegQOne a-priori chain.
* `cube_real_near_lo` (real cube roots with a lower bound), `r_range` (r from Re l3 through r^3 = (1 - x)/(1 + x)), `W_lower`;
* `blowup_exists` (tau = |1/X13|, yhat = (1/X13)/tau, a = (v^2 - 1) X13, bhat = bp tau^3, theta1 = (1 - th bp)/tau, eta = eta0/tau^3);
* `tau_sq` (tau^2 = |v^2 - 1| |Q^2 - 1| / (3 |v|^2 |Q|^2) from d13), `q_lower` (thin set lower bound of |Q^2 - 1|),
  `a_sq` (a^2 (Q^2 - 1) = 3 v^2 Q^2 (v^2 - 1));
* `L_split` (bhat yhat^3 = K0 + (tau yhat)^3 R' from the blown-up L row), `R1_solve` (theta1 D1 = N1 from R1).
Standard axioms only. -/

namespace EqMass.Q1C2

open EqMass.Kit EqMass.Kit2 EqMass.Kit3 EqMass.Q1Kit EqMass.Q1P EqMass.Q1C

noncomputable section

/-- every `gL[j]` has modulus at most `mL[j]` -/
def modCheck (gL : List QI) (mL : List ℚ) : Bool :=
  (List.range gL.length).all (fun j =>
    decide (0 ≤ mL.getD j 0) && decide ((gL.getD j QI.zero).re * (gL.getD j QI.zero).re
      + (gL.getD j QI.zero).im * (gL.getD j QI.zero).im ≤ mL.getD j 0 * mL.getD j 0))

theorem modCheck_spec (gL : List QI) (mL : List ℚ) (h : modCheck gL mL = true) (j : ℕ) (hj : j < gL.length) :
    ‖toI (gL.getD j QI.zero)‖ ≤ ((mL.getD j 0 : ℚ) : ℝ) := by
  unfold modCheck at h
  rw [List.all_eq_true] at h
  have h1 := h j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨hm0, hle⟩ := h1
  have hm0' : (0 : ℝ) ≤ ((mL.getD j 0 : ℚ) : ℝ) := by exact_mod_cast hm0
  have hle' : ((gL.getD j QI.zero).re : ℝ) * ((gL.getD j QI.zero).re : ℝ) + ((gL.getD j QI.zero).im : ℝ) * ((gL.getD j QI.zero).im : ℝ)
      ≤ ((mL.getD j 0 : ℚ) : ℝ) * ((mL.getD j 0 : ℚ) : ℝ) := by exact_mod_cast hle
  rw [Complex.norm_def, Complex.normSq_apply, toI_re, toI_im]
  calc Real.sqrt _ ≤ Real.sqrt (((mL.getD j 0 : ℚ) : ℝ) * ((mL.getD j 0 : ℚ) : ℝ)) := Real.sqrt_le_sqrt hle'
    _ = ((mL.getD j 0 : ℚ) : ℝ) := Real.sqrt_mul_self hm0'

theorem toI_real (c : ℚ) : toI ⟨c, 0⟩ = ((c : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [toI]

theorem norm_real_sub_toI (x : ℝ) (c : ℚ) : ‖(x : ℂ) - toI ⟨c, 0⟩‖ = |x - (c : ℝ)| := by
  rw [toI_real, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- `X ≤ B / c ^ 2` from `X * Y ^ 2 ≤ B`, `c ≤ Y`, `0 < c` -/
theorem div_sq_bound (X Y B c : ℝ) (hc : 0 < c) (hY : c ≤ Y) (hX : 0 ≤ X) (h : X * Y ^ 2 ≤ B) : X ≤ B / c ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  have h2 : c ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ hc.le hY 2
  calc X * c ^ 2 ≤ X * Y ^ 2 := mul_le_mul_of_nonneg_left h2 hX
    _ ≤ B := h

/-- `X ≤ B / c` from `X * Y ≤ B`, `c ≤ Y`, `0 < c` -/
theorem div_bound (X Y B c : ℝ) (hc : 0 < c) (hY : c ≤ Y) (hX : 0 ≤ X) (h : X * Y ≤ B) : X ≤ B / c := by
  rw [le_div_iff₀ hc]
  calc X * c ≤ X * Y := mul_le_mul_of_nonneg_left hY hX
    _ ≤ B := h

theorem cube_real_near_lo (x X xlo ε : ℝ) (hxlo : 0 ≤ xlo) (hx : xlo ≤ x) (hX : 0 < X) (h : |x ^ 3 - X ^ 3| ≤ ε) :
    |x - X| ≤ ε / (xlo ^ 2 + xlo * X + X ^ 2) := by
  have hf : x ^ 3 - X ^ 3 = (x - X) * (x ^ 2 + x * X + X ^ 2) := by ring
  have hpos : xlo ^ 2 + xlo * X + X ^ 2 ≤ x ^ 2 + x * X + X ^ 2 := by nlinarith
  have hp0 : 0 < xlo ^ 2 + xlo * X + X ^ 2 := by positivity
  have hp2 : 0 < x ^ 2 + x * X + X ^ 2 := by nlinarith
  rw [hf, abs_mul, abs_of_pos hp2] at h
  rw [le_div_iff₀ hp0]
  calc |x - X| * (xlo ^ 2 + xlo * X + X ^ 2) ≤ |x - X| * (x ^ 2 + x * X + X ^ 2) := mul_le_mul_of_nonneg_left hpos (abs_nonneg _)
    _ ≤ ε := h

/-- r from Re l3: r^3 = (1 - x)/(1 + x) decreasing in x -/
theorem r_range (x r xlo xhi rlo rhi : ℝ) (hx1 : xlo ≤ x) (hx2 : x ≤ xhi) (hlo : -1 < xlo) (hhi : xhi < 1) (hr : 0 < r)
    (hr3 : r ^ 3 = (1 - x) / (1 + x)) (hrlo : 0 ≤ rlo) (hrlo3 : rlo ^ 3 ≤ (1 - xhi) / (1 + xhi)) (hrhi : 0 ≤ rhi)
    (hrhi3 : (1 - xlo) / (1 + xlo) ≤ rhi ^ 3) : rlo ≤ r ∧ r ≤ rhi := by
  have h1x : 0 < 1 + x := by linarith
  have h1lo : 0 < 1 + xlo := by linarith
  have h1hi : 0 < 1 + xhi := by linarith
  have hd1 : (1 - xhi) / (1 + xhi) ≤ (1 - x) / (1 + x) := by
    rw [div_le_div_iff₀ h1hi h1x]; nlinarith
  have hd2 : (1 - x) / (1 + x) ≤ (1 - xlo) / (1 + xlo) := by
    rw [div_le_div_iff₀ h1x h1lo]; nlinarith
  constructor
  · exact le_of_cube_le hr.le (by rw [hr3]; linarith)
  · exact le_of_cube_le hrhi (by rw [← hr3] at hd2; linarith)

theorem W_lower (r rlo rhi Wlo : ℝ) (h1 : rlo ≤ r) (h2 : r ≤ rhi) (hrlo : 0 ≤ rlo) (hW0 : 0 ≤ Wlo)
    (hW : Wlo * rhi ^ 2 ≤ 1 + rlo + rlo ^ 3 + rlo ^ 4) : Wlo * r ^ 2 ≤ (1 + r) ^ 2 * (1 - r + r ^ 2) := by
  have e : (1 + r) ^ 2 * (1 - r + r ^ 2) = 1 + r + r ^ 3 + r ^ 4 := by ring
  rw [e]
  have hr0 : 0 ≤ r := le_trans hrlo h1
  have a1 : rlo ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ hrlo h1 3
  have a2 : rlo ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ hrlo h1 4
  have a3 : r ^ 2 ≤ rhi ^ 2 := pow_le_pow_left₀ hr0 h2 2
  have a4 : Wlo * r ^ 2 ≤ Wlo * rhi ^ 2 := mul_le_mul_of_nonneg_left a3 hW0
  linarith

/-- the blow-up variables -/
theorem blowup_exists (bp : ℝ) (hbp : 0 < bp) (v X13 th eta0 : ℂ) (hX : X13 ≠ 0) :
    ∃ (tau bh : ℝ) (yh a th1 eta : ℂ), 0 < tau ∧ tau * ‖X13‖ = 1 ∧ Complex.normSq yh = 1 ∧ 0 < bh ∧
      th * (bp : ℂ) - (1 - (tau : ℂ) * th1) = 0 ∧ a - (v ^ 2 - 1) * X13 = 0 ∧ (bh : ℂ) - (bp : ℂ) * (tau : ℂ) ^ 3 = 0 ∧
      eta0 - (tau : ℂ) ^ 3 * eta = 0 ∧ X13 * (tau : ℂ) * yh - 1 = 0 := by
  have hn : 0 < ‖X13‖ := norm_pos_iff.mpr hX
  set tau : ℝ := 1 / ‖X13‖ with htau
  have htp : 0 < tau := by positivity
  have htc : (tau : ℂ) ≠ 0 := by exact_mod_cast htp.ne'
  refine ⟨tau, bp * tau ^ 3, (1 / X13) / (tau : ℂ), (v ^ 2 - 1) * X13, (1 - th * (bp : ℂ)) / (tau : ℂ), eta0 / (tau : ℂ) ^ 3,
    htp, ?_, ?_, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · rw [htau]; field_simp
  · rw [Complex.normSq_eq_norm_sq, norm_div, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htp, htau]
    field_simp
  · field_simp; ring
  · ring
  · push_cast; ring
  · rw [mul_comm ((tau : ℂ) ^ 3), div_mul_cancel₀ eta0 (pow_ne_zero 3 htc), sub_self]
  · rw [show X13 * (tau : ℂ) * (1 / X13 / (tau : ℂ)) = (X13 * (1 / X13)) * ((tau : ℂ) / (tau : ℂ)) by ring,
      mul_one_div_cancel hX, div_self htc]
    ring

theorem tau_sq (v Q X13 : ℂ) (tau : ℝ) (htau : tau * ‖X13‖ = 1) (htp : 0 < tau)
    (h_d13 : X13 ^ 2 * (v ^ 2 - 1) * (Q ^ 2 - 1) - 3 * v ^ 2 * Q ^ 2 = 0) :
    tau ^ 2 * (3 * ‖v‖ ^ 2 * ‖Q‖ ^ 2) = ‖v ^ 2 - 1‖ * ‖Q ^ 2 - 1‖ := by
  have h := congrArg norm (show X13 ^ 2 * ((v ^ 2 - 1) * (Q ^ 2 - 1)) = 3 * v ^ 2 * Q ^ 2 by linear_combination h_d13)
  simp only [norm_mul, norm_pow] at h
  have h3 : ‖(3 : ℂ)‖ = 3 := by simp
  rw [h3] at h
  have e : tau ^ 2 * ‖X13‖ ^ 2 = 1 := by rw [← mul_pow, htau]; norm_num
  calc tau ^ 2 * (3 * ‖v‖ ^ 2 * ‖Q‖ ^ 2) = tau ^ 2 * (‖X13‖ ^ 2 * (‖v ^ 2 - 1‖ * ‖Q ^ 2 - 1‖)) := by rw [h]
    _ = (tau ^ 2 * ‖X13‖ ^ 2) * (‖v ^ 2 - 1‖ * ‖Q ^ 2 - 1‖) := by ring
    _ = ‖v ^ 2 - 1‖ * ‖Q ^ 2 - 1‖ := by rw [e, one_mul]

/-- thin set: |Q^2 - 1| >= c tau when |s| |q| >= 3 m^2 tau^2, |s| <= |q| + K tau^3 and (c + K tau^2) c <= 3 m^2 -/
theorem q_lower (s q tau K m c : ℝ) (hs0 : 0 ≤ s) (hq0 : 0 ≤ q) (htau : 0 < tau) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hprod : 3 * m ^ 2 * tau ^ 2 ≤ s * q) (hsq : s ≤ q + K * tau ^ 3) (hcK : (c + K * tau ^ 2) * c ≤ 3 * m ^ 2) :
    c * tau ≤ q := by
  by_contra hlt
  push_neg at hlt
  have h1 : s * q ≤ (q + K * tau ^ 3) * q := mul_le_mul_of_nonneg_right hsq hq0
  have h2 : (q + K * tau ^ 3) * q < (c * tau + K * tau ^ 3) * (c * tau) := by
    have hq' : q < c * tau := hlt
    have := mul_lt_mul'' (by linarith : q + K * tau ^ 3 < c * tau + K * tau ^ 3) hq' (by positivity) hq0
    linarith
  have h3 : (c * tau + K * tau ^ 3) * (c * tau) = (c + K * tau ^ 2) * c * tau ^ 2 := by ring
  have h4 : (c + K * tau ^ 2) * c * tau ^ 2 ≤ 3 * m ^ 2 * tau ^ 2 := mul_le_mul_of_nonneg_right hcK (by positivity)
  linarith

theorem a_sq (v Q X13 a : ℂ) (R_a : a - (v ^ 2 - 1) * X13 = 0)
    (h_d13 : X13 ^ 2 * (v ^ 2 - 1) * (Q ^ 2 - 1) - 3 * v ^ 2 * Q ^ 2 = 0) :
    a ^ 2 * (Q ^ 2 - 1) = 3 * v ^ 2 * Q ^ 2 * (v ^ 2 - 1) := by
  have ha : a = (v ^ 2 - 1) * X13 := by linear_combination R_a
  rw [ha]
  linear_combination (v ^ 2 - 1) * h_d13

/-- the blown-up L row: 9 bhat yhat^3 u^2 v^5 Q^5 = -u^2 a^2 (1 + mu3 Q^5 v) + (tau yhat)^3 RL -/
theorem L_split (x : Pt) (p : Par) (h : rL x p = 0) :
    9 * (x.bh : ℂ) * x.yh ^ 3 * x.u ^ 2 * x.v ^ 5 * x.Q ^ 5 = -x.u ^ 2 * x.a ^ 2 * (1 + (x.mu3 : ℂ) * x.Q ^ 5 * x.v)
      + ((x.tau : ℂ) * x.yh) ^ 3 * (p.X23 ^ 5 * (x.v ^ 2 - x.u ^ 2) ^ 2 + (x.mu3 : ℂ) * x.v ^ 3 * x.Q ^ 5 * p.X12 ^ 5 * (x.u ^ 2 - 1) ^ 2) := by
  simp only [rL] at h
  linear_combination -h

/-- the blown-up R1 row solved for theta1 -/
theorem R1_solve (x : Pt) (p : Par) (h : rR1 x p = 0) :
    x.th1 * (3 * x.u ^ 2 * x.v ^ 2 * (x.bh : ℂ) * x.yh ^ 2 + (x.tau : ℂ) * (x.mu3 : ℂ) * x.u ^ 2 * x.a
        + (x.tau : ℂ) ^ 3 * (p.mu2 : ℂ) * (x.u ^ 2 - 1) * x.v ^ 2 * p.X12 ^ 3 * x.yh ^ 2)
      = (x.mu3 : ℂ) * x.u ^ 2 * x.a + (x.tau : ℂ) ^ 2 * (p.mu2 : ℂ) * (x.u ^ 2 - 1) * x.v ^ 2 * p.X12 ^ 3 * x.yh ^ 2 := by
  simp only [rR1] at h
  linear_combination -h

end

end EqMass.Q1C2
