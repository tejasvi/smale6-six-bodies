import EqMass.Q1KitV1

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

/-! EqMass.Q1ChainKitV1 (eqMass1, 2026-12-13): generic lemmas for the NSRegQOne a-priori chain.
* `inv_near` (1/z near 1/c), `cube_real_near` (real cube roots), `sq_le_sq_abs`;
* `alpha3_lower_Q1`: on the lock side r ~ 25/16, `|alpha^3 - 1| >= m3 - 1` from `|alpha|^4 r^2 = (1 + r)^2 (1 - r + r^2)`
  (zeta != 1) or `|alpha| >= 2` (zeta = 1);
* `thin_identity`: P^2 Q^2 row1 + u^2 v^2 row2 with the lock gives
  mu3 u^2 P^2 (v^2 - Q^2) X13^3 = -3 sqrt3 u^2 v^2 P^2 Q^2 BH / (alpha^3 - 1) - mu2 v^2 Q^2 (u^2 - P^2) X12^3.
Standard axioms only. -/

namespace EqMass.Q1C

open EqMass.Kit EqMass.Kit2 EqMass.Kit3 EqMass.Q1Kit

noncomputable section

theorem inv_near (z c : ℂ) (d cn : ℝ) (hcn : 0 < cn) (hc : cn ≤ ‖c‖) (hd : d < cn) (h : ‖z - c‖ ≤ d) :
    ‖1 / z - 1 / c‖ ≤ d / (cn * (cn - d)) := by
  have hz : cn - d ≤ ‖z‖ := by
    have h1 : ‖c‖ ≤ ‖z‖ + ‖c - z‖ := by
      calc ‖c‖ = ‖z + (c - z)‖ := by congr 1; ring
        _ ≤ ‖z‖ + ‖c - z‖ := norm_add_le _ _
    rw [norm_sub_rev] at h1
    linarith
  have hd0 : 0 ≤ d := le_trans (norm_nonneg _) h
  have hzp : 0 < ‖z‖ := by linarith
  have hcp : 0 < ‖c‖ := by linarith
  have hz0 : z ≠ 0 := norm_pos_iff.mp hzp
  have hc0 : c ≠ 0 := norm_pos_iff.mp hcp
  have e : 1 / z - 1 / c = (c - z) / (z * c) := by
    rw [div_sub_div _ _ hz0 hc0]; ring
  rw [e, norm_div, norm_mul, norm_sub_rev]
  have hpos : 0 < cn * (cn - d) := mul_pos hcn (by linarith)
  have hden : cn * (cn - d) ≤ ‖z‖ * ‖c‖ := by
    calc cn * (cn - d) = (cn - d) * cn := by ring
      _ ≤ ‖z‖ * ‖c‖ := mul_le_mul hz hc hcn.le hzp.le
  rw [div_le_div_iff₀ (mul_pos hzp hcp) hpos]
  calc ‖z - c‖ * (cn * (cn - d)) ≤ d * (cn * (cn - d)) := mul_le_mul_of_nonneg_right h hpos.le
    _ ≤ d * (‖z‖ * ‖c‖) := mul_le_mul_of_nonneg_left hden hd0

theorem cube_real_near (x X ε : ℝ) (hx : 0 < x) (hX : 0 < X) (h : |x ^ 3 - X ^ 3| ≤ ε) : |x - X| ≤ ε / X ^ 2 := by
  have hf : x ^ 3 - X ^ 3 = (x - X) * (x ^ 2 + x * X + X ^ 2) := by ring
  have hpos : X ^ 2 ≤ x ^ 2 + x * X + X ^ 2 := by nlinarith
  have hp2 : 0 < x ^ 2 + x * X + X ^ 2 := by positivity
  rw [hf, abs_mul, abs_of_pos hp2] at h
  rw [le_div_iff₀ (by positivity)]
  calc |x - X| * X ^ 2 ≤ |x - X| * (x ^ 2 + x * X + X ^ 2) := mul_le_mul_of_nonneg_left hpos (abs_nonneg _)
    _ ≤ ε := h

/-- `|alpha^3 - 1| ≥ m3 - 1` on the lock side `r ~ 25/16` -/
theorem alpha3_lower_Q1 (alpha zeta : ℂ) (r Wlo m3 : ℝ) (hr : 0 < r)
    (hal2 : (r : ℂ) * alpha ^ 2 = (1 + (r : ℂ)) * (1 + (r : ℂ) * zeta)) (hzt3 : zeta ^ 3 = 1)
    (hW : Wlo * r ^ 2 ≤ (1 + r) ^ 2 * (1 - r + r ^ 2)) (hWlo : 0 ≤ Wlo) (hm3 : 0 ≤ m3) (hm34 : m3 ^ 4 ≤ Wlo ^ 3)
    (hm8 : m3 ≤ 8) : m3 - 1 ≤ ‖alpha ^ 3 - 1‖ := by
  have hnorm : r * ‖alpha‖ ^ 2 = (1 + r) * ‖1 + (r : ℂ) * zeta‖ := by
    have h := congrArg norm hal2
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at h
    have h1r : ‖1 + (r : ℂ)‖ = 1 + r := by
      rw [show (1 : ℂ) + (r : ℂ) = ((1 + r : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
    rw [h1r] at h
    exact h
  have h3 : ‖alpha ^ 3‖ - 1 ≤ ‖alpha ^ 3 - 1‖ := by
    have := norm_sub_norm_le (alpha ^ 3) 1
    rw [norm_one] at this
    exact this
  have hfac : (zeta - 1) * (zeta ^ 2 + zeta + 1) = 0 := by linear_combination hzt3
  rcases mul_eq_zero.mp hfac with h1 | h1
  · -- zeta = 1: |alpha|^2 = (1 + r)^2 / r >= 4
    have hz1 : zeta = 1 := by linear_combination h1
    rw [hz1, mul_one] at hnorm
    have h1r : ‖1 + (r : ℂ)‖ = 1 + r := by
      rw [show (1 : ℂ) + (r : ℂ) = ((1 + r : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
    rw [h1r] at hnorm
    have ha4 : 4 ≤ ‖alpha‖ ^ 2 := by
      have : 4 * r ≤ r * ‖alpha‖ ^ 2 := by rw [hnorm]; nlinarith [sq_nonneg (r - 1)]
      nlinarith
    have ha2 : 2 ≤ ‖alpha‖ := by nlinarith [norm_nonneg alpha]
    have ha8 : 8 ≤ ‖alpha ^ 3‖ := by
      rw [norm_pow]
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ ‖alpha‖ ^ 3 := pow_le_pow_left₀ (by norm_num) ha2 3
    linarith
  · -- zeta^2 + zeta + 1 = 0: |1 + r zeta|^2 = 1 - r + r^2
    obtain ⟨hre, him⟩ := w_parts h1
    have hns : ‖1 + (r : ℂ) * zeta‖ ^ 2 = 1 - r + r ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, hre]
      nlinarith [him]
    have h4 : r ^ 2 * ‖alpha‖ ^ 4 = (1 + r) ^ 2 * (1 - r + r ^ 2) := by
      calc r ^ 2 * ‖alpha‖ ^ 4 = (r * ‖alpha‖ ^ 2) ^ 2 := by ring
        _ = ((1 + r) * ‖1 + (r : ℂ) * zeta‖) ^ 2 := by rw [hnorm]
        _ = (1 + r) ^ 2 * ‖1 + (r : ℂ) * zeta‖ ^ 2 := by ring
        _ = (1 + r) ^ 2 * (1 - r + r ^ 2) := by rw [hns]
    have hW' : Wlo ≤ ‖alpha‖ ^ 4 := by
      have hr2 : 0 < r ^ 2 := by positivity
      have : Wlo * r ^ 2 ≤ ‖alpha‖ ^ 4 * r ^ 2 := by nlinarith
      exact le_of_mul_le_mul_right this hr2
    have h12 : m3 ^ 4 ≤ (‖alpha‖ ^ 3) ^ 4 := by
      calc m3 ^ 4 ≤ Wlo ^ 3 := hm34
        _ ≤ (‖alpha‖ ^ 4) ^ 3 := pow_le_pow_left₀ hWlo hW' 3
        _ = (‖alpha‖ ^ 3) ^ 4 := by ring
    have ha3 : m3 ≤ ‖alpha‖ ^ 3 := by
      have hnn : 0 ≤ ‖alpha‖ ^ 3 := by positivity
      exact le_of_pow_le_pow_left₀ (by norm_num) hnn h12
    rw [norm_pow] at h3
    linarith

theorem thin_identity (mu2 mu3 bp : ℝ) (u v P Q X12 X13 th eta0 alpha : ℂ)
    (h_row1 : 3 * u ^ 2 * v ^ 2 * th * (bp : ℂ) + th * ((mu2 : ℂ) * (u ^ 2 - 1) * v ^ 2 * X12 ^ 3 + (mu3 : ℂ) * (v ^ 2 - 1) * u ^ 2 * X13 ^ 3) - 3 * u ^ 2 * v ^ 2 = 0)
    (h_row2 : 3 * P ^ 2 * Q ^ 2 * (eta0 - th * (bp : ℂ) + 1) - th * ((mu2 : ℂ) * (P ^ 2 - 1) * Q ^ 2 * X12 ^ 3 + (mu3 : ℂ) * (Q ^ 2 - 1) * P ^ 2 * X13 ^ 3) = 0)
    (h_lock : (Real.sqrt 3 : ℂ) * th * (1 + (mu2 : ℂ) * u ^ 3 * P + (mu3 : ℂ) * v ^ 3 * Q) = (alpha ^ 3 - 1) * eta0)
    (hA : alpha ^ 3 - 1 ≠ 0) (hth : th ≠ 0) :
    (mu3 : ℂ) * u ^ 2 * P ^ 2 * (v ^ 2 - Q ^ 2) * X13 ^ 3
      = -(3 * (Real.sqrt 3 : ℂ) * u ^ 2 * v ^ 2 * P ^ 2 * Q ^ 2 * (1 + (mu2 : ℂ) * u ^ 3 * P + (mu3 : ℂ) * v ^ 3 * Q) / (alpha ^ 3 - 1))
        - (mu2 : ℂ) * v ^ 2 * Q ^ 2 * (u ^ 2 - P ^ 2) * X12 ^ 3 := by
  have h1 : th * ((mu3 : ℂ) * u ^ 2 * P ^ 2 * (v ^ 2 - Q ^ 2) * X13 ^ 3 + (mu2 : ℂ) * v ^ 2 * Q ^ 2 * (u ^ 2 - P ^ 2) * X12 ^ 3)
      = -3 * u ^ 2 * v ^ 2 * P ^ 2 * Q ^ 2 * eta0 := by
    linear_combination (P ^ 2 * Q ^ 2) * h_row1 + (u ^ 2 * v ^ 2) * h_row2
  have h2 : eta0 = (Real.sqrt 3 : ℂ) * th * (1 + (mu2 : ℂ) * u ^ 3 * P + (mu3 : ℂ) * v ^ 3 * Q) / (alpha ^ 3 - 1) := by
    field_simp
    linear_combination -h_lock
  rw [h2] at h1
  have h3 : th * ((mu3 : ℂ) * u ^ 2 * P ^ 2 * (v ^ 2 - Q ^ 2) * X13 ^ 3 + (mu2 : ℂ) * v ^ 2 * Q ^ 2 * (u ^ 2 - P ^ 2) * X12 ^ 3
      + 3 * (Real.sqrt 3 : ℂ) * u ^ 2 * v ^ 2 * P ^ 2 * Q ^ 2 * (1 + (mu2 : ℂ) * u ^ 3 * P + (mu3 : ℂ) * v ^ 3 * Q) / (alpha ^ 3 - 1)) = 0 := by
    have e : th * ((mu3 : ℂ) * u ^ 2 * P ^ 2 * (v ^ 2 - Q ^ 2) * X13 ^ 3 + (mu2 : ℂ) * v ^ 2 * Q ^ 2 * (u ^ 2 - P ^ 2) * X12 ^ 3
        + 3 * (Real.sqrt 3 : ℂ) * u ^ 2 * v ^ 2 * P ^ 2 * Q ^ 2 * (1 + (mu2 : ℂ) * u ^ 3 * P + (mu3 : ℂ) * v ^ 3 * Q) / (alpha ^ 3 - 1))
        = th * ((mu3 : ℂ) * u ^ 2 * P ^ 2 * (v ^ 2 - Q ^ 2) * X13 ^ 3 + (mu2 : ℂ) * v ^ 2 * Q ^ 2 * (u ^ 2 - P ^ 2) * X12 ^ 3)
          + th * (3 * (Real.sqrt 3 : ℂ) * u ^ 2 * v ^ 2 * P ^ 2 * Q ^ 2 * (1 + (mu2 : ℂ) * u ^ 3 * P + (mu3 : ℂ) * v ^ 3 * Q) / (alpha ^ 3 - 1)) := by
      ring
    rw [e, h1]
    field_simp
    ring
  rcases mul_eq_zero.mp h3 with h | h
  · exact absurd h hth
  · linear_combination h

end

end EqMass.Q1C
