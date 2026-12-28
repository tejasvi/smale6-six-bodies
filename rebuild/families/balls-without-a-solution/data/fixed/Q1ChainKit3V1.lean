import EqMass.Q1ChainKit2V1

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

/-! EqMass.Q1ChainKit3V1 (eqMass1, 2026-12-13): helpers for the per-theta NSRegQOne chain.
* `wE = -1/2 + (sqrt3/2) i`, `wE_rel`, `norm_one_sub_sq_root` (|1 - t^2| = sqrt3 for t = wE, wE^2);
* `modLowerCheck` / `modLowerCheck_spec` (|toI g| >= m), `norm_ge_of_sub`, `inv_toI`, `quotient_near`;
* `sqrt3_lo`, `sqrt3_hi`.
Standard axioms only. -/

namespace EqMass.Q1C3

open EqMass.Kit EqMass.Kit2 EqMass.Kit3 EqMass.Q1Kit EqMass.Q1P EqMass.Q1C EqMass.Q1C2

noncomputable section

def wE : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

theorem sqrt3_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)

theorem sqrt3_lo : (1732050807 / 1000000000 : ℝ) ≤ Real.sqrt 3 := by
  rw [show (1732050807 / 1000000000 : ℝ) = Real.sqrt ((1732050807 / 1000000000 : ℝ) ^ 2) by
    rw [Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt (by norm_num)

theorem sqrt3_hi : Real.sqrt 3 ≤ (1732050808 / 1000000000 : ℝ) := by
  rw [show (1732050808 / 1000000000 : ℝ) = Real.sqrt ((1732050808 / 1000000000 : ℝ) ^ 2) by
    rw [Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt (by norm_num)

theorem wE_rel : wE ^ 2 + wE + 1 = 0 := by
  have h := sqrt3_sq
  apply Complex.ext <;> simp [wE, sq, Complex.mul_re, Complex.mul_im] <;> nlinarith [h]

theorem wE2_rel : (wE ^ 2) ^ 2 + wE ^ 2 + 1 = 0 := by
  have h := wE_rel
  linear_combination (wE ^ 2 - wE + 1) * h

theorem norm_one_sub_root (t : ℂ) (ht : t ^ 2 + t + 1 = 0) : ‖1 - t‖ = Real.sqrt 3 := by
  rw [Complex.norm_def, normSq_one_sub_w ht]

/-- |1 - t^2| = sqrt3 for a primitive cube root t (t^2 is again one) -/
theorem norm_one_sub_sq_root (t : ℂ) (ht : t ^ 2 + t + 1 = 0) : ‖1 - t ^ 2‖ = Real.sqrt 3 := by
  apply norm_one_sub_root
  linear_combination (t ^ 2 - t + 1) * ht

theorem norm_root (t : ℂ) (ht : t ^ 2 + t + 1 = 0) : ‖t‖ = 1 := norm_w ht

/-- every `gL[j]` has modulus at least `mL[j] ≥ 0` -/
def modLowerCheck (gL : List QI) (mL : List ℚ) : Bool :=
  (List.range gL.length).all (fun j =>
    decide (0 ≤ mL.getD j 0) && decide (mL.getD j 0 * mL.getD j 0 ≤ (gL.getD j QI.zero).re * (gL.getD j QI.zero).re
      + (gL.getD j QI.zero).im * (gL.getD j QI.zero).im))

theorem modLower_one (g : QI) (m : ℚ) (hm : 0 ≤ m) (h : m * m ≤ g.re * g.re + g.im * g.im) : (m : ℝ) ≤ ‖toI g‖ := by
  have hm' : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h' : (m : ℝ) * (m : ℝ) ≤ (g.re : ℝ) * (g.re : ℝ) + (g.im : ℝ) * (g.im : ℝ) := by exact_mod_cast h
  rw [Complex.norm_def, Complex.normSq_apply, toI_re, toI_im]
  calc (m : ℝ) = Real.sqrt ((m : ℝ) * (m : ℝ)) := (Real.sqrt_mul_self hm').symm
    _ ≤ Real.sqrt _ := Real.sqrt_le_sqrt h'

theorem modUpper_one (g : QI) (m : ℚ) (hm : 0 ≤ m) (h : g.re * g.re + g.im * g.im ≤ m * m) : ‖toI g‖ ≤ (m : ℝ) := by
  have hm' : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h' : (g.re : ℝ) * (g.re : ℝ) + (g.im : ℝ) * (g.im : ℝ) ≤ (m : ℝ) * (m : ℝ) := by exact_mod_cast h
  rw [Complex.norm_def, Complex.normSq_apply, toI_re, toI_im]
  calc Real.sqrt _ ≤ Real.sqrt ((m : ℝ) * (m : ℝ)) := Real.sqrt_le_sqrt h'
    _ = (m : ℝ) := Real.sqrt_mul_self hm'

theorem norm_ge_of_sub (F c : ℂ) (B m : ℝ) (h1 : ‖F - c‖ ≤ B) (h2 : m ≤ ‖c‖) : m - B ≤ ‖F‖ := by
  have := norm_sub_norm_le c F
  rw [norm_sub_rev] at this
  linarith

theorem norm_le_of_sub (F c : ℂ) (B M : ℝ) (h1 : ‖F - c‖ ≤ B) (h2 : ‖c‖ ≤ M) : ‖F‖ ≤ M + B := by
  have := norm_le_add_of_sub F c M B h1 h2
  linarith

theorem inv_toI (c ci : QI) (h : QI.mul c ci = QI.one) : 1 / toI c = toI ci := by
  have h2 : toI c * toI ci = 1 := by rw [← toI_mul, h, toI_one]
  exact (eq_one_div_of_mul_eq_one_right h2).symm

theorem quotient_near (N D Nc Dc : ℂ) (eN eD : ℝ) (hN : ‖N - Nc‖ ≤ eN) (hD : ‖D - Dc‖ ≤ eD) (hDc : eD < ‖Dc‖) :
    ‖N / D - Nc / Dc‖ ≤ (eN * ‖Dc‖ + ‖Nc‖ * eD) / ((‖Dc‖ - eD) * ‖Dc‖) := by
  have hDl : ‖Dc‖ - eD ≤ ‖D‖ := by
    have := norm_sub_norm_le Dc D
    rw [norm_sub_rev] at this
    linarith
  have hDp : 0 < ‖D‖ := by linarith [norm_nonneg (D - Dc)]
  have hDcp : 0 < ‖Dc‖ := by linarith [norm_nonneg (D - Dc)]
  have hD0 : D ≠ 0 := norm_pos_iff.mp hDp
  have hDc0 : Dc ≠ 0 := norm_pos_iff.mp hDcp
  have heN : 0 ≤ eN := le_trans (norm_nonneg _) hN
  have heD : 0 ≤ eD := le_trans (norm_nonneg _) hD
  have e : N / D - Nc / Dc = ((N - Nc) * Dc - Nc * (D - Dc)) / (D * Dc) := by
    field_simp; ring
  rw [e, norm_div, norm_mul]
  have hnum : ‖(N - Nc) * Dc - Nc * (D - Dc)‖ ≤ eN * ‖Dc‖ + ‖Nc‖ * eD := by
    calc ‖(N - Nc) * Dc - Nc * (D - Dc)‖ ≤ ‖(N - Nc) * Dc‖ + ‖Nc * (D - Dc)‖ := norm_sub_le _ _
      _ = ‖N - Nc‖ * ‖Dc‖ + ‖Nc‖ * ‖D - Dc‖ := by rw [norm_mul, norm_mul]
      _ ≤ eN * ‖Dc‖ + ‖Nc‖ * eD := add_le_add (mul_le_mul_of_nonneg_right hN (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hD (norm_nonneg _))
  have hden : (‖Dc‖ - eD) * ‖Dc‖ ≤ ‖D‖ * ‖Dc‖ := mul_le_mul_of_nonneg_right hDl hDcp.le
  have hpos : 0 < (‖Dc‖ - eD) * ‖Dc‖ := mul_pos (by linarith) hDcp
  calc ‖(N - Nc) * Dc - Nc * (D - Dc)‖ / (‖D‖ * ‖Dc‖) ≤ (eN * ‖Dc‖ + ‖Nc‖ * eD) / (‖D‖ * ‖Dc‖) :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ (eN * ‖Dc‖ + ‖Nc‖ * eD) / ((‖Dc‖ - eD) * ‖Dc‖) := by
        apply div_le_div_of_nonneg_left (add_nonneg (mul_nonneg heN (norm_nonneg _)) (mul_nonneg (norm_nonneg _) heD)) hpos hden

end

end EqMass.Q1C3
