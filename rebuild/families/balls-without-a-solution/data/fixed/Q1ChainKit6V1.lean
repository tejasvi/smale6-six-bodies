import EqMass.Q1ChainKit5V1
import EqMass.Q1CurveBoxV1

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 8000000

/-! EqMass.Q1ChainKit6V1 (eqMass1, 2026-12-14): last helpers for the Q ~ 1 branch: `quotient_near'` (numeric form),
`neg_wE_mk`, `neg_wE2_mk`, `neg_one_mk` (the cube roots of -1 in the gap_sqrt3 shape), `norm_sub_tri`. -/

namespace EqMass.Q1C6

open EqMass.Kit EqMass.Kit2 EqMass.Kit3 EqMass.Q1Kit EqMass.Q1C EqMass.Q1C2 EqMass.Q1C3 EqMass.Q1C4 EqMass.Q1C5

noncomputable section

theorem quotient_near' (N D Nc Dc : ℂ) (eN eD Dlo Nhi : ℝ) (hN : ‖N - Nc‖ ≤ eN) (hD : ‖D - Dc‖ ≤ eD) (hDc : Dlo ≤ ‖Dc‖)
    (hNc : ‖Nc‖ ≤ Nhi) (heD : eD < Dlo) :
    ‖N / D - Nc / Dc‖ ≤ eN / (Dlo - eD) + Nhi * eD / ((Dlo - eD) * Dlo) := by
  have heN : 0 ≤ eN := le_trans (norm_nonneg _) hN
  have heD0 : 0 ≤ eD := le_trans (norm_nonneg _) hD
  have hNhi : 0 ≤ Nhi := le_trans (norm_nonneg _) hNc
  have hDlo : 0 < Dlo := by linarith
  have h := quotient_near N D Nc Dc eN eD hN hD (by linarith)
  have hp1 : 0 < ‖Dc‖ - eD := by linarith
  have hp2 : 0 < ‖Dc‖ := by linarith
  have hne2 : ‖Dc‖ ≠ 0 := ne_of_gt hp2
  refine h.trans ?_
  have e1 : (eN * ‖Dc‖ + ‖Nc‖ * eD) / ((‖Dc‖ - eD) * ‖Dc‖) = eN / (‖Dc‖ - eD) + ‖Nc‖ * eD / ((‖Dc‖ - eD) * ‖Dc‖) := by
    rw [add_div, mul_div_mul_right _ _ hne2]
  rw [e1]
  apply add_le_add
  · exact div_le_div_of_nonneg_left heN (by linarith) (by linarith)
  · have hden : (Dlo - eD) * Dlo ≤ (‖Dc‖ - eD) * ‖Dc‖ := mul_le_mul (by linarith) hDc hDlo.le hp1.le
    calc ‖Nc‖ * eD / ((‖Dc‖ - eD) * ‖Dc‖) ≤ Nhi * eD / ((‖Dc‖ - eD) * ‖Dc‖) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hNc heD0) (mul_pos hp1 hp2).le
      _ ≤ Nhi * eD / ((Dlo - eD) * Dlo) := div_le_div_of_nonneg_left (mul_nonneg hNhi heD0) (mul_pos (by linarith) hDlo) hden

theorem neg_one_mk : (-1 : ℂ) = (⟨((-1 : ℚ) : ℝ) + ((0 : ℚ) : ℝ) * Real.sqrt 3, ((0 : ℚ) : ℝ) + ((0 : ℚ) : ℝ) * Real.sqrt 3⟩ : ℂ) := by
  apply Complex.ext <;> simp

theorem neg_wE_mk : -wE = (⟨((1 / 2 : ℚ) : ℝ) + ((0 : ℚ) : ℝ) * Real.sqrt 3, ((0 : ℚ) : ℝ) + ((-1 / 2 : ℚ) : ℝ) * Real.sqrt 3⟩ : ℂ) := by
  apply Complex.ext <;> simp only [Complex.neg_re, Complex.neg_im, wE] <;> (try push_cast) <;> ring

theorem neg_wE2_mk : -wE ^ 2 = (⟨((1 / 2 : ℚ) : ℝ) + ((0 : ℚ) : ℝ) * Real.sqrt 3, ((0 : ℚ) : ℝ) + ((1 / 2 : ℚ) : ℝ) * Real.sqrt 3⟩ : ℂ) := by
  have h : -wE ^ 2 = 1 + wE := by linear_combination -wE_rel
  rw [h]
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, wE] <;> (try push_cast) <;> ring

theorem norm_sub_tri (z w c : ℂ) (r g : ℝ) (h1 : ‖z - w‖ ≤ r) (h2 : ‖w - c‖ ≤ g) : ‖z - c‖ ≤ r + g := by
  calc ‖z - c‖ = ‖(z - w) + (w - c)‖ := by congr 1; ring
    _ ≤ ‖z - w‖ + ‖w - c‖ := norm_add_le _ _
    _ ≤ r + g := add_le_add h1 h2

end

end EqMass.Q1C6
