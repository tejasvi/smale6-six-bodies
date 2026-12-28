import NearDefs

set_option autoImplicit false
set_option linter.unusedVariables false

/-! # T4Sign (INPUT 32, the four real classes): theorem N6, the sign of `T4`

With `q8 > 1/300` and rough bounds for `e1, rb1, Gam` the equation `T4 = 0` of `T4_near_real` has no solution `n > 0`:
`c0 < 0`, the factor of `n` is at most `-14 + X/10 - X^3/100000 < 0`, `X = M^2 r^2`. -/

namespace P32N
open P32L

/-- the inequality in plain letters: `c1` = factor of `n`, `A r^2` and `B n^2` the two other terms -/
theorem sign_alg {c0 c1 A B M n r : ℝ} (hc0 : c0 < 0) (hc1 : c1 ≤ -14) (M0 : 0 ≤ M) (M1 : M ≤ 201/100) (hA : -A ≤ M^2/10) (hB : M^4/6100 ≤ B)
    (hn : 0 < n) (hr : 0 < r) (hnr : r^3 = 2*n) (h : c0 + n*(c1 - A*r^2 - B*n^2) = 0) : False := by
  have h1 : 0 < c1 - A*r^2 - B*n^2 := by
    have : 0 < n*(c1 - A*r^2 - B*n^2) := by linarith
    exact (pos_iff_pos_of_mul_pos this).mp hn
  have hn2 : n^2 = r^6/4 := by
    have : n = r^3/2 := by linarith
    rw [this]; ring
  obtain ⟨X, hX⟩ : ∃ X, X = M^2*r^2 := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by rw [hX]; positivity
  have h2 : -(A*r^2) ≤ X/10 := by
    have := mul_le_mul_of_nonneg_right hA (sq_nonneg r)
    rw [hX]; linarith
  have h3 : M^4*r^6/24400 ≤ B*n^2 := by
    have := mul_le_mul_of_nonneg_right hB (sq_nonneg n)
    rw [hn2] at this ⊢; linarith
  have h4 : X^3 ≤ 40401/10000*(M^4*r^6) := by
    have e : X^3 = M^2*(M^4*r^6) := by rw [hX]; ring
    have m2 : M^2 ≤ 40401/10000 := by nlinarith
    rw [e]; exact mul_le_mul_of_nonneg_right m2 (by positivity)
  have h5 : 0 ≤ (X - 58)^2*(X + 116) := mul_nonneg (sq_nonneg _) (by linarith)
  have h6 : (X - 58)^2*(X + 116) = X^3 - 10092*X + 390224 := by ring
  rw [h6] at h5
  linarith

/-- **N6**: under these bounds `T4 = 0` is impossible -/
theorem T4_sign {d : Nd ℝ} {s : N2 ℝ} {c0 n r : ℝ} (L0 : 998/1000 ≤ d.L) (L1 : d.L ≤ 1) (R0 : 998/1000 ≤ d.R) (R1 : d.R ≤ 1003/1000)
    (y00 : 99/100 ≤ d.y0) (y01 : d.y0 ≤ 1) (hG : 19/10 ≤ Gam d) (om0 : 0 < d.om) (om1 : d.om ≤ 25/1000) (M0 : 0 ≤ d.M) (M1 : d.M ≤ 201/100)
    (he : |e1 d| ≤ 40) (hb : |rb1 d| ≤ 8) (hq : 1/300 ≤ q8 d s) (S0 : d.S ≠ 0) (hS : d.S^6 ≤ 10*d.om) (hn : 0 < n) (hr : 0 < r) (hnr : r^3 = 2*n)
    (hc : c0 = -(4*d.R*d.y0*Gam d)/d.L^2)
    (hT : c0 + n*(2*d.L*c0 + d.om*e1 d) - 1/2*d.M^2*d.om*rb1 d*n*r^2 - 1/2*d.M^4*d.L^2*(d.om/d.S^6)*q8 d s*n^3 = 0) : False := by
  have Lp : 0 < d.L := by linarith
  have hS6 : 0 < d.S^6 := by positivity
  have x1 : 98802/100000 ≤ d.R*d.y0 := by
    have := mul_le_mul R0 y00 (by norm_num) (by linarith : (0:ℝ) ≤ d.R)
    linarith
  have x2 : 1877/1000 ≤ d.R*d.y0*Gam d := by
    have := mul_le_mul x1 hG (by norm_num) (by linarith : (0:ℝ) ≤ d.R*d.y0)
    linarith
  have hc' : d.L*(d.L*c0) = -(4*(d.R*d.y0*Gam d)) := by rw [hc]; field_simp
  have k1 : d.L*c0 < 0 := by
    have : d.L*(d.L*c0) < 0 := by rw [hc']; linarith
    exact (pos_iff_neg_of_mul_neg this).mp Lp
  have hc0 : c0 < 0 := (pos_iff_neg_of_mul_neg k1).mp Lp
  have k2 : d.L*c0 ≤ -(7508/1000) := by
    have : (1 - d.L)*(d.L*c0) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) k1.le
    linarith
  have k3 : d.om*e1 d ≤ 1 := by
    have h1 := (abs_le.mp he).2
    have h2 := mul_le_mul_of_nonneg_left h1 om0.le
    linarith
  have hA : -(1/2*d.M^2*d.om*rb1 d) ≤ d.M^2/10 := by
    have h1 : -(d.om*rb1 d) ≤ 2/10 := by
      have h2 := (abs_le.mp hb).1
      have h3 : d.om*(-rb1 d) ≤ d.om*8 := mul_le_mul_of_nonneg_left (by linarith) om0.le
      linarith
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg d.M)
    linarith
  have hB : d.M^4/6100 ≤ 1/2*d.M^4*d.L^2*(d.om/d.S^6)*q8 d s := by
    have q1 : 1/10 ≤ d.om/d.S^6 := by rw [le_div_iff₀ hS6]; linarith
    have q2 : 996/1000 ≤ d.L^2 := by nlinarith
    have q3 : 996/10000 ≤ d.L^2*(d.om/d.S^6) := by
      have := mul_le_mul q2 q1 (by norm_num) (sq_nonneg d.L)
      linarith
    have q4 : 996/3000000 ≤ d.L^2*(d.om/d.S^6)*q8 d s := by
      have := mul_le_mul q3 hq (by norm_num) (by linarith : (0:ℝ) ≤ d.L^2*(d.om/d.S^6))
      linarith
    have q5 : 0 ≤ d.M^4 := by positivity
    have := mul_le_mul_of_nonneg_left q4 q5
    have e : 1/2*d.M^4*d.L^2*(d.om/d.S^6)*q8 d s = 1/2*(d.M^4*(d.L^2*(d.om/d.S^6)*q8 d s)) := by ring
    rw [e]; linarith
  refine sign_alg hc0 (c1 := 2*d.L*c0 + d.om*e1 d) ?_ M0 M1 hA hB hn hr hnr ?_
  · linarith
  · linear_combination hT

end P32N

#print axioms P32N.T4_sign
