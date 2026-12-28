import TYPES

set_option autoImplicit false

/-!
# TYPES2.lean: simple bounds on the good branch (body 2 of type A, body 3 of type B)
-/

namespace KS

namespace Bd

variable {t K a b u x W : ℝ} (h : Bd t K a b u x W)
include h

/-- type A, `t ≥ 1` : `Re (h (1 + i T)) ≤ 1` -/
theorem AJ (ha : 0 < a) (hb : b < 0) (hu : u < 0) (ht1 : 1 ≤ t) : a ^ 2 - b ^ 2 + 2 * a * b * t ≤ (a ^ 2 + b ^ 2) ^ 2 := by
  have hS := h.S_pos
  have hY := h.Yr_pos
  obtain ⟨r, hr, hrS⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = a ^ 2 + b ^ 2 := ⟨Real.sqrt (a ^ 2 + b ^ 2), Real.sqrt_pos.mpr hS, Real.sq_sqrt hS.le⟩
  have har : a ≤ r := by nlinarith [sq_nonneg b]
  have hab : 0 < a * (-b) := mul_pos ha (by linarith)
  have hc : 0 < a ^ 2 - b ^ 2 := by nlinarith [mul_pos hab (by linarith : 0 < t)]
  have h1 : 1 ≤ a ^ 3 - 3 * a * b ^ 2 - 3 * a ^ 2 * b + b ^ 3 := by nlinarith [h.c1, h.c2, mul_nonneg (neg_nonneg.mpr hu.le) (sub_nonneg.mpr ht1)]
  have h2 : a ^ 2 - b ^ 2 + 2 * a * b * t ≤ a ^ 2 - b ^ 2 + 2 * a * b := by nlinarith [mul_nonneg hab.le (sub_nonneg.mpr ht1)]
  have h3 : a ^ 3 - 3 * a * b ^ 2 ≤ r * (a ^ 2 - b ^ 2) := by nlinarith [mul_nonneg (sub_nonneg.mpr har) hc.le, mul_nonneg ha.le (sq_nonneg b)]
  have h4 : -3 * a ^ 2 * b + b ^ 3 + 3 * r * (a * b) ≤ 0 := by
    have : 0 ≤ (-b) * (3 * a * (r - a) + b ^ 2) := mul_nonneg (by linarith) (add_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr har)) (sq_nonneg b))
    nlinarith
  rw [← hrS]
  by_contra h5
  push Not at h5
  have h6 : r * (r ^ 2) ^ 2 < r * (a ^ 2 - b ^ 2 + 2 * a * b) := mul_lt_mul_of_pos_left (lt_of_lt_of_le h5 h2) hr
  have h7 : r * (a ^ 2 - b ^ 2) ≤ r * r ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg b]) hr.le
  have h8 : 0 ≤ (r - 1) ^ 2 * (3 * r ^ 3 + 6 * r ^ 2 + 4 * r + 2) := by positivity
  nlinarith

/-- type A, `t ≥ 1` : `E < K` -/
theorem AEK (ha : 0 < a) (hb : b < 0) (hu : u < 0) (ht1 : 1 ≤ t) : 1 + t ^ 2 < K := by
  have h1 := h.Yr_big
  have h2 := mul_le_mul_of_nonneg_left (h.AJ ha hb hu ht1) h.hK.le
  have h3 : (1 + t ^ 2) * (a ^ 2 + b ^ 2) ^ 2 < K * (a ^ 2 + b ^ 2) ^ 2 := lt_of_lt_of_le h1 h2
  exact lt_of_mul_lt_mul_right h3 (sq_nonneg _)

theorem SK : a ^ 2 + b ^ 2 ≤ K := by
  have h1 := h.circ
  have hS := h.S_pos
  by_contra h2
  push Not at h2
  nlinarith [mul_lt_mul_of_pos_right h2 hS, mul_nonneg h.hK.le (sq_nonneg b)]

theorem uK : (1 + u) ^ 2 ≤ K ^ 3 := by
  have h1 := h.I5
  have h2 : (a ^ 2 + b ^ 2) ^ 3 ≤ K ^ 3 := pow_le_pow_left₀ h.S_pos.le h.SK 3
  nlinarith [sq_nonneg (u * t)]

end Bd

theorem Pr.main2 {m n pi g t u v a2 b2 a3 b3 x2 x3 W2 W3 : ℝ} (h : Pr m n pi g t u v a2 b2 a3 b3 x2 x3 W2 W3) :
    (t < 1 ∨ 1 + t ^ 2 < 4 * pi ^ 2) ∧ 1 < 4 * pi ^ 2 ∧ (1 + v) ^ 2 ≤ (4 * pi ^ 2) ^ 3 := by
  obtain ⟨h1, _, h3, h4, h5, _, _, _⟩ := h.main
  refine ⟨?_, lt_of_lt_of_le (h.B3.S1 h4) h.B3.SK, h.B3.uK⟩
  rcases lt_or_ge t 1 with h6 | h6
  · exact Or.inl h6
  · exact Or.inr (h.B2.AEK h1 h5 h3 h6)

/-- bounds valid on the whole good branch -/
theorem KD.types_bd (k : KD) (hx : k.x3 < k.x2) :
    (k.T ^ 2 < 1 ∨ 1 + k.T ^ 2 < 4 * k.pi ^ 2) ∧ 1 < 4 * k.pi ^ 2 ∧ (1 + k.v) ^ 2 ≤ (4 * k.pi ^ 2) ^ 3 := by
  rcases lt_or_gt_of_ne k.hT with hT | hT
  · obtain ⟨h1, h2, h3⟩ := (k.prn hx hT).main2
    refine ⟨?_, h2, h3⟩
    rcases h1 with h1 | h1
    · left; nlinarith
    · right; linarith [neg_sq k.T]
  · obtain ⟨h1, h2, h3⟩ := (k.prp hx hT).main2
    refine ⟨?_, h2, h3⟩
    rcases h1 with h1 | h1
    · left; nlinarith
    · exact Or.inr h1

/-- SECOND THEOREM: `0 < Ph01` -/
theorem KD.types_pos (k : KD) (hx : k.x3 < k.x2) (hp : 0 < k.pi) :
    k.T ^ 2 < 3 ∧ 1 / 2 < k.pi ∧ 1 + k.v ≤ 8 * k.pi ^ 3 ∧ k.v < 7 := by
  obtain ⟨h1, h2, h3⟩ := k.types_bd hx
  obtain ⟨_, _, _, h4, _, _, _, h5⟩ := k.types hx
  have h6 : 1 + k.v ≤ 8 * k.pi ^ 3 := by
    have e1 : (1 + k.v) ^ 2 ≤ (8 * k.pi ^ 3) ^ 2 := by nlinarith
    exact le_of_sq_le_sq e1 (by positivity)
  have h7 : k.pi ^ 3 < 1 := pow_lt_one₀ hp.le h5 (by norm_num)
  refine ⟨?_, by nlinarith, h6, by linarith⟩
  rcases h1 with h1 | h1
  · linarith
  · nlinarith

end KS

#print axioms KS.KD.types_bd
#print axioms KS.KD.types_pos
