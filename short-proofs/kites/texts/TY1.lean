import TY0

set_option autoImplicit false

/-!
# TY1.lean: more one-body facts and the pair in the frame `T = -t < 0`
-/

namespace KS

namespace Bd

variable {t K a b u x W : ℝ} (h : Bd t K a b u x W)
include h

/-- `K^2 = S^2 (1 + x^2)(1 + W^2)` -/
theorem K2 : K ^ 2 = (a ^ 2 + b ^ 2) ^ 2 * ((1 + x ^ 2) * (1 + W ^ 2)) := by
  have h1 : (a ^ 2 + b ^ 2) ^ 2 ≠ 0 := by have := h.S_pos; positivity
  have h2 : (a ^ 2 + b ^ 2) ^ 2 * (K ^ 2 - (a ^ 2 + b ^ 2) ^ 2 * ((1 + x ^ 2) * (1 + W ^ 2))) = 0 := by
    linear_combination (-(a ^ 2 + b ^ 2) ^ 2 * (1 - x * W) - K * (a ^ 2 - b ^ 2)) * h.Np + (-(a ^ 2 + b ^ 2) ^ 2 * (x + W) - K * (2 * a * b)) * h.Nq
  have h3 := (mul_eq_zero.mp h2).resolve_left h1
  linarith

/-- (P1): type C+ with `0 < x < t` -/
theorem P1 (ha : a < 0) (hb : b < 0) (hu : 0 < u) (hc : 3 * a ^ 2 < b ^ 2) (hx : 0 < x) (hW : 0 < W) : (t - x) * u ≤ t := by
  have hA : 0 < -a := by linarith
  have hB : 0 < -b := by linarith
  have hAB := mul_pos hA hB
  obtain ⟨_, _, h3, _⟩ := h.Cp ha hu hc
  have h1 : b ^ 2 - a ^ 2 < 2 * ((-a) * (-b)) * x := by
    have e1 : W * (2 * ((-a) * (-b)) * x - (b ^ 2 - a ^ 2)) = x * (b ^ 2 - a ^ 2) + 2 * ((-a) * (-b)) := by linear_combination -h.d2
    have e2 : 0 < W * (2 * ((-a) * (-b)) * x - (b ^ 2 - a ^ 2)) := by
      rw [e1]
      have : 0 < b ^ 2 - a ^ 2 := by nlinarith [sq_nonneg a]
      positivity
    have := pos_l e2 hW
    linarith
  rcases le_or_gt u 1 with h4 | h4
  · nlinarith [mul_pos hx hu, h.ht]
  · -- 2AB t (u - 1) ≤ u (b^2 - a^2) < 2AB x u
    have hut : u * t = (-b) * (b ^ 2 - 3 * a ^ 2) := by linear_combination -h.c2
    have hu1 : u = 3 * (-a) * (-b) ^ 2 - (-a) ^ 3 - 1 := by linear_combination -h.c1
    have h5 : u * (2 * ((-a) * (-b)) * (t * (u - 1))) ≤ u * (u * (b ^ 2 - a ^ 2)) := by
      have e1 : u * (2 * ((-a) * (-b)) * (t * (u - 1))) = 2 * ((-a) * (-b) ^ 2) * (u - 1) * (b ^ 2 - 3 * a ^ 2) := by
        linear_combination (2 * ((-a) * (-b)) * (u - 1)) * hut
      rw [e1]
      have h6 : 2 * ((-a) * (-b) ^ 2) * (u - 1) ≤ u ^ 2 := by
        have h7 : 3 * ((-a) * (-b) ^ 2) ≤ u + 5 / 4 := by linarith
        nlinarith [mul_le_mul_of_nonneg_right h7 (sub_nonneg.mpr h4.le)]
      have h8 : 0 < b ^ 2 - 3 * a ^ 2 := by linarith
      calc 2 * ((-a) * (-b) ^ 2) * (u - 1) * (b ^ 2 - 3 * a ^ 2) ≤ u ^ 2 * (b ^ 2 - 3 * a ^ 2) := mul_le_mul_of_nonneg_right h6 h8.le
        _ ≤ u * (u * (b ^ 2 - a ^ 2)) := by nlinarith [mul_nonneg (sq_nonneg u) (sq_nonneg a)]
    have h9 := le_of_mul_le_mul_left h5 hu
    have h10 : 2 * ((-a) * (-b)) * (t * (u - 1)) ≤ 2 * ((-a) * (-b)) * (x * u) := by nlinarith [mul_lt_mul_of_pos_left h1 hu]
    have h11 := le_of_mul_le_mul_left h10 (by linarith)
    linarith

/-- (P2): type B with `x > t` -/
theorem P2 (hu : 0 < u) (hx : t < x) : t * (K * (a - 1)) < u * ((1 + t ^ 2) * x + K * (x - t)) := by
  have h1 := h.Ka
  have h2 := h.p_lt (h.S1 hu)
  have ht := h.ht
  have hK := h.hK
  have h3 : K * (a - 1) < u * (1 + t ^ 2 - (x - t) * (W - t)) := by linarith
  have h4 : t * (1 + t ^ 2 - (x - t) * (W - t)) ≤ (1 + t ^ 2) * x + K * (x - t) := by
    have h5 : -(t * W) ≤ 1 + K := by
      rcases le_or_gt W 0 with h6 | h6
      · nlinarith [mul_nonneg (neg_nonneg.mpr h6) (sub_nonneg.mpr hx.le)]
      · nlinarith [mul_pos ht h6]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.le) (sub_nonneg.mpr h5)]
  calc t * (K * (a - 1)) < t * (u * (1 + t ^ 2 - (x - t) * (W - t))) := mul_lt_mul_of_pos_left h3 ht
    _ = u * (t * (1 + t ^ 2 - (x - t) * (W - t))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 hu.le

/-- type C+ with `x > 0` : `W > 1/2` -/
theorem CpW (ha : a < 0) (hb : b < 0) (hc : 3 * a ^ 2 < b ^ 2) (hx : 0 < x) : 1 / 2 < W := by
  have hA : 0 < -a := by linarith
  have hB : 0 < -b := by linarith
  have hAB := mul_pos hA hB
  have hq : 0 < x + W := by
    have h1 : 0 < (a ^ 2 + b ^ 2) ^ 2 * (x + W) := by
      rw [h.Nq]
      have := h.hK
      have : 0 < 2 * a * b := by nlinarith
      positivity
    exact pos_l h1 (by have := h.S_pos; positivity)
  have h1 : 2 * ((-a) * (-b)) * (x * W - 1) = (b ^ 2 - a ^ 2) * (x + W) := by linear_combination -h.d2
  have h2 : (-a) * (-b) < b ^ 2 - a ^ 2 := by nlinarith [sq_nonneg (3 * a - 2 * b)]
  have h3 : ((-a) * (-b)) * (x + W) < ((-a) * (-b)) * (2 * (x * W - 1)) := by nlinarith [mul_lt_mul_of_pos_right h2 hq]
  have h4 := lt_of_mul_lt_mul_left h3 hAB.le
  have h5 : 0 < x * W - 1 := by linarith
  have h6 : 0 < W := by
    by_contra h7
    push Not at h7
    nlinarith [mul_nonneg hx.le (neg_nonneg.mpr h7)]
  have h7 : 0 < x * (2 * W - 1) := by nlinarith
  have := pos_l h7 hx
  linarith

/-- type B, `t ≤ 1` -/
theorem Bhalf (ha : 0 < a) (hb : 0 < b) (hba : 3 * b < t * a) (ht1 : t ≤ 1) (hu : 0 < u) : 2 * (a - 1) ≤ u := by
  have h1 : 3 * b < a := by nlinarith
  have h2 : u * t ≤ u := by nlinarith
  have h3 : 3 * a * b ^ 2 ≤ (1 / 2) * (3 * a ^ 2 * b - b ^ 3) := by
    have : 0 ≤ b * (3 * a ^ 2 - b ^ 2 - 6 * a * b) := by
      apply mul_nonneg hb.le
      nlinarith [mul_pos ha hb]
    nlinarith
  rw [h.c2] at h3
  have h4 : 0 ≤ (a - 1) ^ 2 * (a + 2) := by positivity
  nlinarith [h.c1]

/-- type B: `3 (a - 1) ≤ u (1 + 0.7 t)` -/
theorem Bt (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) : 3 * (a - 1) ≤ u * (1 + 7 / 10 * t) := by
  have h1 : 3 * b ^ 2 < a ^ 2 := by
    have : 0 < a * (a ^ 2 - 3 * b ^ 2) := by
      have := h.c1
      nlinarith
    have := pos_l this ha
    linarith
  have h3 : 3 * a * b ^ 2 ≤ (7 / 10) * (3 * a ^ 2 * b - b ^ 3) := by
    have : 0 ≤ b * (7 * (3 * a ^ 2 - b ^ 2) - 30 * (a * b)) := by
      apply mul_nonneg hb.le
      nlinarith [sq_nonneg (3 * a - 5 * b)]
    nlinarith
  rw [h.c2] at h3
  have h4 : 0 ≤ (a - 1) ^ 2 * (a + 2) := by positivity
  nlinarith [h.c1]

/-- type C- on the far side: bounds of `|u|` and `|u| t` by `1 + A` -/
theorem CmV (ha : a < 0) (hb : b < 0) (hu : u < 0) (hYi : 0 < 2 * a * b - t * (a ^ 2 - b ^ 2)) :
    -u ≤ 7 / 5 * (1 - a) ∧ (-u) * t ≤ 2 * (1 - a) := by
  obtain ⟨_, h1, _, _⟩ := h.Cm ha hb hu hYi
  have hA : 0 < -a := by linarith
  have hB : 0 < -b := by linarith
  have h2 : -u ≤ 1 + (-a) ^ 3 := by nlinarith [h.c1, mul_nonneg hA.le (sq_nonneg b)]
  have h3 : (-u) * t ≤ 2 * (-a) ^ 3 := by
    have e1 : (-u) * t = 3 * (-a) ^ 2 * (-b) - (-b) ^ 3 := by linear_combination h.c2
    have e2 : 0 ≤ (-a - -b) ^ 2 * (2 * (-a) + -b) := by positivity
    rw [e1]
    nlinarith
  constructor
  · rcases le_or_gt (8 / 7) (-a) with h4 | h4
    · linarith
    · nlinarith [mul_nonneg hA.le (mul_nonneg (sub_nonneg.mpr h4.le) hA.le), mul_nonneg hA.le (sub_nonneg.mpr h4.le)]
  · rcases le_or_gt 1 (-a) with h4 | h4
    · linarith
    · nlinarith [pow_le_one₀ hA.le h4.le (n := 3)]

/-- type C- on the far side: `S ≤ 1.6` and `|u| t (1 + 0.4 S) ≤ S (1 + A)` -/
theorem CmS (ha : a < 0) (hb : b < 0) (hu : u < 0) (hYi : 0 < 2 * a * b - t * (a ^ 2 - b ^ 2)) :
    a ^ 2 + b ^ 2 ≤ 8 / 5 ∧ (-u) * t * (1 + 2 / 5 * (a ^ 2 + b ^ 2)) ≤ (a ^ 2 + b ^ 2) * (1 - a) := by
  obtain ⟨h1, _, _, _⟩ := h.Cm ha hb hu hYi
  have hA : 0 < -a := by linarith
  have hS := h.S_pos
  have h5 := h.I5
  obtain ⟨r, hr, hrS⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = a ^ 2 + b ^ 2 := ⟨Real.sqrt (a ^ 2 + b ^ 2), Real.sqrt_pos.mpr hS, Real.sq_sqrt hS.le⟩
  have hAr : -a ≤ r := by nlinarith [sq_nonneg b]
  rw [← hrS] at h1 h5 ⊢
  have h2 : (-u) * t ≤ r ^ 3 := by
    have : ((-u) * t) ^ 2 ≤ (r ^ 3) ^ 2 := by nlinarith [sq_nonneg (1 + u)]
    exact le_of_sq_le_sq this (by positivity) 
  have h3 : r ^ 3 ≤ 2 := by
    have : r * r ^ 3 ≤ r * 2 := by nlinarith
    exact le_of_mul_le_mul_left this hr
  constructor
  · by_contra h4
    push Not at h4
    have h6 : 6 / 5 < r := by nlinarith
    nlinarith [mul_lt_mul_of_pos_left h4 hr]
  · have h7 : 0 ≤ 1 + r ^ 4 / 2 - r - 2 / 5 * r ^ 3 := by
      have : 1 + r ^ 4 / 2 - r - 2 / 5 * r ^ 3 = 1 / 2 * (r ^ 2 - 2 / 5 * r - 4 / 5) ^ 2 + (18 / 25 * r ^ 2 - 33 / 25 * r + 17 / 25) := by ring
      rw [this]
      have : 0 ≤ 18 / 25 * r ^ 2 - 33 / 25 * r + 17 / 25 := by nlinarith [sq_nonneg (r - 11 / 12)]
      positivity
    have h8 : r ^ 2 * (1 + r ^ 4 / 2) ≤ r ^ 2 * (1 - a) := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have h9 : (-u) * t * (1 + 2 / 5 * r ^ 2) ≤ r ^ 3 * (1 + 2 / 5 * r ^ 2) := mul_le_mul_of_nonneg_right h2 (by positivity)
    have h10 : 0 ≤ r ^ 2 * (1 + r ^ 4 / 2 - r - 2 / 5 * r ^ 3) := mul_nonneg (by positivity) h7
    nlinarith

/-- type A with `x > t > 1`: `K > 0.75 E` -/
theorem AK (ha : 0 < a) (hb : b < 0) (hx : t < x) (ht1 : 1 < t) : W < -x ∧ 3 / 4 * (1 + t ^ 2) < K := by
  have hS := h.S_pos
  have hK := h.hK
  have hq : x + W < 0 := by
    have h1 : (a ^ 2 + b ^ 2) ^ 2 * (x + W) < 0 := by
      rw [h.Nq]
      nlinarith [mul_pos hK (mul_pos ha (neg_pos.mpr hb))]
    exact neg_l h1 (by positivity)
  refine ⟨by linarith, ?_⟩
  have h1 : 1 / 2 < (a ^ 2 + b ^ 2) ^ 3 := by
    have h2 : (1 + t ^ 2) * (a ^ 2 + b ^ 2) ^ 3 = t ^ 2 + (1 + (1 + t ^ 2) * u) ^ 2 := by rw [h.I5]; ring
    by_contra h3
    push Not at h3
    nlinarith [sq_nonneg (1 + (1 + t ^ 2) * u)]
  have h2 : 3 / 4 < a ^ 2 + b ^ 2 := by
    by_contra h3
    push Not at h3
    have : (a ^ 2 + b ^ 2) ^ 3 ≤ (3 / 4) ^ 3 := pow_le_pow_left₀ hS.le h3 3
    norm_num at this
    linarith
  have h3 := h.K2
  have h4 : (1 + t ^ 2) ^ 2 ≤ (1 + x ^ 2) * (1 + W ^ 2) := by
    have e1 : 1 + t ^ 2 ≤ 1 + x ^ 2 := by nlinarith
    have e2 : 1 + t ^ 2 ≤ 1 + W ^ 2 := by nlinarith
    rw [sq]
    exact mul_le_mul e1 e2 (by positivity) (by positivity)
  have h5 : (3 / 4 * (1 + t ^ 2)) ^ 2 < K ^ 2 := by
    rw [h3]
    have e1 : (3 / 4 : ℝ) ^ 2 < (a ^ 2 + b ^ 2) ^ 2 := by nlinarith
    have e2 : 0 < (1 + t ^ 2) ^ 2 := by positivity
    calc (3 / 4 * (1 + t ^ 2)) ^ 2 = (3 / 4 : ℝ) ^ 2 * (1 + t ^ 2) ^ 2 := by ring
      _ < (a ^ 2 + b ^ 2) ^ 2 * (1 + t ^ 2) ^ 2 := mul_lt_mul_of_pos_right e1 e2
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
  exact lt_of_pow_lt_pow_left₀ 2 hK.le h5

/-- `W S < K` -/
theorem WS : W * (a ^ 2 + b ^ 2) < K := by
  have hS := h.S_pos
  have h3 := h.K2
  have h5 : (W * (a ^ 2 + b ^ 2)) ^ 2 < K ^ 2 := by
    rw [h3]
    have : W ^ 2 < (1 + x ^ 2) * (1 + W ^ 2) := by nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg W), sq_nonneg x]
    calc (W * (a ^ 2 + b ^ 2)) ^ 2 = (a ^ 2 + b ^ 2) ^ 2 * W ^ 2 := by ring
      _ < _ := mul_lt_mul_of_pos_left this (by positivity)
  exact lt_of_pow_lt_pow_left₀ 2 h.hK.le h5

end Bd

end KS
