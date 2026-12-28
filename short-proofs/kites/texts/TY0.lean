import Mathlib

set_option autoImplicit false

/-!
# TY0.lean: one body of a symmetric kite in the frame `T = -t < 0`
`Ph = a - i b`, `Ph^3 = 1 + u (1 - i t)`, `K Ph^-2 = (1 + i x)(1 + i W)`. `S = a^2 + b^2`, `Yr = a^2 - b^2 + 2 a b t`, `Yi = 2 a b - t (a^2 - b^2)`.
-/

namespace KS

theorem pos_l {a b : ℝ} (h : 0 < a * b) (ha : 0 < a) : 0 < b := (mul_pos_iff_of_pos_left ha).mp h
theorem pos_r {a b : ℝ} (h : 0 < a * b) (hb : 0 < b) : 0 < a := (mul_pos_iff_of_pos_right hb).mp h
theorem neg_l {a b : ℝ} (h : a * b < 0) (ha : 0 < a) : b < 0 := by
  by_contra h1
  push Not at h1
  exact absurd (mul_nonneg ha.le h1) (not_le.mpr h)
theorem neg_r {a b : ℝ} (h : a * b < 0) (hb : 0 < b) : a < 0 := by
  rw [mul_comm] at h; exact neg_l h hb

structure Bd (t K a b u x W : ℝ) : Prop where
  ht : 0 < t
  hK : 0 < K
  hu : u ≠ 0
  c1 : a ^ 3 - 3 * a * b ^ 2 = 1 + u
  c2 : 3 * a ^ 2 * b - b ^ 3 = u * t
  d1 : (a ^ 2 - b ^ 2) * (1 - x * W) + 2 * a * b * (x + W) = K
  d2 : 2 * a * b * (1 - x * W) = (a ^ 2 - b ^ 2) * (x + W)
  hXY : (x - t) * (W - t) < 0

namespace Bd

variable {t K a b u x W : ℝ} (h : Bd t K a b u x W)
include h

theorem Np : (a ^ 2 + b ^ 2) ^ 2 * (1 - x * W) = K * (a ^ 2 - b ^ 2) := by
  linear_combination (a ^ 2 - b ^ 2) * h.d1 + (2 * a * b) * h.d2

theorem Nq : (a ^ 2 + b ^ 2) ^ 2 * (x + W) = K * (2 * a * b) := by
  linear_combination (2 * a * b) * h.d1 - (a ^ 2 - b ^ 2) * h.d2

theorem S_pos : 0 < a ^ 2 + b ^ 2 := by
  by_contra hS
  have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  have h1 := h.d1
  have h2 := h.hK
  rw [ha, hb] at h1
  norm_num at h1
  linarith

theorem Yr_id : K * (a ^ 2 - b ^ 2 + 2 * a * b * t) = (a ^ 2 + b ^ 2) ^ 2 * (1 + t ^ 2 - (x - t) * (W - t)) := by
  linear_combination -h.Np - t * h.Nq

theorem Yi_id : K * (2 * a * b - t * (a ^ 2 - b ^ 2)) = (a ^ 2 + b ^ 2) ^ 2 * (x + W - t * (1 - x * W)) := by
  linear_combination -h.Nq + t * h.Np

theorem Yr_big : (1 + t ^ 2) * (a ^ 2 + b ^ 2) ^ 2 < K * (a ^ 2 - b ^ 2 + 2 * a * b * t) := by
  rw [h.Yr_id]
  have h1 : 0 < (a ^ 2 + b ^ 2) ^ 2 := by have := h.S_pos; positivity
  nlinarith [mul_pos h1 (neg_pos.mpr h.hXY)]

theorem Yr_pos : 0 < a ^ 2 - b ^ 2 + 2 * a * b * t := by
  have h1 := h.Yr_big
  have h2 : 0 < (1 + t ^ 2) * (a ^ 2 + b ^ 2) ^ 2 := by have := h.S_pos; positivity
  exact pos_l (lt_trans h2 h1) h.hK

theorem I1 : a * (2 * a * b - t * (a ^ 2 - b ^ 2)) + b * (a ^ 2 - b ^ 2 + 2 * a * b * t) = -t := by
  linear_combination h.c2 - t * h.c1

theorem I2 : a * (a ^ 2 - b ^ 2 + 2 * a * b * t) - b * (2 * a * b - t * (a ^ 2 - b ^ 2)) = 1 + (1 + t ^ 2) * u := by
  linear_combination h.c1 + t * h.c2

theorem I3 : u * (a ^ 2 - b ^ 2 + 2 * a * b * t) = a * (a ^ 2 + b ^ 2) ^ 2 - (a ^ 2 - b ^ 2) := by
  linear_combination (-(a ^ 2 - b ^ 2)) * h.c1 - 2 * a * b * h.c2

theorem I4 : u * (2 * a * b - t * (a ^ 2 - b ^ 2)) = -b * ((a ^ 2 + b ^ 2) ^ 2 + 2 * a) := by
  linear_combination (-(2 * a * b)) * h.c1 + (a ^ 2 - b ^ 2) * h.c2

theorem I5 : (a ^ 2 + b ^ 2) ^ 3 = (1 + u) ^ 2 + (u * t) ^ 2 := by
  rw [← h.c1, ← h.c2]; ring

theorem Ka : K * a = (1 - x * W) + u * (1 + t ^ 2 - (x - t) * (W - t)) := by
  have h1 : (a ^ 2 + b ^ 2) ^ 2 ≠ 0 := by have := h.S_pos; positivity
  have h2 : (a ^ 2 + b ^ 2) ^ 2 * (K * a - ((1 - x * W) + u * (1 + t ^ 2 - (x - t) * (W - t)))) = 0 := by
    linear_combination u * h.Yr_id - K * h.I3 - h.Np
  have h3 := (mul_eq_zero.mp h2).resolve_left h1
  linarith

/-- the four types -/
theorem typ : (0 < a ∧ b < 0 ∧ u < 0) ∨ (0 < a ∧ 0 < b ∧ 0 < u ∧ 3 * b < t * a) ∨
    (a < 0 ∧ b < 0 ∧ u < 0 ∧ b ^ 2 < 3 * a ^ 2) ∨ (a < 0 ∧ b < 0 ∧ 0 < u ∧ 3 * a ^ 2 < b ^ 2) := by
  have hY := h.Yr_pos
  have ht := h.ht
  have i1 := h.I1
  have c2 := h.c2
  have hu := h.hu
  have ub : b * (3 * a ^ 2 - b ^ 2) = u * t := by linear_combination c2
  rcases lt_trichotomy a 0 with ha | ha | ha
  · -- a < 0
    have hb : b < 0 := by
      by_contra hb
      push Not at hb
      have h1 : 0 ≤ (-a) * b := mul_nonneg (by linarith) hb
      have h2 : 0 ≤ (-a) * b * t := mul_nonneg h1 ht.le
      have h3 : 0 < a ^ 2 - b ^ 2 := by nlinarith
      have h4 : 0 ≤ (-a) * (t * (a ^ 2 - b ^ 2) + 2 * ((-a) * b)) := mul_nonneg (by linarith) (by nlinarith [mul_pos ht h3])
      have h5 := mul_nonneg hb hY.le
      nlinarith
    rcases lt_trichotomy (b ^ 2) (3 * a ^ 2) with hc | hc | hc
    · right; right; left
      refine ⟨ha, hb, ?_, hc⟩
      have h1 : b * (3 * a ^ 2 - b ^ 2) < 0 := mul_neg_of_neg_of_pos hb (by linarith)
      rw [ub] at h1
      exact neg_r h1 ht
    · exfalso
      rw [hc, sub_self, mul_zero] at ub
      rcases mul_eq_zero.mp ub.symm with h1 | h1
      · exact hu h1
      · linarith
    · right; right; right
      refine ⟨ha, hb, ?_, hc⟩
      have h1 : 0 < b * (3 * a ^ 2 - b ^ 2) := mul_pos_of_neg_of_neg hb (by linarith)
      rw [ub] at h1
      exact pos_r h1 ht
  · -- a = 0
    exfalso
    rw [ha] at hY
    nlinarith [sq_nonneg b]
  · -- a > 0
    rcases lt_trichotomy b 0 with hb | hb | hb
    · left
      refine ⟨ha, hb, ?_⟩
      have h1 : 0 < a * (-b) * t := mul_pos (mul_pos ha (by linarith)) ht
      have h2 : 0 < 3 * a ^ 2 - b ^ 2 := by nlinarith [sq_nonneg a]
      have h3 : b * (3 * a ^ 2 - b ^ 2) < 0 := mul_neg_of_neg_of_pos hb h2
      rw [ub] at h3
      exact neg_r h3 ht
    · exfalso
      rw [hb] at ub
      rw [zero_mul] at ub
      rcases mul_eq_zero.mp ub.symm with h1 | h1
      · exact hu h1
      · linarith
    · right; left
      have h1 : a * (2 * a * b - t * (a ^ 2 - b ^ 2)) < 0 := by nlinarith [mul_pos hb hY]
      have h2 : 2 * a * b - t * (a ^ 2 - b ^ 2) < 0 := by
        by_contra h3
        push Not at h3
        nlinarith [mul_nonneg ha.le h3]
      have h3 : 0 < a ^ 2 - b ^ 2 := by
        by_contra h4
        push Not at h4
        nlinarith [mul_pos ha hb]
      have h4 : 0 < b * (3 * a ^ 2 - b ^ 2) := mul_pos hb (by nlinarith [sq_nonneg a])
      rw [ub] at h4
      have h5 : 2 * b < t * a := by
        have : a * (2 * b) < a * (t * a) := by nlinarith [mul_pos ht (sq_pos_of_pos hb)]
        exact lt_of_mul_lt_mul_left this ha.le
      refine ⟨ha, hb, pos_r h4 ht, ?_⟩
      have h6 : a ^ 2 * (3 * b) < a ^ 2 * (t * a) := by
        have e1 : 3 * a ^ 2 * b - b ^ 3 = t * (a ^ 3 - 3 * a * b ^ 2) - t := by linear_combination c2 - t * h.c1
        have e2 : b ^ 2 * b ≤ b ^ 2 * (3 * t * a) := mul_le_mul_of_nonneg_left (by nlinarith [mul_pos ht ha]) (sq_nonneg b)
        nlinarith
      exact lt_of_mul_lt_mul_left h6 (sq_nonneg a)

/-- a body with `0 < x < t` is of type C -/
theorem neg_type (hx : 0 < x) (hX : x < t) : a < 0 ∧ 0 < 2 * a * b - t * (a ^ 2 - b ^ 2) := by
  have ht := h.ht
  have hW : t < W := by
    have h1 := h.hXY
    by_contra h2
    push Not at h2
    nlinarith [mul_nonneg (sub_nonneg.mpr hX.le) (sub_nonneg.mpr h2)]
  have hN : 0 < (a ^ 2 + b ^ 2) ^ 2 := by have := h.S_pos; positivity
  have hYi : 0 < 2 * a * b - t * (a ^ 2 - b ^ 2) := by
    have h1 : 0 < (a ^ 2 + b ^ 2) ^ 2 * (x + W - t * (1 - x * W)) := by
      apply mul_pos hN
      nlinarith [mul_pos hx (mul_pos ht (lt_trans ht hW))]
    rw [← h.Yi_id] at h1
    exact pos_l h1 h.hK
  have hab : 0 < 2 * a * b := by
    have h1 : 0 < (a ^ 2 + b ^ 2) ^ 2 * (x + W) := mul_pos hN (by linarith)
    rw [h.Nq] at h1
    exact pos_l h1 h.hK
  refine ⟨?_, hYi⟩
  by_contra ha
  push Not at ha
  have ha' : 0 < a := by
    rcases ha.lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1] at hab; norm_num at hab
  have hb : 0 < b := by
    by_contra hb
    push Not at hb
    nlinarith [mul_nonneg ha'.le (neg_nonneg.mpr hb)]
  have := h.I1
  nlinarith [mul_pos ha' hYi, mul_pos hb h.Yr_pos]

/-! ## facts of the types -/

/-- type A: `Re Ph < 1` -/
theorem A1 (hu : u < 0) : a * (a ^ 2 + b ^ 2) ^ 2 < a ^ 2 - b ^ 2 := by
  have h1 := h.I3
  have h2 := mul_neg_of_neg_of_pos hu h.Yr_pos
  linarith

theorem A_lt (ha : 0 < a) (hu : u < 0) : a < 1 := by
  have h1 := h.A1 hu
  have hS := h.S_pos
  by_contra h3
  push Not at h3
  have h4 : 1 ≤ a * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg b, mul_nonneg ha.le (sq_nonneg b), one_le_pow₀ h3 (n := 3)]
  nlinarith [mul_le_mul_of_nonneg_right h4 hS.le, sq_nonneg b]

/-- type A: `|u| ≤ 6 (1 - a)` -/
theorem A6 (ha : 0 < a) (hu : u < 0) : -u ≤ 6 * (1 - a) := by
  have h1 := h.A1 hu
  have h2 := h.A_lt ha hu
  have h3 : b ^ 2 * (1 + 2 * a ^ 3) ≤ a ^ 2 - a ^ 5 := by nlinarith [mul_nonneg ha.le (sq_nonneg (b ^ 2))]
  have h4 : 0 < 1 + 2 * a ^ 3 := by positivity
  have h5 : -u = 1 - a ^ 3 + 3 * a * b ^ 2 := by linarith [h.c1]
  have h6 : 0 ≤ (1 + 2 * a ^ 3) * (6 * (1 - a) - (-u)) := by
    rw [h5]
    have h7 : 3 * a * (b ^ 2 * (1 + 2 * a ^ 3)) ≤ 3 * a * (a ^ 2 - a ^ 5) := mul_le_mul_of_nonneg_left h3 (by positivity)
    have h8 : 0 ≤ (1 - a) ^ 2 * (5 + 4 * a + 3 * a ^ 2 + 10 * a ^ 3 + 5 * a ^ 4) := by positivity
    nlinarith
  have h9 := nonneg_of_mul_nonneg_right h6 h4
  linarith

/-- types B, C+: `|Ph| > 1` -/
theorem S1 (hu : 0 < u) : 1 < a ^ 2 + b ^ 2 := by
  have h1 := h.I5
  by_contra h2
  push Not at h2
  have h3 : (a ^ 2 + b ^ 2) ^ 3 ≤ 1 := pow_le_one₀ h.S_pos.le h2
  nlinarith [sq_nonneg (u * t)]

theorem p_lt (hS : 1 < a ^ 2 + b ^ 2) : 1 - x * W < K := by
  have h1 := h.Np
  have hK := h.hK
  by_contra h2
  push Not at h2
  have h3 : (a ^ 2 + b ^ 2) ^ 2 * K ≤ (a ^ 2 + b ^ 2) ^ 2 * (1 - x * W) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  have h4 : K * (a ^ 2 + b ^ 2) < K * (a ^ 2 + b ^ 2) ^ 2 := by
    apply mul_lt_mul_of_pos_left _ hK
    nlinarith
  nlinarith [mul_nonneg hK.le (sq_nonneg b)]

/-- circle condition (`x`, `W` real) -/
theorem circ : (a ^ 2 + b ^ 2) ^ 2 ≤ K * a ^ 2 := by
  have h1 : 0 ≤ (a ^ 2 + b ^ 2) ^ 4 * ((x + W) ^ 2 - 4 * (x * W)) := by
    apply mul_nonneg (by positivity)
    nlinarith [sq_nonneg (x - W)]
  have h2 : (a ^ 2 + b ^ 2) ^ 4 * ((x + W) ^ 2 - 4 * (x * W)) = 4 * ((K * a ^ 2 - (a ^ 2 + b ^ 2) ^ 2) * (K * b ^ 2 + (a ^ 2 + b ^ 2) ^ 2)) := by
    linear_combination ((a ^ 2 + b ^ 2) ^ 2 * (x + W) + K * (2 * a * b)) * h.Nq + 4 * (a ^ 2 + b ^ 2) ^ 2 * h.Np
  rw [h2] at h1
  have h3 : 0 < K * b ^ 2 + (a ^ 2 + b ^ 2) ^ 2 := by
    have := h.S_pos
    have := h.hK
    positivity
  have h4 : 0 ≤ K * a ^ 2 - (a ^ 2 + b ^ 2) ^ 2 := by
    by_contra h5
    push Not at h5
    nlinarith [mul_neg_of_neg_of_pos h5 h3]
  linarith

/-- type C+ -/
theorem Cp (ha : a < 0) (hu : 0 < u) (hc : 3 * a ^ 2 < b ^ 2) :
    (-a) * (a ^ 2 + b ^ 2) < 1 ∧ u < 2 ∧ 4 * (-a) ^ 3 < 1 ∧ 4 < K := by
  have hS := h.S_pos
  have hS1 := h.S1 hu
  have h1 := h.I3
  have h2 := mul_pos hu h.Yr_pos
  have h3 : (-a) * (a ^ 2 + b ^ 2) ^ 2 < b ^ 2 - a ^ 2 := by linarith
  have h4 : (-a) * (a ^ 2 + b ^ 2) < 1 := by
    by_contra h5
    push Not at h5
    nlinarith [mul_le_mul_of_nonneg_right h5 hS.le, sq_nonneg a]
  have h6 : 0 < (-a) ^ 3 := by have : 0 < -a := by linarith
                               positivity
  refine ⟨h4, ?_, ?_, ?_⟩
  · nlinarith [h.c1]
  · nlinarith [mul_pos (neg_pos.mpr ha) (sub_pos.mpr hc)]
  · have h7 := h.circ
    have h8 : 4 * a ^ 2 < a ^ 2 + b ^ 2 := by linarith
    have hK := h.hK
    have h9 : 4 * (a ^ 2 + b ^ 2) ^ 2 < K * (a ^ 2 + b ^ 2) := by nlinarith [mul_lt_mul_of_pos_left h8 hK]
    have h10 : 4 * (a ^ 2 + b ^ 2) < K := by
      by_contra h11
      push Not at h11
      nlinarith [mul_le_mul_of_nonneg_right h11 hS.le]
    linarith

/-- type C-, body on the far side (`Yi > 0`) -/
theorem Cm (ha : a < 0) (hb : b < 0) (hu : u < 0) (hYi : 0 < 2 * a * b - t * (a ^ 2 - b ^ 2)) :
    (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * (-a) ∧ (-a) ^ 3 ≤ 2 ∧ -u ≤ 3 ∧ -u ≤ 2 * (1 - a) := by
  have h1 := h.I4
  have h2 := mul_neg_of_neg_of_pos hu hYi
  have h3 : (a ^ 2 + b ^ 2) ^ 2 + 2 * a < 0 := by
    by_contra h4
    push Not at h4
    nlinarith [mul_nonneg (neg_nonneg.mpr hb.le) h4]
  have hA : 0 < -a := by linarith
  have h5 : (-a) ^ 3 ≤ 2 := by
    by_contra h6
    push Not at h6
    have h7 : (-a) ^ 4 ≤ (a ^ 2 + b ^ 2) ^ 2 := by nlinarith [sq_nonneg (a * b), sq_nonneg (b ^ 2)]
    nlinarith [mul_lt_mul_of_pos_left h6 hA]
  have h8 : -u ≤ 1 + (-a) ^ 3 := by nlinarith [h.c1, mul_nonneg hA.le (sq_nonneg b)]
  refine ⟨by linarith, h5, by linarith, ?_⟩
  have h9 : (-a) ^ 2 ≤ 2 := by
    by_contra h10
    push Not at h10
    have h11 : 1 < -a := by nlinarith
    nlinarith [mul_lt_mul_of_pos_left h10 hA]
  nlinarith [mul_le_mul_of_nonneg_left h9 hA.le]

/-- (Q): type C- -/
theorem Q (ha : a < 0) (hb : b < 0) (hu : u < 0) : -((1 + t ^ 2) * u) ≤ 1 + K * (1 - a) := by
  have hYr := h.Yr_pos
  have hbig := h.Yr_big
  have ht := h.ht
  have hK := h.hK
  have i2 := h.I2
  have i1 := h.I1
  have i6 : (a ^ 2 - b ^ 2 + 2 * a * b * t) ^ 2 + (2 * a * b - t * (a ^ 2 - b ^ 2)) ^ 2 = (1 + t ^ 2) * (a ^ 2 + b ^ 2) ^ 2 := by ring
  have i4 := h.I4
  have hc : 2 * a * b - t * (a ^ 2 - b ^ 2) < 0 → t * (t * (a ^ 2 - b ^ 2) - 2 * a * b) ≤ (1 + t ^ 2) * (a ^ 2 + b ^ 2) ^ 2 := by
    intro hY
    have h1 := mul_pos_of_neg_of_neg hu hY
    have h2 : 0 < (a ^ 2 + b ^ 2) ^ 2 + 2 * a := by
      by_contra h4
      push Not at h4
      nlinarith [mul_nonneg (neg_nonneg.mpr hb.le) (neg_nonneg.mpr h4)]
    have h3 : a ^ 2 ≤ (a ^ 2 + b ^ 2) ^ 2 := by
      rcases le_or_gt (-a) 2 with h5 | h5
      · nlinarith
      · nlinarith [sq_nonneg (a * b), sq_nonneg (b ^ 2), mul_pos_of_neg_of_neg ha ha]
    have h6 : t * (t * (a ^ 2 - b ^ 2) - 2 * a * b) ≤ t ^ 2 * a ^ 2 := by
      nlinarith [mul_nonneg (mul_pos_of_neg_of_neg ha hb).le ht.le, mul_nonneg (sq_nonneg t) (sq_nonneg b)]
    have h7 : t ^ 2 * a ^ 2 ≤ t ^ 2 * (a ^ 2 + b ^ 2) ^ 2 := mul_le_mul_of_nonneg_left h3 (sq_nonneg t)
    nlinarith [sq_nonneg (a ^ 2 + b ^ 2)]
  generalize hR : a ^ 2 - b ^ 2 + 2 * a * b * t = R at *
  generalize hI : 2 * a * b - t * (a ^ 2 - b ^ 2) = I at *
  generalize hN : (1 + t ^ 2) * (a ^ 2 + b ^ 2) ^ 2 = N at *
  have hRK : R < K := by
    by_contra h1
    push Not at h1
    nlinarith [sq_nonneg I, mul_le_mul_of_nonneg_right h1 hYr.le]
  rcases le_or_gt 0 I with hI0 | hI0
  · nlinarith [mul_nonneg (neg_nonneg.mpr hb.le) hI0, mul_nonneg (neg_nonneg.mpr ha.le) (sub_nonneg.mpr hRK.le)]
  · have h1 := hc hI0
    have h2 : t * (t * (a ^ 2 - b ^ 2) - 2 * a * b) = t * (-I) := by rw [← hI]; ring
    rw [h2] at h1
    -- multiply by R > 0
    have h3 : R * (-((1 + t ^ 2) * u)) ≤ R * (1 + K * (1 - a)) := by
      have h4 : R * (-((1 + t ^ 2) * u)) = R + (-a) * (R ^ 2 + I ^ 2) + t * (-I) := by
        have e1 : (1 + t ^ 2) * u = a * R - b * I - 1 := by linarith
        have e2 : b * R = -t - a * I := by linarith
        rw [e1]
        linear_combination I * e2
      rw [h4, i6]
      nlinarith [mul_le_mul_of_nonneg_left hbig.le (neg_nonneg.mpr ha.le)]
    exact le_of_mul_le_mul_left h3 hYr

/-- type C- with `Re Ph^-2 > 1` -/
theorem Cr (ha : a < 0) (hb : b < 0) (hp : K < 1 - x * W) : (-u) * t < 1 ∧ -u < 2 ∧ t ≤ 1 := by
  have hS := h.S_pos
  have hK := h.hK
  have ht := h.ht
  have h1 := h.Np
  have h2 : (a ^ 2 + b ^ 2) ^ 2 < a ^ 2 - b ^ 2 := by
    have h3 : (a ^ 2 + b ^ 2) ^ 2 * K < (a ^ 2 + b ^ 2) ^ 2 * (1 - x * W) := mul_lt_mul_of_pos_left hp (by positivity)
    rw [h1] at h3
    nlinarith
  have h4 : a ^ 2 + b ^ 2 < 1 := by
    by_contra h5
    push Not at h5
    nlinarith [mul_le_mul_of_nonneg_right h5 hS.le, sq_nonneg b]
  have h6 : (a ^ 2 + b ^ 2) ^ 3 < 1 := pow_lt_one₀ hS.le h4 (by norm_num)
  rw [h.I5] at h6
  have hA : 0 < -a := by linarith
  have hB : 0 < -b := by linarith
  have h7 : (-u) * t < 1 := by nlinarith [sq_nonneg (1 + u), sq_nonneg (u * t + 1)]
  have h8 : -u < 2 := by nlinarith [sq_nonneg (u * t)]
  refine ⟨h7, h8, ?_⟩
  have hA1 : -a < 1 := by nlinarith [sq_nonneg b]
  have hBA : -b < -a := by nlinarith
  have hAB : 4 * ((-a) * (-b)) ≤ 1 := by
    have h9 : 4 * (((-a) * (-b)) * (a ^ 2 - b ^ 2)) ≤ (a ^ 2 + b ^ 2) ^ 2 := by nlinarith [sq_nonneg (a ^ 2 - b ^ 2 - 2 * a * b)]
    have h10 : 0 < a ^ 2 - b ^ 2 := by nlinarith
    by_contra h11
    push Not at h11
    nlinarith [mul_lt_mul_of_pos_right h11 h10]
  have h12 : (-u) * t ≤ -u := by
    have e1 : (-u) * t = 3 * (-a) ^ 2 * (-b) - (-b) ^ 3 := by linear_combination h.c2
    have e2 : -u = 1 + (-a) ^ 3 - 3 * (-a) * (-b) ^ 2 := by linear_combination h.c1
    rw [e1, e2]
    have h13 : 4 * (-a) ^ 2 * (-b) ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hAB hA.le]
    have h14 : 0 ≤ (-a) ^ 3 + (-a) ^ 2 * (-b) - 3 * (-a) * (-b) ^ 2 + (-b) ^ 3 := by
      have : (-a) ^ 3 + (-a) ^ 2 * (-b) - 3 * (-a) * (-b) ^ 2 + (-b) ^ 3 = (-a - -b) * ((-a) ^ 2 + 2 * ((-a) * (-b)) - (-b) ^ 2) := by ring
      rw [this]
      apply mul_nonneg (by linarith)
      nlinarith [mul_pos hA hB]
    nlinarith
  by_contra h15
  push Not at h15
  have hu0 : 0 < -u := by
    by_contra h16
    push Not at h16
    have e1 : (-u) * t = (-b) * (3 * a ^ 2 - b ^ 2) := by linear_combination h.c2
    have : 0 < (-b) * (3 * a ^ 2 - b ^ 2) := mul_pos hB (by nlinarith)
    rw [← e1] at this
    nlinarith [mul_nonneg (neg_nonneg.mpr h16) ht.le]
  nlinarith [mul_lt_mul_of_pos_left h15 hu0]

end Bd

end KS
