import TYPES2

set_option autoImplicit false

/-!
# KL0.lean: one-body inequalities for `K < 4` (`pi < 0`)
type A (`B = -b`, `y = -u`, `A = a^2 + B^2`, `J = (a^2 - B^2 - 2 a B t)/A^2`): `y <= 3 (1 - a)` for `J >= 1`, `y (1 + J) <= 6 (1 - a)` for `J <= 1`,
`(1 + t^2) y < 3/2`, an upper bound of `J` on a box. Type B with `om^2 J = 1 + t^2`: `(a - 1)(1 + om + om^2) <= (1 + t^2) v`, `(1 + t^2)((1 + t^2) v + 1)^4 <= om^12`.
-/

namespace KS

theorem A1poly {a A : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hA : 2 - 3 * a + 4 * a ^ 3 ≤ 3 * a * A) : 2 * a ^ 2 ≤ (3 - 2 * a) * A ^ 2 + A := by
  have hq : 0 < 2 - 3 * a + 4 * a ^ 3 := by nlinarith [mul_nonneg (by linarith : 0 ≤ a + 1) (sq_nonneg (2 * a - 1))]
  have h1 : (2 - 3 * a + 4 * a ^ 3) ^ 2 ≤ (3 * a * A) ^ 2 := pow_le_pow_left₀ hq.le hA 2
  have h2 : 0 ≤ (3 - 2 * a) * ((3 * a * A) ^ 2 - (2 - 3 * a + 4 * a ^ 3) ^ 2) := mul_nonneg (by linarith) (by linarith)
  have h3 : 0 ≤ 3 * a * (3 * a * A - (2 - 3 * a + 4 * a ^ 3)) := mul_nonneg (by linarith) (by linarith)
  have h5 : 0 ≤ 16 * a ^ 4 + 24 * a ^ 3 - a + 6 := by have := pow_pos ha0 3; have := pow_pos ha0 4; linarith
  have h4 : 0 ≤ 2 * (1 - a) ^ 3 * (16 * a ^ 4 + 24 * a ^ 3 - a + 6) := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith) 3)) h5
  have h6 : 0 ≤ (9 * a ^ 2) * ((3 - 2 * a) * A ^ 2 + A - 2 * a ^ 2) := by
    have e : (9 * a ^ 2) * ((3 - 2 * a) * A ^ 2 + A - 2 * a ^ 2) = (3 - 2 * a) * ((3 * a * A) ^ 2 - (2 - 3 * a + 4 * a ^ 3) ^ 2) +
        3 * a * (3 * a * A - (2 - 3 * a + 4 * a ^ 3)) + 2 * (1 - a) ^ 3 * (16 * a ^ 4 + 24 * a ^ 3 - a + 6) := by ring
    rw [e]; linarith
  have h7 : 0 < 9 * a ^ 2 := by positivity
  have := (mul_nonneg_iff_of_pos_left h7).mp h6
  linarith

theorem A1poly2 {a A : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hA : 2 - 3 * a + 4 * a ^ 3 ≤ 3 * a * A) (hAa : A ≤ a) :
    2 * a ^ 2 - A ≤ (5 - 5 * a + 4 * a ^ 3 - 3 * a * A) * A ^ 2 := by
  have h3a : 0 < 3 * a := by linarith
  obtain ⟨A1, e1⟩ : ∃ A1 : ℝ, 3 * a * A1 = 2 - 3 * a + 4 * a ^ 3 := ⟨(2 - 3 * a + 4 * a ^ 3) / (3 * a), by rw [mul_comm]; exact div_mul_cancel₀ _ h3a.ne'⟩
  have h1 : A1 ≤ A := le_of_mul_le_mul_left (by rw [e1]; exact hA) h3a
  have h2 : A1 ≤ a := h1.trans hAa
  have f1 := A1poly ha0 ha1 e1.ge
  have f2 : 0 ≤ a * (1 - a) ^ 2 * (1 + a) * (1 + 4 * a) := by positivity
  have h3 : 11 / 20 ≤ a := by
    by_contra h; push Not at h
    have h4 : 3 * a * A1 ≤ 3 * a * a := mul_le_mul_of_nonneg_left h2 h3a.le
    nlinarith [mul_nonneg (by linarith : 0 ≤ a + 11 / 10) (sq_nonneg (a - 11 / 20)), mul_pos ha0 (sub_pos.mpr h)]
  have h5 : 0 ≤ 3 * a * (A + A1 + a) - (5 - 5 * a + 4 * a ^ 3) := by
    have h6 : 3 * a * A1 ≤ 3 * a * A := mul_le_mul_of_nonneg_left h1 h3a.le
    have h7 : 0 ≤ 4 * a ^ 3 + 3 * a ^ 2 - a - 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h3) (by positivity : 0 ≤ a ^ 2), mul_nonneg (sub_nonneg.mpr h3) ha0.le]
    nlinarith
  have h8 : 0 ≤ (a - A1) * ((5 - 5 * a + 4 * a ^ 3 - 3 * a * A) * A ^ 2 - (2 * a ^ 2 - A)) := by
    have e : (a - A1) * ((5 - 5 * a + 4 * a ^ 3 - 3 * a * A) * A ^ 2 - (2 * a ^ 2 - A)) =
        (a - A) * ((5 - 5 * a + 4 * a ^ 3 - 3 * a * A1) * A1 ^ 2 - (2 * a ^ 2 - A1)) + (A - A1) * (a * (1 - a) ^ 2 * (1 + a) * (1 + 4 * a)) +
        (A - A1) * (a - A) * (a - A1) * (3 * a * (A + A1 + a) - (5 - 5 * a + 4 * a ^ 3)) := by ring
    have g1 : 0 ≤ (5 - 5 * a + 4 * a ^ 3 - 3 * a * A1) * A1 ^ 2 - (2 * a ^ 2 - A1) := by rw [e1]; linarith
    rw [e]
    have i1 := mul_nonneg (sub_nonneg.mpr hAa) g1
    have i2 := mul_nonneg (sub_nonneg.mpr h1) f2
    have i3 := mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hAa)) (sub_nonneg.mpr h2)) h5
    linarith
  rcases eq_or_lt_of_le h2 with h9 | h9
  · have h10 : A = a := le_antisymm hAa (by linarith)
    rw [h10]; linarith
  · have := (mul_nonneg_iff_of_pos_left (sub_pos.mpr h9)).mp h8
    linarith

/-- type A: `1 - a` against `y`, `Y = a^2 - B^2 - 2 a B t` -/
theorem A1low {a B y Y : ℝ} (ha : 0 < a) (ha1 : a < 1) (c1 : a ^ 3 - 3 * a * B ^ 2 = 1 - y) (hy : 0 < y)
    (hI3 : y * Y = a ^ 2 - B ^ 2 - a * (a ^ 2 + B ^ 2) ^ 2) (hY : 0 < Y) :
    ((a ^ 2 + B ^ 2) ^ 2 ≤ Y → y ≤ 3 * (1 - a)) ∧ (Y ≤ (a ^ 2 + B ^ 2) ^ 2 → y * ((a ^ 2 + B ^ 2) ^ 2 + Y) ≤ 6 * (1 - a) * (a ^ 2 + B ^ 2) ^ 2) := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = a ^ 2 + B ^ 2 := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  have hA2 : 0 < A ^ 2 := by positivity
  have e1 : y = 1 - 4 * a ^ 3 + 3 * a * A := by rw [hA]; linear_combination c1
  have e2 : y * Y = 2 * a ^ 2 - A - a * A ^ 2 := by rw [hA]; linear_combination hI3
  rw [← hA]
  constructor
  · intro h1
    by_contra h2; push Not at h2
    have h3 := A1poly ha ha1 (A := A) (by linarith)
    have h4 := mul_le_mul_of_nonneg_left h1 hy.le
    have h5 := mul_lt_mul_of_pos_right h2 hA2
    linarith
  · intro h1
    have h4 := mul_le_mul_of_nonneg_left h1 hy.le
    rcases le_total (3 * a * A) (2 - 3 * a + 4 * a ^ 3) with h2 | h2
    · have h5 : y * A ^ 2 ≤ 3 * (1 - a) * A ^ 2 := mul_le_mul_of_nonneg_right (by linarith) hA2.le
      linarith
    · have h6 : A ≤ a := by
        by_contra h7; push Not at h7
        have h8 : 0 < 2 * a ^ 2 - A - a * A ^ 2 := by rw [← e2]; exact mul_pos hy hY
        nlinarith [mul_pos ha (mul_pos (sub_pos.mpr h7) (by linarith : 0 < A + a)), mul_nonneg ha.le (sq_nonneg (a - 1))]
      have h9 := A1poly2 ha ha1 h2 h6
      rw [mul_add, e2, e1]
      linarith

/-- a convex quadratic on an interval -/
theorem cvx {A B C x0 x1 x : ℝ} (hA : 0 ≤ A) (h0 : x0 ≤ x) (h1 : x ≤ x1) (f0 : A * x0 ^ 2 + B * x0 + C ≤ 0) (f1 : A * x1 ^ 2 + B * x1 + C ≤ 0) :
    A * x ^ 2 + B * x + C ≤ 0 := by
  rcases eq_or_lt_of_le (h0.trans h1) with e | e
  · have : x = x0 := le_antisymm (by linarith) h0
    rw [this]; exact f0
  · have h2 : (x1 - x0) * (A * x ^ 2 + B * x + C) ≤ 0 := by
      have i1 := mul_nonneg (sub_nonneg.mpr h1) (neg_nonneg.mpr f0)
      have i2 := mul_nonneg (sub_nonneg.mpr h0) (neg_nonneg.mpr f1)
      have i3 := mul_nonneg hA (mul_nonneg (mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr h1)) (sub_nonneg.mpr e.le))
      linarith
    by_contra h3; push Not at h3
    exact absurd (mul_pos (sub_pos.mpr e) h3) (not_lt.mpr h2)

/-- `B >= th a` on a box -/
theorem upB {a B y t t0 t1 th ea : ℝ} (ha : 0 < a) (h0 : t0 ≤ t) (h1 : t ≤ t1)
    (c1 : a ^ 3 - 3 * a * B ^ 2 = 1 - y) (c2 : 3 * a ^ 2 * B - B ^ 3 = y * t) (hB : 0 < B)
    (hth0 : 0 ≤ th) (hth : th ≤ 17 / 10) (hea : 0 < ea) (he : ea ≤ y * (1 + t ^ 2))
    (u0 : (1 + t0 ^ 2) * (3 * th - th ^ 3) ≤ ea * (t0 * (1 - 3 * th ^ 2) + (3 * th - th ^ 3)))
    (u1 : (1 + t1 ^ 2) * (3 * th - th ^ 3) ≤ ea * (t1 * (1 - 3 * th ^ 2) + (3 * th - th ^ 3))) : th * a ≤ B := by
  have hE : 0 < 1 + t ^ 2 := by positivity
  have hth2 : th ^ 2 ≤ 289 / 100 := by nlinarith
  have hc : 0 ≤ 3 * th - th ^ 3 := by nlinarith [mul_nonneg hth0 (by linarith : 0 ≤ 3 - th ^ 2)]
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = 3 * th - th ^ 3 := ⟨_, rfl⟩
  obtain ⟨d, hdd⟩ : ∃ d : ℝ, d = 1 - 3 * th ^ 2 := ⟨_, rfl⟩
  rw [← hcd] at hc u0 u1
  rw [← hdd] at u0 u1
  have hφ : (1 + t ^ 2) * c ≤ ea * (t * d + c) := by
    have := cvx (A := c) (B := -(ea * d)) (C := c - ea * c) hc h0 h1 (by linarith) (by linarith)
    linarith
  by_contra h2; push Not at h2
  have hr : 0 < th * a - B := by linarith
  have h3 : 0 < 3 * (a + th * B) ^ 2 - (th * a - B) ^ 2 := by
    have i1 : a ≤ a + th * B := by linarith [mul_nonneg hth0 hB.le]
    have i2 : a ^ 2 ≤ (a + th * B) ^ 2 := pow_le_pow_left₀ ha.le i1 2
    have i3 : (th * a - B) ^ 2 ≤ (th * a) ^ 2 := pow_le_pow_left₀ hr.le (by linarith) 2
    have i4 : (th * a) ^ 2 ≤ 289 / 100 * a ^ 2 := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hth2 (sq_nonneg a)
    linarith [pow_pos ha 2]
  have h4 : 0 < c * (a ^ 3 - 3 * a * B ^ 2) - d * (3 * a ^ 2 * B - B ^ 3) := by
    have e : c * (a ^ 3 - 3 * a * B ^ 2) - d * (3 * a ^ 2 * B - B ^ 3) = (th * a - B) * (3 * (a + th * B) ^ 2 - (th * a - B) ^ 2) := by
      rw [hcd, hdd]; ring
    rw [e]; exact mul_pos hr h3
  rw [c1, c2] at h4
  have h5 : 0 ≤ t * d + c := by
    by_contra h6; push Not at h6
    have := mul_neg_of_pos_of_neg hea h6
    have := mul_nonneg hE.le hc
    linarith
  have h7 : ea * (t * d + c) ≤ y * (1 + t ^ 2) * (t * d + c) := mul_le_mul_of_nonneg_right he h5
  have h8 : (1 + t ^ 2) * c ≤ (1 + t ^ 2) * (y * (t * d + c)) := by linarith
  have h9 := le_of_mul_le_mul_left h8 hE
  linarith

/-- `A >= S` on a box -/
theorem upS {a B y t t0 t1 S : ℝ} (ha : 0 < a) (ht0 : 0 ≤ t0) (h0 : t0 ≤ t) (h1 : t ≤ t1)
    (c1 : a ^ 3 - 3 * a * B ^ 2 = 1 - y) (c2 : 3 * a ^ 2 * B - B ^ 3 = y * t)
    (hS : 0 ≤ S) (hS3 : S ^ 3 * (1 + t1 ^ 2) ≤ t0 ^ 2 + (1 - y * (1 + t ^ 2)) ^ 2) : S ≤ a ^ 2 + B ^ 2 := by
  have ht : 0 ≤ t := ht0.trans h0
  have hE : 0 < 1 + t ^ 2 := by positivity
  have hA0 : 0 < a ^ 2 + B ^ 2 := by positivity
  have hA3 : (a ^ 2 + B ^ 2) ^ 3 * (1 + t ^ 2) = t ^ 2 + (1 - y * (1 + t ^ 2)) ^ 2 := by
    have e : (a ^ 2 + B ^ 2) ^ 3 = (1 - y) ^ 2 + (y * t) ^ 2 := by rw [← c1, ← c2]; ring
    rw [e]; ring
  have i0 : t ^ 2 ≤ t1 ^ 2 := pow_le_pow_left₀ ht h1 2
  have i1 : S ^ 3 * (1 + t ^ 2) ≤ S ^ 3 * (1 + t1 ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have i2 : t0 ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ ht0 h0 2
  have i3 : S ^ 3 * (1 + t ^ 2) ≤ (a ^ 2 + B ^ 2) ^ 3 * (1 + t ^ 2) := by rw [hA3]; linarith
  exact le_of_pow_le_pow_left₀ (by norm_num) hA0.le (le_of_mul_le_mul_right i3 hE)

/-- upper bound of `J2` on a box -/
theorem upJ {a B t t0 th S j : ℝ} (ha : 0 < a) (ht0 : 0 ≤ t0) (h0 : t0 ≤ t) (hB : 0 < B) (hth0 : 0 ≤ th) (hthB : th * a ≤ B)
    (hS : 0 ≤ S) (hSA : S ≤ a ^ 2 + B ^ 2) (hj : 0 ≤ j) (u3 : 1 - th ^ 2 - 2 * th * t0 ≤ j * (1 + th ^ 2) * S) :
    a ^ 2 - B ^ 2 - 2 * a * B * t ≤ j * (a ^ 2 + B ^ 2) ^ 2 := by
  have hA0 : 0 < a ^ 2 + B ^ 2 := by positivity
  have hB2 : th ^ 2 * a ^ 2 ≤ B ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg hth0 ha.le) hthB 2
  have hBt : th * a * t0 ≤ B * t := mul_le_mul hthB h0 ht0 hB.le
  have n1 : a ^ 2 - B ^ 2 - 2 * a * B * t ≤ a ^ 2 * (1 - th ^ 2 - 2 * th * t0) := by
    have := mul_le_mul_of_nonneg_left hBt ha.le
    linarith
  have n2 : a ^ 2 * (j * (1 + th ^ 2) * S) ≤ j * (a ^ 2 + B ^ 2) ^ 2 := by
    have i1 : a ^ 2 * (1 + th ^ 2) ≤ a ^ 2 + B ^ 2 := by linarith
    have i2 : (a ^ 2 * (1 + th ^ 2)) * S ≤ (a ^ 2 + B ^ 2) * (a ^ 2 + B ^ 2) := mul_le_mul i1 hSA hS hA0.le
    have := mul_le_mul_of_nonneg_left i2 hj
    linarith
  have n3 : a ^ 2 * (1 - th ^ 2 - 2 * th * t0) ≤ a ^ 2 * (j * (1 + th ^ 2) * S) := mul_le_mul_of_nonneg_left u3 (sq_nonneg a)
  linarith

namespace Bd

variable {t K a b u x W : ℝ} (h : Bd t K a b u x W)
include h

/-- type A: `(1 + t^2) y < 3/2` -/
theorem eta32 (ha : 0 < a) (hb : b < 0) : -((1 + t ^ 2) * u) < 3 / 2 := by
  have hY := h.Yr_pos
  have hS := h.S_pos
  have e : a * (-((1 + t ^ 2) * u)) = a + -b * t - (a ^ 2 - b ^ 2 + 2 * a * b * t) * (a ^ 2 + b ^ 2) := by
    linear_combination (a - b * t) * h.c1 + (a * t + b) * h.c2
  have h1 : a * (-((1 + t ^ 2) * u)) < a * (3 / 2) := by
    have h2 : 0 < (a ^ 2 - b ^ 2 + 2 * a * b * t) * (a ^ 2 + b ^ 2) := mul_pos hY hS
    have h3 : 2 * (a * (-b * t)) < a * a := by nlinarith [sq_nonneg b]
    have h4 : 2 * (-b * t) < a := by
      have : a * (2 * (-b * t)) < a * a := by linarith
      exact lt_of_mul_lt_mul_left this ha.le
    rw [e]; linarith
  exact lt_of_mul_lt_mul_left h1 ha.le

/-- type B: `Re Ph03 - 1` against `v` -/
theorem A2 (ha : 0 < a) (hb : 0 < b) (hba : 3 * b < t * a) (hu : 0 < u) {w : ℝ}
    (hJ : w ^ 2 * (a ^ 2 - b ^ 2 + 2 * a * b * t) = (1 + t ^ 2) * (a ^ 2 + b ^ 2) ^ 2) : (a - 1) * (1 + w + w ^ 2) ≤ (1 + t ^ 2) * u := by
  have ht := h.ht
  have hY := h.Yr_pos
  have hab := mul_pos ha hb
  have ha1 : 1 < a := by
    by_contra h1; push Not at h1
    have : a ^ 3 ≤ 1 := pow_le_one₀ ha.le h1
    nlinarith [h.c1, mul_pos ha (pow_pos hb 2)]
  obtain ⟨Y, hYd⟩ : ∃ Y : ℝ, Y = a ^ 2 - b ^ 2 + 2 * a * b * t := ⟨_, rfl⟩
  obtain ⟨I, hId⟩ : ∃ I : ℝ, I = t * (a ^ 2 - b ^ 2) - 2 * a * b := ⟨_, rfl⟩
  have e1 : a * I = t + b * Y := by rw [hId, hYd]; linear_combination -h.I1
  have e2 : a * Y + b * I = 1 + (1 + t ^ 2) * u := by rw [hId, hYd]; linear_combination h.I2
  have e3 : w ^ 2 * Y = Y ^ 2 + I ^ 2 := by rw [hYd, hJ, hId]; ring
  rw [← hYd] at hY
  have hI0 : 0 < I := by
    have : 0 < a * I := by rw [e1]; positivity
    exact pos_l this ha
  have hI1 : I ≤ t * a ^ 2 := by rw [hId]; nlinarith [mul_pos ht (pow_pos hb 2)]
  have s4 : a * (a ^ 3 - 1) * I ≤ (a ^ 3 + 2) * (b * Y) := by
    have i1 : t * (a ^ 3 - 1) ≤ 3 * (b * Y) := by
      have e : t * (a ^ 3 - 1) = 3 * a ^ 2 * b - b ^ 3 + 3 * a * b ^ 2 * t := by linear_combination t * h.c1 - h.c2
      rw [e, hYd]; nlinarith [mul_pos (pow_pos hb 2) (by linarith : 0 < 3 * (t * a) - 2 * b)]
    have e : a * (a ^ 3 - 1) * I = (a ^ 3 - 1) * t + (a ^ 3 - 1) * (b * Y) := by linear_combination (a ^ 3 - 1) * e1
    rw [e]; linarith
  -- the main number
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = Y * (a + 1) * (2 * a * b * t - b ^ 2) + 2 * a * b * I * Y - (a - 1) * (2 * a + 1) * I ^ 2 := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by
    have hc : 0 < a * (1 + a + a ^ 2) := by positivity
    have i1 : (a - 1) * (2 * a + 1) * I ^ 2 * (a * (1 + a + a ^ 2)) ≤ (2 * a + 1) * I * ((a ^ 3 + 2) * (b * Y)) := by
      have e : (a - 1) * (2 * a + 1) * I ^ 2 * (a * (1 + a + a ^ 2)) = (2 * a + 1) * I * (a * (a ^ 3 - 1) * I) := by ring
      rw [e]; exact mul_le_mul_of_nonneg_left s4 (by positivity)
    have i2 : 0 ≤ a * (a + 1) * (1 + a + a ^ 2) * (2 * a * t - b) + I * (a ^ 3 + 2 * a ^ 2 - 4 * a - 2) := by
      have j1 : 5 / 3 * (a * t) ≤ 2 * a * t - b := by linarith
      have j2 : -3 ≤ a ^ 3 + 2 * a ^ 2 - 4 * a - 2 := by nlinarith [mul_pos (sub_pos.mpr ha1) (sub_pos.mpr ha1), mul_pos ha (sub_pos.mpr ha1)]
      have j3 : -(3 * (t * a ^ 2)) ≤ I * (a ^ 3 + 2 * a ^ 2 - 4 * a - 2) := by nlinarith [mul_le_mul_of_nonneg_left j2 hI0.le]
      have j4 : a * 6 ≤ a * (a + 1) * (1 + a + a ^ 2) := by
        have : 6 ≤ (a + 1) * (1 + a + a ^ 2) := by nlinarith
        nlinarith
      have j5 : a * 6 * (5 / 3 * (a * t)) ≤ a * (a + 1) * (1 + a + a ^ 2) * (2 * a * t - b) := mul_le_mul j4 j1 (by positivity) (by positivity)
      have : 0 < t * a ^ 2 := by positivity
      linarith
    have i3 : 0 ≤ (a * (1 + a + a ^ 2)) * T := by
      have e : (a * (1 + a + a ^ 2)) * T = b * Y * (a * (a + 1) * (1 + a + a ^ 2) * (2 * a * t - b) + I * (a ^ 3 + 2 * a ^ 2 - 4 * a - 2)) +
          ((2 * a + 1) * I * ((a ^ 3 + 2) * (b * Y)) - (a - 1) * (2 * a + 1) * I ^ 2 * (a * (1 + a + a ^ 2))) := by rw [hT]; ring
      rw [e]
      have := mul_nonneg (mul_pos hb hY).le i2
      linarith
    exact (mul_nonneg_iff_of_pos_left hc).mp i3
  have k1 : (a - 1) * Y * (2 * a * w) ≤ (a - 1) * Y * (w ^ 2 + a ^ 2) := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (w - a)]) (mul_nonneg (by linarith) hY.le)
  have k2 : 0 ≤ (2 * a * Y) * ((1 + t ^ 2) * u - (a - 1) * (1 + w + w ^ 2)) := by
    have e : (2 * a * Y) * ((1 + t ^ 2) * u - (a - 1) * (1 + w + w ^ 2)) = T + ((a - 1) * Y * (w ^ 2 + a ^ 2) - (a - 1) * Y * (2 * a * w)) := by
      have e4 : Y = a ^ 2 + (2 * a * b * t - b ^ 2) := by rw [hYd]; ring
      have e5 : (1 + t ^ 2) * u = a * Y + b * I - 1 := by linarith
      rw [e5, hT]
      linear_combination (-(a - 1) * (2 * a + 1)) * e3 + (Y * (a + 1)) * e4
    rw [e]; linarith
  have := (mul_nonneg_iff_of_pos_left (by positivity : 0 < 2 * a * Y)).mp k2
  linarith

/-- size of `v` against `om` -/
theorem RB {w : ℝ} (hJ : w ^ 2 * (a ^ 2 - b ^ 2 + 2 * a * b * t) = (1 + t ^ 2) * (a ^ 2 + b ^ 2) ^ 2) :
    (1 + t ^ 2) * ((1 + t ^ 2) * u + 1) ^ 4 ≤ w ^ 12 := by
  have hY := h.Yr_pos
  have hS := h.S_pos
  obtain ⟨S, hSd⟩ : ∃ S : ℝ, S = a ^ 2 + b ^ 2 := ⟨_, rfl⟩
  obtain ⟨Y, hYd⟩ : ∃ Y : ℝ, Y = a ^ 2 - b ^ 2 + 2 * a * b * t := ⟨_, rfl⟩
  have hE : 0 < 1 + t ^ 2 := by positivity
  have e0 : Y ^ 2 ≤ (1 + t ^ 2) * S ^ 2 := by
    have : (1 + t ^ 2) * S ^ 2 = Y ^ 2 + (t * (a ^ 2 - b ^ 2) - 2 * a * b) ^ 2 := by rw [hSd, hYd]; ring
    rw [this]; linarith [sq_nonneg (t * (a ^ 2 - b ^ 2) - 2 * a * b)]
  rw [← hYd, ← hSd] at hJ
  rw [← hYd] at hY
  rw [← hSd] at hS
  have hES : 0 < (1 + t ^ 2) * S ^ 2 := by positivity
  have e1 : (1 + t ^ 2) * S ^ 2 ≤ w ^ 4 := by
    have i1 : (1 + t ^ 2) * S ^ 2 * ((1 + t ^ 2) * S ^ 2) ≤ w ^ 4 * ((1 + t ^ 2) * S ^ 2) := by
      calc (1 + t ^ 2) * S ^ 2 * ((1 + t ^ 2) * S ^ 2) = (w ^ 2 * Y) ^ 2 := by rw [hJ]; ring
        _ = w ^ 4 * Y ^ 2 := by ring
        _ ≤ w ^ 4 * ((1 + t ^ 2) * S ^ 2) := mul_le_mul_of_nonneg_left e0 (by positivity)
    exact le_of_mul_le_mul_right i1 hES
  have e2 : (1 + t ^ 2) * S ^ 3 = ((1 + t ^ 2) * u + 1) ^ 2 + t ^ 2 := by
    rw [hSd, h.I5]; ring
  have e3 : ((1 + t ^ 2) * u + 1) ^ 2 ≤ (1 + t ^ 2) * S ^ 3 := by rw [e2]; linarith [sq_nonneg t]
  calc (1 + t ^ 2) * ((1 + t ^ 2) * u + 1) ^ 4 = (1 + t ^ 2) * (((1 + t ^ 2) * u + 1) ^ 2) ^ 2 := by ring
    _ ≤ (1 + t ^ 2) * ((1 + t ^ 2) * S ^ 3) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) e3 2) hE.le
    _ = ((1 + t ^ 2) * S ^ 2) ^ 3 := by ring
    _ ≤ (w ^ 4) ^ 3 := pow_le_pow_left₀ hES.le e1 3
    _ = w ^ 12 := by ring

end Bd

end KS
