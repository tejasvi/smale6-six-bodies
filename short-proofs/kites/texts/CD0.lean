import TYPES2

set_option autoImplicit false

/-!
# CD0.lean: the ranges of the chart coordinates, frame `T = -t < 0`
`ta = b2 / (t a2) > -6` for `|Ph02| >= 9/16`, `tb = b3 / (t a3) < 5/16`, `-p/4 <= dk <= 9/4` for `p = |Ph02| < 9/16`. Needs `K < 4`.
-/

namespace KS

/-- small body of type A (`B = -b`, `y = -u`), `p = |Ph| < 9/16` -/
theorem smallA {a B y t p : ℝ} (ha : 0 < a) (hB : 0 < B) (hp : 0 < p) (hp1 : p < 9 / 16) (hpp : p ^ 2 = a ^ 2 + B ^ 2)
    (c1 : a ^ 3 - 3 * a * B ^ 2 = 1 - y) (c2 : 3 * a ^ 2 * B - B ^ 3 = y * t) :
    1 - p ^ 3 ≤ y ∧ y * t ≤ p ^ 3 ∧ a ≤ p ∧ 2 * a * B ≤ p ^ 2 ∧ p ^ 3 < 9 / 50 ∧ y * t ≤ 3 * a ^ 2 * B := by
  have hap : a ≤ p := by nlinarith [sq_nonneg B]
  have h3 : a ^ 3 ≤ p ^ 3 := pow_le_pow_left₀ ha.le hap 3
  have h6 : p ^ 6 = (1 - y) ^ 2 + (y * t) ^ 2 := by
    rw [← c1, ← c2, show p ^ 6 = (p ^ 2) ^ 3 by ring, hpp]; ring
  have hp3 : 0 < p ^ 3 := by positivity
  refine ⟨by nlinarith [mul_pos ha (pow_pos hB 2)], ?_, hap, by nlinarith [sq_nonneg (a - B)], ?_, by nlinarith [pow_pos hB 3]⟩
  · have : (y * t) ^ 2 ≤ (p ^ 3) ^ 2 := by nlinarith [sq_nonneg (1 - y)]
    exact le_of_sq_le_sq this hp3.le
  · have h1 : p ^ 3 < (9 / 16) ^ 3 := pow_lt_pow_left₀ hp1 hp.le (by norm_num)
    exact lt_trans h1 (by norm_num)

/-- `tau_2 > -6`: `x = -tau_2`, `s = t^2`, `z = s x^2` -/
theorem taA {x s z q p2 : ℝ} (hx : 6 ≤ x) (hs : 0 < s) (hz : z = s * x ^ 2) (hq : q = 1 + 3 * x - 3 * z - z * x)
    (h1 : 81 / 1024 * (1 + z) < 1 - z - 2 * s * x) (hp : 81 / 256 ≤ p2) (h2 : p2 ^ 3 * q ^ 2 = (1 + z) ^ 3) : False := by
  have hx0 : 0 < x := by linarith
  have hz0 : 0 < z := by rw [hz]; positivity
  have h3 : z = (s * x) * x := by rw [hz]; ring
  have hsx : 0 < s * x := by positivity
  have h4 : x * (1024 - 81 - (1024 + 81) * z) > 2048 * z := by nlinarith
  have h5 : z < 943 / 1105 := by
    by_contra h; push Not at h; nlinarith
  have h6 : (81 / 256 : ℝ) ^ 3 * q ^ 2 ≤ (1 + z) ^ 3 := by
    rw [← h2]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hp 3) (sq_nonneg q)
  rcases le_or_gt z (7 / 10) with h7 | h7
  · have h8 : 127 / 10 ≤ q := by rw [hq]; nlinarith
    have h9 : (127 / 10 : ℝ) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by norm_num) h8 2
    have h10 : (1 + z) ^ 3 ≤ (17 / 10 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    nlinarith
  · have h8 : 8 < x := by
      by_contra h; push Not at h; nlinarith
    have h9 : 15 ≤ q := by rw [hq]; nlinarith
    have h10 : (15 : ℝ) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by norm_num) h9 2
    have h11 : (1 + z) ^ 3 ≤ (1 + 943 / 1105 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    nlinarith

namespace Bd

variable {t K a b u x W : ℝ} (h : Bd t K a b u x W)
include h

/-- `Yr_big` for `K < 4` in the coordinate `tau = b / (t a)` -/
theorem tau_big (hK : K < 4) {τ : ℝ} (hτ : b = τ * (t * a)) :
    (1 + t ^ 2) * a ^ 2 * (1 + t ^ 2 * τ ^ 2) ^ 2 < 4 * (1 + 2 * t ^ 2 * τ - t ^ 2 * τ ^ 2) := by
  have h1 := h.Yr_big
  have h2 := h.Yr_pos
  have h3 : (1 + t ^ 2) * (a ^ 2 + b ^ 2) ^ 2 < 4 * (a ^ 2 - b ^ 2 + 2 * a * b * t) := lt_of_lt_of_le h1 (by nlinarith)
  have h4 : a ^ 2 * ((1 + t ^ 2) * a ^ 2 * (1 + t ^ 2 * τ ^ 2) ^ 2) < a ^ 2 * (4 * (1 + 2 * t ^ 2 * τ - t ^ 2 * τ ^ 2)) := by
    have e1 : a ^ 2 * ((1 + t ^ 2) * a ^ 2 * (1 + t ^ 2 * τ ^ 2) ^ 2) = (1 + t ^ 2) * (a ^ 2 + b ^ 2) ^ 2 := by rw [hτ]; ring
    have e2 : a ^ 2 * (4 * (1 + 2 * t ^ 2 * τ - t ^ 2 * τ ^ 2)) = 4 * (a ^ 2 - b ^ 2 + 2 * a * b * t) := by rw [hτ]; ring
    rw [e1, e2]; exact h3
  exact lt_of_mul_lt_mul_left h4 (sq_nonneg a)

/-- `a^3 q(tau) = 1` -/
theorem tau_q {τ : ℝ} (hτ : b = τ * (t * a)) : a ^ 3 * (1 - 3 * τ - 3 * t ^ 2 * τ ^ 2 + t ^ 2 * τ ^ 3) = 1 := by
  have h1 := h.c1
  have h2 := h.c2
  have ht := h.ht
  have h3 : t * (a ^ 3 * (1 - 3 * τ - 3 * t ^ 2 * τ ^ 2 + t ^ 2 * τ ^ 3) - 1) = 0 := by
    rw [hτ] at h1 h2
    linear_combination t * h1 - h2
  have h4 := (mul_eq_zero.mp h3).resolve_left ht.ne'
  linarith

/-- type B, `K < 4` : `a < 2`, `tau < 7/24` -/
theorem tbB (hK : K < 4) {τ : ℝ} (hτ : b = τ * (t * a)) (ha : 0 < a) (h0 : 0 < τ) (h1 : 3 * τ < 1) : a < 2 ∧ 24 * τ < 7 := by
  have h2 := h.tau_big hK hτ
  have h3 := h.tau_q hτ
  have ht := h.ht
  have ht2 : 0 < t ^ 2 := by positivity
  have ha2 : a < 2 := by
    by_contra h4
    push Not at h4
    have h5 : 4 ≤ a ^ 2 := by nlinarith
    have h6 : 1 ≤ (1 + t ^ 2 * τ ^ 2) ^ 2 := one_le_pow₀ (by nlinarith [mul_nonneg ht2.le (sq_nonneg τ)])
    have h7 : (1 + t ^ 2) * 4 * 1 ≤ (1 + t ^ 2) * a ^ 2 * (1 + t ^ 2 * τ ^ 2) ^ 2 := by gcongr
    nlinarith [mul_pos ht2 h0, mul_nonneg ht2.le (sq_nonneg τ), mul_pos ht2 (by linarith : 0 < 1 - 3 * τ)]
  refine ⟨ha2, ?_⟩
  have h8 : a ^ 3 < 8 := by
    have := pow_lt_pow_left₀ ha2 ha.le (n := 3) (by norm_num)
    linarith
  have h9 : 1 - 3 * τ - 3 * t ^ 2 * τ ^ 2 + t ^ 2 * τ ^ 3 ≤ 1 - 3 * τ := by
    nlinarith [mul_nonneg ht2.le (sq_nonneg τ), mul_nonneg (mul_nonneg ht2.le (sq_nonneg τ)) (by linarith : 0 ≤ 3 - τ)]
  have h10 : 1 ≤ a ^ 3 * (1 - 3 * τ) := le_trans (le_of_eq h3.symm) (mul_le_mul_of_nonneg_left h9 (by positivity))
  nlinarith [mul_lt_mul_of_pos_right h8 (by linarith : 0 < 1 - 3 * τ)]

/-- type A, `K < 4`, `|Ph| ≥ 9/16` : `tau > -6` -/
theorem taB (hK : K < 4) {τ : ℝ} (hτ : b = τ * (t * a)) (ha : 0 < a) (hp : 81 / 256 ≤ a ^ 2 + b ^ 2) : -6 < τ := by
  by_contra h0
  push Not at h0
  have h2 := h.tau_big hK hτ
  have h3 := h.tau_q hτ
  have ht := h.ht
  have ht2 : 0 < t ^ 2 := by positivity
  have hp' : a ^ 2 + b ^ 2 = a ^ 2 * (1 + t ^ 2 * τ ^ 2) := by rw [hτ]; ring
  have hz : 0 < 1 + t ^ 2 * τ ^ 2 := by positivity
  refine taA (x := -τ) (s := t ^ 2) (z := t ^ 2 * (-τ) ^ 2) (q := 1 + 3 * (-τ) - 3 * (t ^ 2 * (-τ) ^ 2) - t ^ 2 * (-τ) ^ 2 * (-τ)) (p2 := a ^ 2 + b ^ 2)
    (by linarith) ht2 rfl rfl ?_ hp ?_
  · rw [hp'] at hp
    have h4 : 81 / 256 * (1 + t ^ 2 * τ ^ 2) ≤ (1 + t ^ 2) * a ^ 2 * (1 + t ^ 2 * τ ^ 2) ^ 2 := by
      have e1 : 81 / 256 * (1 + t ^ 2 * τ ^ 2) ≤ a ^ 2 * (1 + t ^ 2 * τ ^ 2) * (1 + t ^ 2 * τ ^ 2) := mul_le_mul_of_nonneg_right hp hz.le
      have e2 : 0 ≤ t ^ 2 * (a ^ 2 * (1 + t ^ 2 * τ ^ 2) ^ 2) := by positivity
      nlinarith
    nlinarith
  · have e1 : a ^ 3 * (1 + 3 * (-τ) - 3 * (t ^ 2 * (-τ) ^ 2) - t ^ 2 * (-τ) ^ 2 * (-τ)) = 1 := by linear_combination h3
    rw [hp']
    calc (a ^ 2 * (1 + t ^ 2 * τ ^ 2)) ^ 3 * (1 + 3 * (-τ) - 3 * (t ^ 2 * (-τ) ^ 2) - t ^ 2 * (-τ) ^ 2 * (-τ)) ^ 2
        = (a ^ 3 * (1 + 3 * (-τ) - 3 * (t ^ 2 * (-τ) ^ 2) - t ^ 2 * (-τ) ^ 2 * (-τ))) ^ 2 * (1 + t ^ 2 * τ ^ 2) ^ 3 := by ring
      _ = (1 + t ^ 2 * (-τ) ^ 2) ^ 3 := by rw [e1]; ring

end Bd

end KS
