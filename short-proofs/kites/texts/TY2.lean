import TY1

set_option autoImplicit false

/-!
# TY2.lean: the pair of axis bodies in the frame `T = -t < 0`, `x2 > x3 > 0`: exact relations
-/

namespace KS

structure Pr (m n pi g t u v a2 b2 a3 b3 x2 x3 W2 W3 : ℝ) : Prop where
  hm : 0 < m
  hn : 0 < n
  ht : 0 < t
  hu : u ≠ 0
  hv : v ≠ 0
  ht0 : pi ^ 3 - 1 ≠ 0
  ht3 : g ^ 3 - 1 ≠ 0
  c2r : a2 ^ 3 - 3 * a2 * b2 ^ 2 = 1 + u
  c2i : 3 * a2 ^ 2 * b2 - b2 ^ 3 = u * t
  c3r : a3 ^ 3 - 3 * a3 * b3 ^ 2 = 1 + v
  c3i : 3 * a3 ^ 2 * b3 - b3 ^ 3 = v * t
  htt : (pi ^ 3 - 1) * (g ^ 3 - 1) = u * v * (1 + t ^ 2)
  d2r : (a2 ^ 2 - b2 ^ 2) * (1 - x2 * W2) + 2 * a2 * b2 * (x2 + W2) = 4 * pi ^ 2
  d2i : 2 * a2 * b2 * (1 - x2 * W2) = (a2 ^ 2 - b2 ^ 2) * (x2 + W2)
  d3r : (a3 ^ 2 - b3 ^ 2) * (1 - x3 * W3) + 2 * a3 * b3 * (x3 + W3) = 4 * pi ^ 2
  d3i : 2 * a3 * b3 * (1 - x3 * W3) = (a3 ^ 2 - b3 ^ 2) * (x3 + W3)
  d23 : g ^ 2 * ((x2 - x3) * (W3 - W2)) = 4 * pi ^ 2
  f2z : 2 * u * (x2 - t) + n * (g ^ 3 - 1) * (x2 - x3) = 0
  f2w : 2 * u * (W2 - t) + n * (g ^ 3 - 1) * (W2 - W3) = 0
  f3z : 2 * v * (x3 - t) - m * (g ^ 3 - 1) * (x2 - x3) = 0
  f3w : 2 * v * (W3 - t) - m * (g ^ 3 - 1) * (W2 - W3) = 0
  hx : x3 < x2
  hx3 : 0 < x3
  hH : 1 + 2 * m + 2 * n + m * n < pi + 2 * m * a2 + 2 * n * a3 + m * n * g

theorem cube_lt {y : ℝ} (h : y ^ 3 - 1 < 0) : y < 1 := by
  by_contra h1
  push Not at h1
  nlinarith [one_le_pow₀ h1 (n := 3)]

theorem cube_gt {y : ℝ} (h : 0 < y ^ 3 - 1) : 1 < y := by
  by_contra h1
  push Not at h1
  nlinarith [sq_nonneg (y + 1 / 2), mul_nonneg (sub_nonneg.mpr h1) (by positivity : (0 : ℝ) ≤ (y + 1 / 2) ^ 2 + 3 / 4)]

namespace Pr

variable {m n pi g t u v a2 b2 a3 b3 x2 x3 W2 W3 : ℝ} (h : Pr m n pi g t u v a2 b2 a3 b3 x2 x3 W2 W3)
include h

theorem hK : 0 < 4 * pi ^ 2 := by
  by_contra h1
  push Not at h1
  have h2 : 4 * pi ^ 2 = 0 := le_antisymm h1 (by positivity)
  have e1 := h.d2r
  have e2 := h.d2i
  rw [h2] at e1
  have e3 : ((a2 ^ 2 + b2 ^ 2) ^ 2) * ((1 + x2 ^ 2) * (1 + W2 ^ 2)) = 0 := by
    linear_combination ((a2 ^ 2 - b2 ^ 2) * (1 - x2 * W2) + 2 * a2 * b2 * (x2 + W2)) * e1 + (2 * a2 * b2 * (1 - x2 * W2) - (a2 ^ 2 - b2 ^ 2) * (x2 + W2)) * e2
  have e4 : 0 < (1 + x2 ^ 2) * (1 + W2 ^ 2) := by positivity
  have e5 : (a2 ^ 2 + b2 ^ 2) ^ 2 = 0 := (mul_eq_zero.mp e3).resolve_right e4.ne'
  have e6 : a2 ^ 2 + b2 ^ 2 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp e5
  have ha : a2 = 0 := by nlinarith [sq_nonneg a2, sq_nonneg b2]
  have hb : b2 = 0 := by nlinarith [sq_nonneg a2, sq_nonneg b2]
  have e7 := h.c2r
  have e8 := h.c2i
  rw [ha, hb] at e7 e8
  have e9 : u = -1 := by linarith
  rw [e9] at e8
  have := h.ht
  linarith

theorem hL : 0 < x2 - x3 := sub_pos.mpr h.hx

theorem hD : 0 < W3 - W2 := by
  have h1 := h.hK
  rw [← h.d23] at h1
  have h2 : 0 < (x2 - x3) * (W3 - W2) := by
    by_contra h3
    push Not at h3
    nlinarith [mul_nonneg (sq_nonneg g) (neg_nonneg.mpr h3)]
  exact pos_l h2 h.hL

theorem XY2 : (x2 - t) * (W2 - t) < 0 := by
  have h1 : (2 * u) ^ 2 * ((x2 - t) * (W2 - t)) = -((n * (g ^ 3 - 1)) ^ 2 * ((x2 - x3) * (W3 - W2))) := by
    linear_combination (2 * u * (W2 - t)) * h.f2z - (n * (g ^ 3 - 1) * (x2 - x3)) * h.f2w
  have h2 : 0 < (n * (g ^ 3 - 1)) ^ 2 * ((x2 - x3) * (W3 - W2)) := by
    have := mul_ne_zero h.hn.ne' h.ht3
    have := mul_pos h.hL h.hD
    positivity
  have h3 : 0 < (2 * u) ^ 2 := by have := h.hu; positivity
  exact neg_l (by linarith) h3

theorem XY3 : (x3 - t) * (W3 - t) < 0 := by
  have h1 : (2 * v) ^ 2 * ((x3 - t) * (W3 - t)) = -((m * (g ^ 3 - 1)) ^ 2 * ((x2 - x3) * (W3 - W2))) := by
    linear_combination (2 * v * (W3 - t)) * h.f3z + (m * (g ^ 3 - 1) * (x2 - x3)) * h.f3w
  have h2 : 0 < (m * (g ^ 3 - 1)) ^ 2 * ((x2 - x3) * (W3 - W2)) := by
    have := mul_ne_zero h.hm.ne' h.ht3
    have := mul_pos h.hL h.hD
    positivity
  have h3 : 0 < (2 * v) ^ 2 := by have := h.hv; positivity
  exact neg_l (by linarith) h3

/-- the ray: `X2 Y3 = X3 Y2` -/
theorem ray : (x2 - t) * (W3 - t) = (x3 - t) * (W2 - t) := by
  have h1 : (4 * (u * v)) * ((x2 - t) * (W3 - t) - (x3 - t) * (W2 - t)) = 0 := by
    linear_combination (2 * v * (W3 - t)) * h.f2z - (n * (g ^ 3 - 1) * (x2 - x3)) * h.f3w - (2 * v * (x3 - t)) * h.f2w + (n * (g ^ 3 - 1) * (W2 - W3)) * h.f3z
  have h2 : (4 * (u * v)) ≠ 0 := by have := h.hu; have := h.hv; positivity
  have h3 := (mul_eq_zero.mp h1).resolve_left h2
  linarith

theorem B2 : Bd t (4 * pi ^ 2) a2 b2 u x2 W2 := ⟨h.ht, h.hK, h.hu, h.c2r, h.c2i, h.d2r, h.d2i, h.XY2⟩

theorem B3 : Bd t (4 * pi ^ 2) a3 b3 v x3 W3 := ⟨h.ht, h.hK, h.hv, h.c3r, h.c3i, h.d3r, h.d3i, h.XY3⟩

theorem r3 : 2 * (pi ^ 3 - 1) * (x3 - t) = m * (x2 - x3) * u * (1 + t ^ 2) := by
  have h1 : v * (2 * (pi ^ 3 - 1) * (x3 - t) - m * (x2 - x3) * u * (1 + t ^ 2)) = 0 := by
    linear_combination (pi ^ 3 - 1) * h.f3z + m * (x2 - x3) * h.htt
  have h3 := (mul_eq_zero.mp h1).resolve_left h.hv
  linarith

theorem r2 : 2 * (pi ^ 3 - 1) * (x2 - t) = -(n * (x2 - x3) * v * (1 + t ^ 2)) := by
  have h1 : u * (2 * (pi ^ 3 - 1) * (x2 - t) + n * (x2 - x3) * v * (1 + t ^ 2)) = 0 := by
    linear_combination (pi ^ 3 - 1) * h.f2z - n * (x2 - x3) * h.htt
  have h3 := (mul_eq_zero.mp h1).resolve_left h.hu
  linarith

theorem r1 : (1 + t ^ 2) * (m * u + n * v) = -2 * (pi ^ 3 - 1) := by
  have h1 : (x2 - x3) * ((1 + t ^ 2) * (m * u + n * v) + 2 * (pi ^ 3 - 1)) = 0 := by
    linear_combination h.r2 - h.r3
  have h3 := (mul_eq_zero.mp h1).resolve_left h.hL.ne'
  linarith

/-- the virial identity -/
theorem vir : 4 * pi ^ 2 * (pi + 2 * m * a2 + 2 * n * a3 + m * n * g) =
    4 + 2 * m * (1 - x2 * W2) + 2 * n * (1 - x3 * W3) + m * n * ((x2 - x3) * (W3 - W2)) := by
  linear_combination 2 * m * h.B2.Ka + 2 * n * h.B3.Ka + 2 * h.r1 - m * (W2 - t) * h.f2z - n * (W3 - t) * h.f3z - m * n * g * h.d23

/-- HoldC in the second form -/
theorem H0 : 4 * pi ^ 2 * (1 + 2 * m + 2 * n + m * n) < 4 + 2 * m * (1 - x2 * W2) + 2 * n * (1 - x3 * W3) + m * n * ((x2 - x3) * (W3 - W2)) := by
  rw [← h.vir]
  exact mul_lt_mul_of_pos_left h.hH h.hK

theorem gx2 : (x2 - t) * (W3 - W2) = (t - W2) * (x2 - x3) := by linear_combination h.ray
theorem gx3 : (x3 - t) * (W3 - W2) = (t - W3) * (x2 - x3) := by linear_combination h.ray

/-! signs -/
theorem s3p (hu : 0 < u) : 0 < (pi ^ 3 - 1) * (x3 - t) := by
  have h1 := h.r3
  have h2 : 0 < m * (x2 - x3) * u * (1 + t ^ 2) := by have := h.hm; have := h.hL; positivity
  linarith
theorem s3n (hu : u < 0) : (pi ^ 3 - 1) * (x3 - t) < 0 := by
  have h1 := h.r3
  have h2 : 0 < m * (x2 - x3) * (-u) * (1 + t ^ 2) := by have := h.hm; have := h.hL; have : 0 < -u := by linarith
                                                         positivity
  linarith
theorem s2p (hv : 0 < v) : (pi ^ 3 - 1) * (x2 - t) < 0 := by
  have h1 := h.r2
  have h2 : 0 < n * (x2 - x3) * v * (1 + t ^ 2) := by have := h.hn; have := h.hL; positivity
  linarith
theorem s2n (hv : v < 0) : 0 < (pi ^ 3 - 1) * (x2 - t) := by
  have h1 := h.r2
  have h2 : 0 < n * (x2 - x3) * (-v) * (1 + t ^ 2) := by have := h.hn; have := h.hL; have : 0 < -v := by linarith
                                                         positivity
  linarith

theorem X2ne : x2 - t ≠ 0 := by
  intro h1; have := h.XY2; rw [h1, zero_mul] at this; exact lt_irrefl _ this
theorem X3ne : x3 - t ≠ 0 := by
  intro h1; have := h.XY3; rw [h1, zero_mul] at this; exact lt_irrefl _ this
theorem hx2 : 0 < x2 := lt_trans h.hx3 h.hx

/-- a body with `a > 0` is on the side `X > 0` -/
theorem X2pos (ha : 0 < a2) : 0 < x2 - t := by
  rcases lt_or_gt_of_ne h.X2ne with h1 | h1
  · exact absurd (h.B2.neg_type h.hx2 (by linarith)).1 (not_lt.mpr ha.le)
  · exact h1
theorem X3pos (ha : 0 < a3) : 0 < x3 - t := by
  rcases lt_or_gt_of_ne h.X3ne with h1 | h1
  · exact absurd (h.B3.neg_type h.hx3 (by linarith)).1 (not_lt.mpr ha.le)
  · exact h1

theorem t3sign_p (h1 : 0 < (pi ^ 3 - 1) * (u * v)) : 1 < g := by
  apply cube_gt
  have h2 : 0 < (pi ^ 3 - 1) ^ 2 * (g ^ 3 - 1) := by
    have : (pi ^ 3 - 1) ^ 2 * (g ^ 3 - 1) = (pi ^ 3 - 1) * (u * v) * (1 + t ^ 2) := by linear_combination (pi ^ 3 - 1) * h.htt
    rw [this]; positivity
  exact pos_l h2 (by have := h.ht0; positivity)
theorem t3sign_n (h1 : (pi ^ 3 - 1) * (u * v) < 0) : g < 1 := by
  apply cube_lt
  have h2 : (pi ^ 3 - 1) ^ 2 * (g ^ 3 - 1) < 0 := by
    have : (pi ^ 3 - 1) ^ 2 * (g ^ 3 - 1) = (pi ^ 3 - 1) * (u * v) * (1 + t ^ 2) := by linear_combination (pi ^ 3 - 1) * h.htt
    rw [this]; exact mul_neg_of_neg_of_pos h1 (by positivity)
  exact neg_l h2 (by have := h.ht0; positivity)

end Pr

end KS
