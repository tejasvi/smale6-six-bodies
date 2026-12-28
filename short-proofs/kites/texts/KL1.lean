import KL0

set_option autoImplicit false

/-!
# KL1.lean: `pi <= -1` in reduced form and the tests on a cell
`P = -pi`, `y = -u`, `Ph02 = a -+ i B`, `s = rho / g` with `rho = X3 / L`, `(1 + t^2) z^2 = 1 + t^2 + 4 P^2 s^2` (so `Re h3 (1 + i T) = (1 + t^2) z^2 / K`), `nu = 1/g + s`.
Cell: `t0 <= t <= t1`, `P0 <= P <= P1`, `f^4 <= 1 + t0^2`, `1 + t1^2 <= hh^2`, `q` bounds `y (1 + t^2) / (1 + P^3)`.
-/

namespace KS

structure Rd (t P y a B v g s z : ℝ) : Prop where
  ht : 0 < t
  hP : 1 ≤ P
  hE : 1 + t ^ 2 ≤ 4 * P ^ 2
  hy : 0 < y
  ha : 0 < a
  hB : 0 < B
  c1 : a ^ 3 - 3 * a * B ^ 2 = 1 - y
  c2 : 3 * a ^ 2 * B - B ^ 3 = y * t
  hy32 : y * (1 + t ^ 2) < 3 / 2
  hv : 0 < v
  hg : 1 < g
  hs : 0 < s
  hz : 0 < z
  hgv : (1 + P ^ 3) * (g ^ 3 - 1) = y * v * (1 + t ^ 2)
  hzs : (1 + t ^ 2) * z ^ 2 = 1 + t ^ 2 + 4 * P ^ 2 * s ^ 2
  /-- `J2 = E / K + nu^2` -/
  hJ : 4 * P ^ 2 * (a ^ 2 - B ^ 2 - 2 * a * B * t) = (a ^ 2 + B ^ 2) ^ 2 * (1 + t ^ 2 + 4 * P ^ 2 * (1 / g + s) ^ 2)
  hRB : (1 + t ^ 2) * (((1 + t ^ 2) * v + 1) * z ^ 3) ^ 4 ≤ (8 * P ^ 3) ^ 4
  hT : 1 ≤ t → 1 + g * s ≤ g
  /-- HoldC for `nu <= 1` and for `nu > 1` -/
  hH1 : 1 + g * s ≤ g → z ^ 2 + 2 * P * z + 4 * P ^ 2 < 4 * (P ^ 2 - P + 1) * (1 + g * s) * z ^ 2
  hH2 : g < 1 + g * s → 3 * (1 + t ^ 2) * (z ^ 2 + 2 * P * z + 4 * P ^ 2) <
    4 * (P ^ 2 - P + 1) * (3 * (1 + t ^ 2) * (1 + g * s) * z ^ 2 + (z ^ 2 + 2 * P * z + 4 * P ^ 2) * (s ^ 2 - (g * s - s) * (1 - s)))
  /-- body 3 on the positive side of the centre of mass -/
  hX : ∃ X, 0 < X ∧ X * (1 + P ^ 3 - y * (1 + t ^ 2)) < t * (y * (1 + t ^ 2)) ∧ 4 * P ^ 2 * s ^ 2 ≤ X * (X + 2 * t)

structure Cl (t P t0 t1 P0 P1 f hh : ℝ) : Prop where
  h0 : 0 ≤ t0
  h1 : t0 ≤ t
  h2 : t ≤ t1
  h3 : 1 ≤ P0
  h4 : P0 ≤ P
  h5 : P ≤ P1
  h6 : 0 < f
  h7 : f ^ 4 ≤ 1 + t0 ^ 2
  h8 : 0 < hh
  h9 : 1 + t1 ^ 2 ≤ hh ^ 2

namespace Rd

variable {t P y a B v g s z : ℝ} (h : Rd t P y a B v g s z)
include h

theorem hE0 : 0 < 1 + t ^ 2 := by have := h.ht; positivity
theorem hP0 : 0 < P := lt_of_lt_of_le one_pos h.hP
theorem htau : 0 < 1 + P ^ 3 := by have := h.hP0; positivity
theorem z1 : 1 < z := by
  have h1 := h.hzs
  have h2 : 0 < 4 * P ^ 2 * s ^ 2 := by have := h.hP0; have := h.hs; positivity
  by_contra h3; push Not at h3
  have h4 : z ^ 2 ≤ 1 := pow_le_one₀ h.hz.le h3
  nlinarith [mul_le_mul_of_nonneg_left h4 h.hE0.le]
theorem zs : (z ^ 2 - 1) * (1 + t ^ 2) = 4 * P ^ 2 * s ^ 2 := by linear_combination h.hzs

/-- the centre of mass bounds `z` -/
theorem kz {t1 q z0 : ℝ} (h1 : t ≤ t1) (hq0 : 0 ≤ q) (hq1 : q < 1) (hz0 : 1 ≤ z0) (hq : y * (1 + t ^ 2) ≤ q * (1 + P ^ 3))
    (hn : t1 ^ 2 * (1 - (1 - q) ^ 2) ≤ (z0 ^ 2 - 1) * (1 - q) ^ 2 * (1 + t1 ^ 2)) : z ≤ z0 := by
  obtain ⟨X, x0, x1, x2⟩ := h.hX
  have ht := h.ht
  have hE := h.hE0
  have hτ := h.htau
  have hq2 : 0 < 1 - q := by linarith
  have e1 : X * (1 - q) < t * q := by
    have i1 : X * ((1 - q) * (1 + P ^ 3)) ≤ X * (1 + P ^ 3 - y * (1 + t ^ 2)) := mul_le_mul_of_nonneg_left (by linarith) x0.le
    have i2 : t * (y * (1 + t ^ 2)) ≤ t * (q * (1 + P ^ 3)) := mul_le_mul_of_nonneg_left hq ht.le
    have i3 : (X * (1 - q)) * (1 + P ^ 3) < (t * q) * (1 + P ^ 3) := by linarith
    exact lt_of_mul_lt_mul_right i3 hτ.le
  have e2 : ((X + t) * (1 - q)) ^ 2 < t ^ 2 := pow_lt_pow_left₀ (by linarith) (mul_nonneg (by linarith) hq2.le) (by norm_num)
  have e3 : (z ^ 2 - 1) * (1 + t ^ 2) * (1 - q) ^ 2 < t ^ 2 * (1 - (1 - q) ^ 2) := by
    rw [h.zs]
    have := mul_le_mul_of_nonneg_right x2 (sq_nonneg (1 - q))
    linarith
  have hk : 0 ≤ 1 - (1 - q) ^ 2 := by nlinarith
  by_contra h3; push Not at h3
  have i1 : z0 ^ 2 < z ^ 2 := pow_lt_pow_left₀ h3 (by linarith) (by norm_num)
  have i2 : t ^ 2 ≤ t1 ^ 2 := pow_le_pow_left₀ ht.le h1 2
  have hE1 : 0 < 1 + t1 ^ 2 := by positivity
  have i3 : t ^ 2 * (1 - (1 - q) ^ 2) * (1 + t1 ^ 2) ≤ t1 ^ 2 * (1 - (1 - q) ^ 2) * (1 + t ^ 2) := by nlinarith [mul_nonneg hk (sub_nonneg.mpr i2)]
  have i4 := mul_lt_mul_of_pos_right e3 hE1
  have i5 := mul_le_mul_of_nonneg_right hn hE.le
  have i6 : (z0 ^ 2 - 1) * ((1 + t ^ 2) * (1 - q) ^ 2 * (1 + t1 ^ 2)) < (z ^ 2 - 1) * ((1 + t ^ 2) * (1 - q) ^ 2 * (1 + t1 ^ 2)) :=
    mul_lt_mul_of_pos_right (by linarith) (by positivity)
  linarith

theorem s_up {t1 P0 z0 s0 : ℝ} (h1 : t ≤ t1) (h3 : 1 ≤ P0) (h4 : P0 ≤ P) (hz0 : 1 ≤ z0) (hzz : z ≤ z0) (hs0 : 0 ≤ s0)
    (w1 : (z0 ^ 2 - 1) * (1 + t1 ^ 2) ≤ 4 * P0 ^ 2 * s0 ^ 2) : s ≤ s0 := by
  have i1 : z ^ 2 ≤ z0 ^ 2 := pow_le_pow_left₀ h.hz.le hzz 2
  have i2 : t ^ 2 ≤ t1 ^ 2 := pow_le_pow_left₀ h.ht.le h1 2
  have i3 : P0 ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (by linarith) h4 2
  have i0 : 1 ≤ z0 ^ 2 := one_le_pow₀ hz0
  have i4 : (z ^ 2 - 1) * (1 + t ^ 2) ≤ (z0 ^ 2 - 1) * (1 + t1 ^ 2) := mul_le_mul (by linarith) (by linarith) h.hE0.le (by linarith)
  rw [h.zs] at i4
  have i5 : 4 * P0 ^ 2 * s ^ 2 ≤ 4 * P ^ 2 * s ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg s)
  have i6 : (4 * P0 ^ 2) * s ^ 2 ≤ (4 * P0 ^ 2) * s0 ^ 2 := by linarith
  exact le_of_sq_le_sq (le_of_mul_le_mul_left i6 (by positivity)) hs0

/-- `f (E v + 1) z^3 <= 8 P^3` -/
theorem vz {t0 f : ℝ} (h0 : 0 ≤ t0) (h1 : t0 ≤ t) (h6 : 0 < f) (h7 : f ^ 4 ≤ 1 + t0 ^ 2) : f * (((1 + t ^ 2) * v + 1) * z ^ 3) ≤ 8 * P ^ 3 := by
  have hP := h.hP0
  have hv := h.hv
  have hz := h.hz
  have i1 : f ^ 4 ≤ 1 + t ^ 2 := h7.trans (by linarith [pow_le_pow_left₀ h0 h1 2])
  have hM : 0 < ((1 + t ^ 2) * v + 1) * z ^ 3 := by positivity
  have i2 : (f * (((1 + t ^ 2) * v + 1) * z ^ 3)) ^ 4 ≤ (8 * P ^ 3) ^ 4 := by
    rw [mul_pow]; exact le_trans (mul_le_mul_of_nonneg_right i1 (by positivity)) h.hRB
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) i2

/-- `g^3 <= 1 + q v` -/
theorem g3 {q : ℝ} (hq : y * (1 + t ^ 2) ≤ q * (1 + P ^ 3)) : g ^ 3 ≤ 1 + q * v := by
  have i1 : (1 + P ^ 3) * (g ^ 3 - 1) ≤ (1 + P ^ 3) * (q * v) := by
    rw [h.hgv]
    have := mul_le_mul_of_nonneg_right hq h.hv.le
    linarith
  have := le_of_mul_le_mul_left i1 h.htau
  linarith

set_option maxHeartbeats 2000000 in
/-- upper bound of `rho = g s` -/
theorem rho_up {t0 t1 P0 P1 f hh q z0 s0 c0 r0 : ℝ} (hc : Cl t P t0 t1 P0 P1 f hh) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq : y * (1 + t ^ 2) ≤ q * (1 + P ^ 3))
    (hz0 : 1 ≤ z0) (hzz : z ≤ z0) (hs0 : 0 ≤ s0) (hc0 : 0 ≤ c0) (hr0 : 0 ≤ r0)
    (w1 : (z0 ^ 2 - 1) * (1 + t1 ^ 2) ≤ 4 * P0 ^ 2 * s0 ^ 2) (w2 : z0 ^ 2 - 1 ≤ c0 ^ 2 * z0 ^ 2)
    (w3 : s0 ^ 3 * (1 + t1 ^ 2 - q) * f + q * hh * c0 ^ 3 * (1 + t1 ^ 2) ≤ r0 ^ 3 * f * (1 + t1 ^ 2)) : g * s ≤ r0 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hc
  have hP := h.hP0
  have hv := h.hv
  have hz := h.hz
  have hs := h.hs
  have hg : 0 < g := lt_trans one_pos h.hg
  have hE := h.hE0
  have hss := h.s_up h2 h3 h4 hz0 hzz hs0 w1
  have i1 := h.vz h0 h1 h6 h7
  have t2 : t ^ 2 ≤ t1 ^ 2 := pow_le_pow_left₀ h.ht.le h2 2
  have hE1 : 0 < 1 + t1 ^ 2 := by positivity
  have z2 : z ^ 2 ≤ z0 ^ 2 := pow_le_pow_left₀ hz.le hzz 2
  have z02 : 0 < z0 ^ 2 := by positivity
  have k1 : z ^ 2 - 1 ≤ c0 ^ 2 * z ^ 2 := by
    have : (z ^ 2 - 1) * z0 ^ 2 ≤ (c0 ^ 2 * z ^ 2) * z0 ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right w2 (sq_nonneg z)]
    exact le_of_mul_le_mul_right this z02
  have e2 : (2 * P * s) ^ 2 = (z ^ 2 - 1) * (1 + t ^ 2) := by rw [h.zs]; ring
  have k2 : 2 * P * s ≤ c0 * z * hh := by
    have : (2 * P * s) ^ 2 ≤ (c0 * z * hh) ^ 2 := by
      rw [e2]
      calc (z ^ 2 - 1) * (1 + t ^ 2) ≤ (c0 ^ 2 * z ^ 2) * hh ^ 2 := mul_le_mul k1 (by linarith) hE.le (by positivity)
        _ = (c0 * z * hh) ^ 2 := by ring
    exact le_of_sq_le_sq this (by positivity)
  have k3 : 8 * P ^ 3 * s ^ 3 ≤ c0 ^ 3 * z ^ 3 * hh * (1 + t ^ 2) := by
    calc 8 * P ^ 3 * s ^ 3 = (2 * P * s) ^ 2 * (2 * P * s) := by ring
      _ = ((z ^ 2 - 1) * (1 + t ^ 2)) * (2 * P * s) := by rw [e2]
      _ ≤ (c0 ^ 2 * z ^ 2 * (1 + t ^ 2)) * (c0 * z * hh) := mul_le_mul (mul_le_mul_of_nonneg_right k1 hE.le) k2 (by positivity) (by positivity)
      _ = c0 ^ 3 * z ^ 3 * hh * (1 + t ^ 2) := by ring
  have k4 : f * ((1 + t ^ 2) * v + 1) * s ^ 3 ≤ c0 ^ 3 * hh * (1 + t ^ 2) := by
    have i2 := mul_le_mul_of_nonneg_right i1 (pow_pos hs 3).le
    have i3 : (f * ((1 + t ^ 2) * v + 1) * s ^ 3) * z ^ 3 ≤ (c0 ^ 3 * hh * (1 + t ^ 2)) * z ^ 3 := by linarith
    exact le_of_mul_le_mul_right i3 (pow_pos hz 3)
  have k5 := h.g3 hq
  have k6 : (g * s) ^ 3 * (f * (1 + t ^ 2)) ≤ f * s ^ 3 * (1 + t ^ 2 - q) + q * hh * c0 ^ 3 * (1 + t ^ 2) := by
    have i2 : (g * s) ^ 3 * (f * (1 + t ^ 2)) ≤ (1 + q * v) * s ^ 3 * (f * (1 + t ^ 2)) := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k5 (pow_pos hs 3).le) (by positivity)
    have i3 := mul_le_mul_of_nonneg_left k4 hq0
    linarith
  have k7 : f * s ^ 3 * (1 + t ^ 2 - q) * (1 + t1 ^ 2) ≤ s0 ^ 3 * (1 + t1 ^ 2 - q) * f * (1 + t ^ 2) := by
    have i2 : (1 + t ^ 2 - q) * (1 + t1 ^ 2) ≤ (1 + t1 ^ 2 - q) * (1 + t ^ 2) := by nlinarith [mul_nonneg hq0 (sub_nonneg.mpr t2)]
    have i3 : s ^ 3 ≤ s0 ^ 3 := pow_le_pow_left₀ hs.le hss 3
    have i4 : 0 ≤ (1 + t1 ^ 2 - q) * (1 + t ^ 2) := mul_nonneg (by nlinarith [sq_nonneg t1]) hE.le
    calc f * s ^ 3 * (1 + t ^ 2 - q) * (1 + t1 ^ 2) = (f * s ^ 3) * ((1 + t ^ 2 - q) * (1 + t1 ^ 2)) := by ring
      _ ≤ (f * s ^ 3) * ((1 + t1 ^ 2 - q) * (1 + t ^ 2)) := mul_le_mul_of_nonneg_left i2 (by positivity)
      _ ≤ (f * s0 ^ 3) * ((1 + t1 ^ 2 - q) * (1 + t ^ 2)) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left i3 h6.le) i4
      _ = s0 ^ 3 * (1 + t1 ^ 2 - q) * f * (1 + t ^ 2) := by ring
  have k8 : (g * s) ^ 3 * (f * (1 + t ^ 2) * (1 + t1 ^ 2)) ≤ r0 ^ 3 * (f * (1 + t ^ 2) * (1 + t1 ^ 2)) := by
    have i2 := mul_le_mul_of_nonneg_right k6 hE1.le
    have i3 := mul_le_mul_of_nonneg_right w3 hE.le
    linarith
  exact le_of_pow_le_pow_left₀ (by norm_num) hr0 (le_of_mul_le_mul_right k8 (by positivity))

set_option maxHeartbeats 2000000 in
/-- HoldC fails for `z <= z0` (case `nu <= 1`) -/
theorem W {t0 t1 P0 P1 f hh q z0 s0 c0 r0 : ℝ} (hc : Cl t P t0 t1 P0 P1 f hh) (hν : 1 + g * s ≤ g) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq : y * (1 + t ^ 2) ≤ q * (1 + P ^ 3))
    (hz0 : 1 ≤ z0) (hs0 : 0 ≤ s0) (hc0 : 0 ≤ c0) (hr0 : 0 ≤ r0)
    (w1 : (z0 ^ 2 - 1) * (1 + t1 ^ 2) ≤ 4 * P0 ^ 2 * s0 ^ 2) (w2 : z0 ^ 2 - 1 ≤ c0 ^ 2 * z0 ^ 2)
    (w3 : s0 ^ 3 * (1 + t1 ^ 2 - q) * f + q * hh * c0 ^ 3 * (1 + t1 ^ 2) ≤ r0 ^ 3 * f * (1 + t1 ^ 2))
    (w4 : 4 * (P0 ^ 2 - P0 + 1) * (1 + r0) * z0 ^ 2 ≤ z0 ^ 2 + 2 * P0 * z0 + 4 * P0 ^ 2)
    (w5 : 4 * (P1 ^ 2 - P1 + 1) * (1 + r0) * z0 ^ 2 ≤ z0 ^ 2 + 2 * P1 * z0 + 4 * P1 ^ 2) : z0 < z := by
  by_contra hzz; push Not at hzz
  have k1 := h.rho_up hc hq0 hq1 hq hz0 hzz hs0 hc0 hr0 w1 w2 w3
  have k2 := h.hH1 hν
  have hP := h.hP0
  have hz := h.hz
  have hD : 0 < P ^ 2 - P + 1 := by nlinarith [sq_nonneg (P - 1)]
  have z02 : 1 ≤ z0 ^ 2 := one_le_pow₀ hz0
  have k3 : 4 * (P ^ 2 - P + 1) * (1 + r0) * z0 ^ 2 ≤ z0 ^ 2 + 2 * P * z0 + 4 * P ^ 2 := by
    have := cvx (A := 4 * (1 + r0) * z0 ^ 2 - 4) (B := -(4 * (1 + r0) * z0 ^ 2) - 2 * z0) (C := 4 * (1 + r0) * z0 ^ 2 - z0 ^ 2) (by nlinarith [mul_nonneg hr0 (by linarith : 0 ≤ z0 ^ 2)])
      hc.h4 hc.h5 (by linarith) (by linarith)
    linarith
  have k4 : 4 * (P ^ 2 - P + 1) * (1 + g * s) * z ^ 2 ≤ 4 * (P ^ 2 - P + 1) * (1 + r0) * z ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) (sq_nonneg z)
  have k5 : (z ^ 2 + 2 * P * z + 4 * P ^ 2) * z0 ^ 2 < (4 * (P ^ 2 - P + 1) * (1 + r0) * z ^ 2) * z0 ^ 2 := mul_lt_mul_of_pos_right (lt_of_lt_of_le k2 k4) (by linarith)
  have k6 := mul_le_mul_of_nonneg_right k3 (sq_nonneg z)
  have k7 : 0 ≤ 2 * P * (z * z0) * (z0 - z) := mul_nonneg (by positivity) (by linarith)
  have k8 : 0 ≤ 4 * P ^ 2 * ((z0 - z) * (z0 + z)) := mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
  linarith

set_option maxHeartbeats 2000000 in
/-- lower bound of `nu` from `z > z0` -/
theorem nu_low {t0 t1 P0 P1 f hh q z0 s1 g1 : ℝ} (hc : Cl t P t0 t1 P0 P1 f hh) (hq0 : 0 ≤ q) (hq : y * (1 + t ^ 2) ≤ q * (1 + P ^ 3))
    (hz0 : 1 ≤ z0) (hzz : z0 < z) (hg1 : 0 < g1)
    (j1 : 4 * P1 ^ 2 * s1 ^ 2 ≤ (z0 ^ 2 - 1) * (1 + t0 ^ 2))
    (j2 : z0 ^ 3 * f * (1 + t0 ^ 2) + q * (8 * P1 ^ 3 - z0 ^ 3 * f) ≤ g1 ^ 3 * (z0 ^ 3 * f * (1 + t0 ^ 2))) : 1 / g1 + s1 < 1 / g + s := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hc
  have hP := h.hP0
  have hv := h.hv
  have hs := h.hs
  have hg : 0 < g := lt_trans one_pos h.hg
  have hz00 : 0 < z0 := by linarith
  have t2 : t0 ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ h0 h1 2
  have hE0 : 0 < 1 + t0 ^ 2 := by positivity
  have P2 : P ^ 2 ≤ P1 ^ 2 := pow_le_pow_left₀ hP.le h5 2
  have P3 : P ^ 3 ≤ P1 ^ 3 := pow_le_pow_left₀ hP.le h5 3
  have k1 : s1 < s := by
    have i1 : z0 ^ 2 < z ^ 2 := pow_lt_pow_left₀ hzz hz00.le (by norm_num)
    have i0 : 1 ≤ z0 ^ 2 := one_le_pow₀ hz0
    have i2 : (z0 ^ 2 - 1) * (1 + t0 ^ 2) < (z ^ 2 - 1) * (1 + t ^ 2) := mul_lt_mul (by linarith) (by linarith) hE0 (by linarith)
    rw [h.zs] at i2
    have i3 : 4 * P ^ 2 * s ^ 2 ≤ 4 * P1 ^ 2 * s ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg s)
    have i4 : (4 * P1 ^ 2) * s1 ^ 2 < (4 * P1 ^ 2) * s ^ 2 := by linarith
    exact lt_of_pow_lt_pow_left₀ 2 hs.le (lt_of_mul_lt_mul_left i4 (by positivity))
  have k2 : g ≤ g1 := by
    have i1 := h.vz h0 h1 h6 h7
    have i2 : z0 ^ 3 ≤ z ^ 3 := pow_le_pow_left₀ hz00.le hzz.le 3
    have i3 : f * (((1 + t0 ^ 2) * v + 1) * z0 ^ 3) ≤ 8 * P1 ^ 3 := by
      have : f * (((1 + t0 ^ 2) * v + 1) * z0 ^ 3) ≤ f * (((1 + t ^ 2) * v + 1) * z ^ 3) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (by nlinarith) i2 (by positivity) (by positivity)) h6.le
      linarith
    have i4 := h.g3 hq
    have hd : 0 < z0 ^ 3 * f * (1 + t0 ^ 2) := by positivity
    have i5 : g ^ 3 * (z0 ^ 3 * f * (1 + t0 ^ 2)) ≤ g1 ^ 3 * (z0 ^ 3 * f * (1 + t0 ^ 2)) := by
      have j3 := mul_le_mul_of_nonneg_right i4 hd.le
      have j4 := mul_le_mul_of_nonneg_left i3 hq0
      linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) hg1.le (le_of_mul_le_mul_right i5 hd)
  have k3 : 1 / g1 ≤ 1 / g := one_div_le_one_div_of_le hg k2
  linarith

set_option maxHeartbeats 2000000 in
/-- upper bound of `J2` on a box -/
theorem up {t0 t1 P0 P1 f hh ea eb de th S j : ℝ} (hc : Cl t P t0 t1 P0 P1 f hh) (hth0 : 0 ≤ th) (hth : th ≤ 17 / 10) (hea : 0 < ea) (he : ea ≤ y * (1 + t ^ 2)) (heb : y * (1 + t ^ 2) ≤ eb)
    (u0 : (1 + t0 ^ 2) * (3 * th - th ^ 3) ≤ ea * (t0 * (1 - 3 * th ^ 2) + (3 * th - th ^ 3)))
    (u1 : (1 + t1 ^ 2) * (3 * th - th ^ 3) ≤ ea * (t1 * (1 - 3 * th ^ 2) + (3 * th - th ^ 3)))
    (hd0 : 0 ≤ de) (hd : de = 0 ∨ de ≤ 1 - eb ∨ de ≤ ea - 1) (hS : 0 ≤ S) (hS3 : S ^ 3 * (1 + t1 ^ 2) ≤ t0 ^ 2 + de ^ 2)
    (hj : 0 ≤ j) (u3 : 1 - th ^ 2 - 2 * th * t0 ≤ j * (1 + th ^ 2) * S) : 1 + t ^ 2 + 4 * P ^ 2 * (1 / g + s) ^ 2 ≤ 4 * P ^ 2 * j := by
  have hP := h.hP0
  have d2 : de ^ 2 ≤ (1 - y * (1 + t ^ 2)) ^ 2 := by
    rcases hd with e | e | e
    · rw [e]; nlinarith [sq_nonneg (1 - y * (1 + t ^ 2))]
    · exact pow_le_pow_left₀ hd0 (by linarith) 2
    · have := pow_le_pow_left₀ hd0 (by linarith : de ≤ y * (1 + t ^ 2) - 1) 2
      linarith
  have k0 := upB h.ha hc.h1 hc.h2 h.c1 h.c2 h.hB hth0 hth hea he u0 u1
  have k3 := upS h.ha hc.h0 hc.h1 hc.h2 h.c1 h.c2 hS (by linarith)
  have k1 := upJ h.ha hc.h0 hc.h1 h.hB hth0 k0 hS k3 hj u3
  have hA : 0 < (a ^ 2 + B ^ 2) ^ 2 := by have := h.ha; positivity
  have k2 : (a ^ 2 + B ^ 2) ^ 2 * (1 + t ^ 2 + 4 * P ^ 2 * (1 / g + s) ^ 2) ≤ (a ^ 2 + B ^ 2) ^ 2 * (4 * P ^ 2 * j) := by
    rw [← h.hJ]
    have := mul_le_mul_of_nonneg_left k1 (by positivity : 0 ≤ 4 * P ^ 2)
    linarith
  exact le_of_mul_le_mul_left k2 hA

set_option maxHeartbeats 2000000 in
/-- a piece of the case `nu <= 1` -/
theorem pieceJ {t0 t1 P0 P1 f hh qa q z0 s0 c0 r0 s1 g1 de th S : ℝ} (hc : Cl t P t0 t1 P0 P1 f hh) (hν : 1 + g * s ≤ g) (hqa0 : 0 < qa) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hqa : qa * (1 + P ^ 3) < y * (1 + t ^ 2)) (hq : y * (1 + t ^ 2) ≤ q * (1 + P ^ 3))
    (hz0 : 1 ≤ z0) (hs0 : 0 ≤ s0) (hc0 : 0 ≤ c0) (hr0 : 0 ≤ r0)
    (w1 : (z0 ^ 2 - 1) * (1 + t1 ^ 2) ≤ 4 * P0 ^ 2 * s0 ^ 2) (w2 : z0 ^ 2 - 1 ≤ c0 ^ 2 * z0 ^ 2)
    (w3 : s0 ^ 3 * (1 + t1 ^ 2 - q) * f + q * hh * c0 ^ 3 * (1 + t1 ^ 2) ≤ r0 ^ 3 * f * (1 + t1 ^ 2))
    (w4 : 4 * (P0 ^ 2 - P0 + 1) * (1 + r0) * z0 ^ 2 ≤ z0 ^ 2 + 2 * P0 * z0 + 4 * P0 ^ 2)
    (w5 : 4 * (P1 ^ 2 - P1 + 1) * (1 + r0) * z0 ^ 2 ≤ z0 ^ 2 + 2 * P1 * z0 + 4 * P1 ^ 2)
    (hs1 : 0 ≤ s1) (hg1 : 0 < g1) (j1 : 4 * P1 ^ 2 * s1 ^ 2 ≤ (z0 ^ 2 - 1) * (1 + t0 ^ 2))
    (j2 : z0 ^ 3 * f * (1 + t0 ^ 2) + q * (8 * P1 ^ 3 - z0 ^ 3 * f) ≤ g1 ^ 3 * (z0 ^ 3 * f * (1 + t0 ^ 2)))
    (hth0 : 0 ≤ th) (hth : th ≤ 17 / 10)
    (u0 : (1 + t0 ^ 2) * (3 * th - th ^ 3) ≤ qa * (1 + P0 ^ 3) * (t0 * (1 - 3 * th ^ 2) + (3 * th - th ^ 3)))
    (u1 : (1 + t1 ^ 2) * (3 * th - th ^ 3) ≤ qa * (1 + P0 ^ 3) * (t1 * (1 - 3 * th ^ 2) + (3 * th - th ^ 3)))
    (hd0 : 0 ≤ de) (hd : de = 0 ∨ de ≤ 1 - q * (1 + P1 ^ 3) ∨ de ≤ qa * (1 + P0 ^ 3) - 1) (hS : 0 ≤ S) (hS3 : S ^ 3 * (1 + t1 ^ 2) ≤ t0 ^ 2 + de ^ 2)
    (u3 : 1 - th ^ 2 - 2 * th * t0 ≤ ((1 + t0 ^ 2) / (4 * P1 ^ 2) + (1 / g1 + s1) ^ 2) * (1 + th ^ 2) * S) : False := by
  have hP := h.hP0
  have hP0 : 0 < P0 := by linarith [hc.h3]
  have hP1 : 0 < P1 := by linarith [hc.h5]
  have k1 := h.W hc hν hq0 hq1 hq hz0 hs0 hc0 hr0 w1 w2 w3 w4 w5
  have k2 := h.nu_low hc hq0 hq hz0 k1 hg1 j1 j2
  have p1 : P0 ^ 3 ≤ P ^ 3 := pow_le_pow_left₀ hP0.le hc.h4 3
  have p2 : P ^ 3 ≤ P1 ^ 3 := pow_le_pow_left₀ hP.le hc.h5 3
  have k3 := h.up (ea := qa * (1 + P0 ^ 3)) (eb := q * (1 + P1 ^ 3)) (j := (1 + t0 ^ 2) / (4 * P1 ^ 2) + (1 / g1 + s1) ^ 2) hc hth0 hth (by positivity)
    (by nlinarith [mul_le_mul_of_nonneg_left p1 hqa0.le]) (by nlinarith [mul_le_mul_of_nonneg_left p2 hq0]) u0 u1 hd0 hd hS hS3 (by positivity) u3
  have n1 : 0 ≤ 1 / g1 + s1 := by positivity
  have n2 : (1 / g1 + s1) ^ 2 < (1 / g + s) ^ 2 := pow_lt_pow_left₀ k2 n1 (by norm_num)
  have t2 : t0 ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hc.h0 hc.h1 2
  have p3 : 4 * P ^ 2 * ((1 + t0 ^ 2) / (4 * P1 ^ 2)) ≤ 1 + t0 ^ 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have : P ^ 2 ≤ P1 ^ 2 := pow_le_pow_left₀ hP.le hc.h5 2
    nlinarith [mul_nonneg (by positivity : 0 ≤ 1 + t0 ^ 2) (sub_nonneg.mpr this)]
  have n3 : 4 * P ^ 2 * (1 / g1 + s1) ^ 2 < 4 * P ^ 2 * (1 / g + s) ^ 2 := mul_lt_mul_of_pos_left n2 (by positivity)
  linarith

theorem nu1 (hν : g < 1 + g * s) : 1 < (1 / g + s) ^ 2 := by
  have hg : 0 < g := lt_trans one_pos h.hg
  have k1 : 1 < 1 / g + s := by
    have : 1 / g + s = (1 + g * s) / g := by field_simp
    rw [this, lt_div_iff₀ hg]; linarith
  exact one_lt_pow₀ k1 (by norm_num)

set_option maxHeartbeats 2000000 in
/-- a piece of the case `nu > 1`: `J2 <= 1 + E0 / (4 P1^2)` -/
theorem pieceU {t0 t1 P0 P1 f hh ea eb de th S : ℝ} (hc : Cl t P t0 t1 P0 P1 f hh) (hν : g < 1 + g * s) (hea : 0 < ea) (he : ea ≤ y * (1 + t ^ 2)) (heb : y * (1 + t ^ 2) ≤ eb)
    (hth0 : 0 ≤ th) (hth : th ≤ 17 / 10)
    (u0 : (1 + t0 ^ 2) * (3 * th - th ^ 3) ≤ ea * (t0 * (1 - 3 * th ^ 2) + (3 * th - th ^ 3)))
    (u1 : (1 + t1 ^ 2) * (3 * th - th ^ 3) ≤ ea * (t1 * (1 - 3 * th ^ 2) + (3 * th - th ^ 3)))
    (hd0 : 0 ≤ de) (hd : de = 0 ∨ de ≤ 1 - eb ∨ de ≤ ea - 1) (hS : 0 ≤ S) (hS3 : S ^ 3 * (1 + t1 ^ 2) ≤ t0 ^ 2 + de ^ 2)
    (u3 : 1 - th ^ 2 - 2 * th * t0 ≤ (1 + (1 + t0 ^ 2) / (4 * P1 ^ 2)) * (1 + th ^ 2) * S) : False := by
  have hP := h.hP0
  have hP1 : 0 < P1 := by linarith [hc.h5]
  have k3 := h.up (j := 1 + (1 + t0 ^ 2) / (4 * P1 ^ 2)) hc hth0 hth hea he heb u0 u1 hd0 hd hS hS3 (by positivity) u3
  have t2 : t0 ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hc.h0 hc.h1 2
  have p3 : 4 * P ^ 2 * ((1 + t0 ^ 2) / (4 * P1 ^ 2)) ≤ 1 + t0 ^ 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have : P ^ 2 ≤ P1 ^ 2 := pow_le_pow_left₀ hP.le hc.h5 2
    nlinarith [mul_nonneg (by positivity : 0 ≤ 1 + t0 ^ 2) (sub_nonneg.mpr this)]
  have n3 : 4 * P ^ 2 * 1 < 4 * P ^ 2 * (1 / g + s) ^ 2 := mul_lt_mul_of_pos_left (h.nu1 hν) (by positivity)
  linarith

set_option maxHeartbeats 2000000 in
/-- the end of the case `nu > 1`: small `q` -/
theorem K1 {t0 t1 P0 P1 f hh q z0 s0 : ℝ} (hc : Cl t P t0 t1 P0 P1 f hh) (hν : g < 1 + g * s) (hq0 : 0 ≤ q) (hq1 : q < 1) (hq : y * (1 + t ^ 2) ≤ q * (1 + P ^ 3))
    (hz0 : 1 ≤ z0) (hz2 : z0 ^ 2 ≤ 4) (hs0 : 0 ≤ s0) (hs1 : s0 ≤ 1)
    (hn : t1 ^ 2 * (1 - (1 - q) ^ 2) ≤ (z0 ^ 2 - 1) * (1 - q) ^ 2 * (1 + t1 ^ 2))
    (w1 : (z0 ^ 2 - 1) * (1 + t1 ^ 2) ≤ 4 * P0 ^ 2 * s0 ^ 2)
    (k1 : 3 * (1 + t1 ^ 2) * z0 ^ 2 ≤ (1 - s0) * (z0 ^ 2 + 2 * P0 * z0 + 4 * P0 ^ 2))
    (k2 : 12 * (P0 ^ 2 - P0 + 1) * (1 + s0) * z0 ^ 2 ≤ (4 - z0 ^ 2) * (z0 ^ 2 + 2 * P0 * z0 + 4 * P0 ^ 2))
    (k3 : 12 * (P1 ^ 2 - P1 + 1) * (1 + s0) * z0 ^ 2 ≤ (4 - z0 ^ 2) * (z0 ^ 2 + 2 * P1 * z0 + 4 * P1 ^ 2)) : False := by
  have hP := h.hP0
  have hz := h.hz
  have hs := h.hs
  have hE := h.hE0
  have hP0 : 0 < P0 := by linarith [hc.h3]
  have hz00 : 0 < z0 := by linarith
  have hzz := h.kz hc.h2 hq0 hq1 hz0 hq hn
  have hss := h.s_up hc.h2 hc.h3 hc.h4 hz0 hzz hs0 w1
  have hH := h.hH2 hν
  have hD : 0 < P ^ 2 - P + 1 := by nlinarith [sq_nonneg (P - 1)]
  have hDP : P ^ 2 - P + 1 ≤ P ^ 2 := by linarith [h.hP]
  have z2 : z ^ 2 ≤ z0 ^ 2 := pow_le_pow_left₀ hz.le hzz 2
  have z02 : 1 ≤ z0 ^ 2 := one_le_pow₀ hz0
  have hW : 0 < z ^ 2 + 2 * P * z + 4 * P ^ 2 := by positivity
  -- `W(z) z0^2 >= W0 z^2`
  have a1 : (z0 ^ 2 + 2 * P0 * z0 + 4 * P0 ^ 2) * z ^ 2 ≤ (z ^ 2 + 2 * P * z + 4 * P ^ 2) * z0 ^ 2 := by
    have i1 : P0 * z ≤ P * z0 := mul_le_mul hc.h4 hzz hz.le hP.le
    have i2 : (P0 * z) ^ 2 ≤ (P * z0) ^ 2 := pow_le_pow_left₀ (by positivity) i1 2
    have i3 := mul_le_mul_of_nonneg_left i1 (by positivity : 0 ≤ 2 * z * z0)
    linarith
  have a2 : (z0 ^ 2 + 2 * P * z0 + 4 * P ^ 2) * z ^ 2 ≤ (z ^ 2 + 2 * P * z + 4 * P ^ 2) * z0 ^ 2 := by
    have i1 : P * z ≤ P * z0 := mul_le_mul_of_nonneg_left hzz hP.le
    have i2 : (P * z) ^ 2 ≤ (P * z0) ^ 2 := pow_le_pow_left₀ (by positivity) i1 2
    have i3 := mul_le_mul_of_nonneg_left i1 (by positivity : 0 ≤ 2 * z * z0)
    linarith
  have b1 : 3 * (1 + t ^ 2) * z ^ 2 ≤ (1 - s) * (z ^ 2 + 2 * P * z + 4 * P ^ 2) := by
    have t2 : t ^ 2 ≤ t1 ^ 2 := pow_le_pow_left₀ h.ht.le hc.h2 2
    have i1 : 3 * (1 + t ^ 2) * z ^ 2 * z0 ^ 2 ≤ (3 * (1 + t1 ^ 2) * z0 ^ 2) * z ^ 2 := by
      have := mul_le_mul_of_nonneg_left t2 (mul_nonneg (sq_nonneg z) (sq_nonneg z0))
      linarith
    have i2 := mul_le_mul_of_nonneg_right k1 (sq_nonneg z)
    have i3 : (1 - s0) * ((z0 ^ 2 + 2 * P0 * z0 + 4 * P0 ^ 2) * z ^ 2) ≤ (1 - s) * ((z ^ 2 + 2 * P * z + 4 * P ^ 2) * z0 ^ 2) :=
      mul_le_mul (by linarith) a1 (by positivity) (by linarith)
    have i4 : (3 * (1 + t ^ 2) * z ^ 2) * z0 ^ 2 ≤ ((1 - s) * (z ^ 2 + 2 * P * z + 4 * P ^ 2)) * z0 ^ 2 := by linarith
    exact le_of_mul_le_mul_right i4 (by positivity)
  have hgs : 0 ≤ g * s - s := by nlinarith [h.hg]
  have b2 : 3 * (1 + t ^ 2) * (1 + g * s) * z ^ 2 + (z ^ 2 + 2 * P * z + 4 * P ^ 2) * (s ^ 2 - (g * s - s) * (1 - s)) ≤
      3 * (1 + t ^ 2) * (1 + s) * z ^ 2 + (z ^ 2 + 2 * P * z + 4 * P ^ 2) * s ^ 2 := by
    have := mul_le_mul_of_nonneg_left b1 hgs
    linarith
  have b3 : 4 * (P ^ 2 - P + 1) * ((z ^ 2 + 2 * P * z + 4 * P ^ 2) * s ^ 2) ≤ (z ^ 2 + 2 * P * z + 4 * P ^ 2) * ((z ^ 2 - 1) * (1 + t ^ 2)) := by
    rw [h.zs]
    have : (P ^ 2 - P + 1) * (4 * s ^ 2) ≤ P ^ 2 * (4 * s ^ 2) := mul_le_mul_of_nonneg_right hDP (by positivity)
    have := mul_le_mul_of_nonneg_left this hW.le
    linarith
  have b4 := mul_le_mul_of_nonneg_left b2 (by linarith : 0 ≤ 4 * (P ^ 2 - P + 1))
  have b5 : (1 + t ^ 2) * ((z ^ 2 + 2 * P * z + 4 * P ^ 2) * (4 - z ^ 2)) < (1 + t ^ 2) * (12 * (P ^ 2 - P + 1) * (1 + s) * z ^ 2) := by linarith
  have b6 := lt_of_mul_lt_mul_left b5 hE.le
  have b7 : 12 * (P ^ 2 - P + 1) * (1 + s) * z ^ 2 ≤ 12 * (P ^ 2 - P + 1) * (1 + s0) * z ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) (sq_nonneg z)
  have b8 : 12 * (P ^ 2 - P + 1) * (1 + s0) * z0 ^ 2 ≤ (4 - z0 ^ 2) * (z0 ^ 2 + 2 * P * z0 + 4 * P ^ 2) := by
    have := cvx (A := 12 * (1 + s0) * z0 ^ 2 - 4 * (4 - z0 ^ 2)) (B := -(12 * (1 + s0) * z0 ^ 2) - 2 * z0 * (4 - z0 ^ 2)) (C := 12 * (1 + s0) * z0 ^ 2 - z0 ^ 2 * (4 - z0 ^ 2))
      (by nlinarith [mul_nonneg hs0 (by linarith : 0 ≤ z0 ^ 2)]) hc.h4 hc.h5 (by linarith) (by linarith)
    linarith
  -- close
  have c1 : (4 - z0 ^ 2) * ((z0 ^ 2 + 2 * P * z0 + 4 * P ^ 2) * z ^ 2) ≤ (4 - z ^ 2) * ((z ^ 2 + 2 * P * z + 4 * P ^ 2) * z0 ^ 2) :=
    mul_le_mul (by linarith) a2 (by positivity) (by linarith)
  have c2 := mul_le_mul_of_nonneg_right b8 (sq_nonneg z)
  have c3 := mul_lt_mul_of_pos_right (lt_of_lt_of_le b6 b7) (by linarith : 0 < z0 ^ 2)
  linarith

end Rd

end KS
