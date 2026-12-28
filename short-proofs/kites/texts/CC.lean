import CB

set_option autoImplicit false

/-!
# CC.lean: `chartC_link : ChartCLink`

`chC_vals`: the polar numbers of `Ph02 = p e^(i phi) = a + i b` from `c2 = cos 2 phi`, `s2 = sin 2 phi`. `chD_ka`: `1/K` is the root that `chD` takes; its denominator is positive
because `|Ph02| < 9/16` makes `i2 = B2 - 2/K` larger than 9 (`Qpos`). `chE_vals`: `Ph02^-5` and `et2`.
-/

namespace KSL

open KS

/-- the cube root of the stage `chZ` -/
theorem cbrt_vals {r : ℝ} (hr : 0 < r) : ∃ ρ : ℝ, 0 < ρ ∧ ρ ^ 3 = r ∧ rroot 3 r = ρ⁻¹ ∧ r ^ (2 / 3 : ℝ) = ρ ^ 2 := by
  refine ⟨r ^ (1 / 3 : ℝ), Real.rpow_pos_of_pos hr _, ?_, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; norm_num
  · unfold rroot; simp
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; norm_num

/-! ### polar numbers of `Ph02` -/

structure PC2 (T a b u p : ℝ) (z : SChZ ℝ) (c : SChC ℝ) : Prop where
  c2 : z.c2 * p ^ 2 = a ^ 2 - b ^ 2
  hT : c.T = T
  hu : c.u = u
  co : c.co * p = a
  si : c.si * p = b
  uh : c.uh = -u
  Th : p ^ 3 * c.Th = T
  Th0 : c.Th ≠ 0
  i2 : T * c.i2 * (a ^ 2 + b ^ 2) ^ 2 = -(2 * a * b)
  J2 : c.J2 * (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 - b ^ 2 + 2 * T * a * b
  ii : c.ii * c.i2 = 1

theorem chC_vals {T a b u p s2 : ℝ} {z : SChZ ℝ} {c : SChC ℝ} (ha : 0 < a) (hT : T ≠ 0) (hu : u ≠ 0) (hp : 0 < p) (hpN : p ^ 2 = a ^ 2 + b ^ 2)
    (cr : a ^ 3 - 3 * a * b ^ 2 = 1 + u) (ci : 3 * a ^ 2 * b - b ^ 3 = u * T) (hk : z.kap * (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 - b ^ 2) (z2 : z.p2 = p * p) (z3 : z.p3 = z.p2 * p)
    (zc : z.c2 = z.p2 * z.kap) (hs2 : s2 * p ^ 2 = 2 * a * b) (e : EchC z p s2 c) : PC2 T a b u p z c := by
  have hp0 : p ≠ 0 := hp.ne'
  have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp0
  have ia : a * a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
  have ipp : p * p⁻¹ = 1 := mul_inv_cancel₀ hp0
  have c2 : z.c2 * p ^ 2 = a ^ 2 - b ^ 2 := by rw [zc, z2, ← hk, ← hpN]; ring
  have hch : c.ch * p ^ 2 = a ^ 2 := by rw [e.ch]; linear_combination c2 / 2 + hpN / 2
  have ic : c.ic = p * a⁻¹ := by
    rw [e.ic]; apply isq (mul_pos hp (inv_pos.mpr ha))
    linear_combination a⁻¹ ^ 2 * hch + (a * a⁻¹ + 1) * ia
  have co : c.co * p = a := by rw [e.co, ic]; linear_combination a⁻¹ * hch + a * ia
  have si : c.si * p = b := by rw [e.si, ic]; linear_combination (a⁻¹ / 2) * hs2 + b * ia
  have c3 : p ^ 3 * c.c3 = a ^ 3 - 3 * a * b ^ 2 := by
    rw [e.c3]; linear_combination (2 * (z.c2 * p ^ 2) - p ^ 2) * co + (2 * a) * c2 - a * hpN
  have t21 : c.t21 * p ^ 2 = 3 * a ^ 2 - b ^ 2 := by rw [e.t21]; linear_combination 2 * c2 + hpN
  have s3 : p ^ 3 * c.s3 = u * T := by rw [e.s3]; linear_combination (c.t21 * p ^ 2) * si + b * t21 + ci
  have uh : c.uh = -u := by rw [e.uh, z3, z2]; linear_combination -c3 - cr
  have iu : u * c.iu = -1 := by
    rw [e.iu, uh, inv_neg]; linear_combination -(mul_inv_cancel₀ hu)
  have Th : p ^ 3 * c.Th = T := by rw [e.Th]; linear_combination -c.iu * s3 - T * iu
  have hT' : c.T = T := by rw [e.T, z3, z2]; linear_combination Th
  have t210 : c.t21 ≠ 0 := by
    intro h; rw [h, zero_mul] at t21
    exact mul_ne_zero hu hT (by rw [← ci]; linear_combination -b * t21)
  have it : c.t21 * c.t21⁻¹ = 1 := mul_inv_cancel₀ t210
  have ip5 : c.ip5 = p⁻¹ ^ 5 := by rw [e.ip5, e.ip2, e.ip]; ring
  have p5 : p ^ 5 * p⁻¹ ^ 5 = 1 := by rw [← mul_pow, ipp, one_pow]
  have i2 : c.i2 = p⁻¹ ^ 5 * (2 * (c.co * (-u * c.t21⁻¹))) := by rw [e.i2, ip5, e.i2h, uh]
  have hi2 : p ^ 5 * c.i2 = -(2 * c.co * u * c.t21⁻¹) := by rw [i2]; linear_combination -(2 * c.co * u * c.t21⁻¹) * p5
  refine ⟨c2, hT', by rw [e.u, uh, neg_neg], co, si, uh, Th, ?_, ?_, ?_, ?_⟩
  · intro h; rw [h, mul_zero] at Th; exact hT Th.symm
  · rw [← hpN]
    apply mul_right_cancel₀ hp0
    have h1 : u * T = b * (c.t21 * p ^ 2) := by rw [t21]; linear_combination -ci
    linear_combination T * hi2 - (2 * c.co * c.t21⁻¹) * h1 - (2 * c.co * b * p ^ 2) * it - (2 * b * p) * co
  · rw [e.J2, e.pch, ← hpN]
    rw [← hpN] at hk
    linear_combination hk + (s2 * p ^ 2) * Th + T * hs2
  · rw [e.ii, z3, z2, i2, ic]
    linear_combination -(c.co * p * a⁻¹ * (c.t21 * c.t21⁻¹) * (p ^ 5 * p⁻¹ ^ 5)) * iu + (c.co * p * a⁻¹ * (c.t21 * c.t21⁻¹)) * p5 + (c.co * p * a⁻¹) * it + a⁻¹ * co + ia

/-! ### the bound that makes the denominator positive -/

/-- `i2 (a^2 + b^2)^2 > 97/100` for `a^2 + b^2 < (9/16)^2` -/
theorem i2_big {T a b u i2 : ℝ} (ha : 0 < a) (hT : T ≠ 0) (hu : u < 0) (hb : T * b < 0) (hN : a ^ 2 + b ^ 2 < (9 / 16) ^ 2) (cr : a ^ 3 - 3 * a * b ^ 2 = 1 + u)
    (ci : 3 * a ^ 2 * b - b ^ 3 = u * T) (hi : T * i2 * (a ^ 2 + b ^ 2) ^ 2 = -(2 * a * b)) : 0 < i2 ∧ 97 / 100 < i2 * (a ^ 2 + b ^ 2) ^ 2 := by
  have hb0 : b ≠ 0 := by rintro rfl; rw [mul_zero] at hb; exact lt_irrefl 0 hb
  have hN0 : 0 < a ^ 2 + b ^ 2 := by positivity
  have h1 : i2 * (a ^ 2 + b ^ 2) ^ 2 * (3 * a ^ 2 - b ^ 2) = 2 * a * -u := by
    apply mul_left_cancel₀ (mul_ne_zero hT hb0)
    linear_combination (b * (3 * a ^ 2 - b ^ 2)) * hi - (2 * a * b) * ci
  have h2 : 0 < 3 * a ^ 2 - b ^ 2 := by
    apply pos_l (pow_pos (lt_of_le_of_ne (abs_nonneg b) (Ne.symm (abs_ne_zero.mpr hb0))) 2)
    rw [sq_abs]
    have h3 : b ^ 2 * (3 * a ^ 2 - b ^ 2) = -u * -(T * b) := by linear_combination b * ci
    rw [h3]; exact mul_pos (by linarith) (by linarith)
  have h3 : 0 < i2 * (a ^ 2 + b ^ 2) ^ 2 := by
    apply pos_l h2
    rw [mul_comm, h1]; exact mul_pos (by linarith) (by linarith)
  have h4 : 0 < i2 := pos_l (pow_pos hN0 2) (by rw [mul_comm]; exact h3)
  refine ⟨h4, ?_⟩
  have ha1 : a < 9 / 16 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    linarith [sq_nonneg b]
  have ha3 : a ^ 3 < (9 / 16) ^ 3 := pow_lt_pow_left₀ ha1 ha.le (by norm_num)
  have hu1 : 1 - (9 / 16) ^ 3 < -u := by linarith [mul_nonneg ha.le (sq_nonneg b)]
  -- `X (3 a^2) >= X (3 a^2 - b^2) = 2 a (-u)`
  obtain ⟨X, hX⟩ : ∃ X, X = i2 * (a ^ 2 + b ^ 2) ^ 2 := ⟨_, rfl⟩
  rw [← hX] at h1 h3 ⊢
  have h5 : a * (2 * -u) ≤ a * (X * (3 * a)) := by nlinarith only [h1, mul_nonneg h3.le (sq_nonneg b)]
  have h6 : 2 * -u ≤ X * (3 * a) := le_of_mul_le_mul_left h5 ha
  have h7 : X * (3 * a) < X * (3 * (9 / 16)) := mul_lt_mul_of_pos_left (by linarith) h3
  have h8 : X * (3 * (9 / 16)) = 27 / 16 * X := by ring
  have h9 : (1 : ℝ) - (9 / 16) ^ 3 = 3367 / 4096 := by norm_num
  rw [h8] at h7
  rw [h9] at hu1
  linarith

/-- the denominator of `chD` -/
theorem Qpos {E κ n B2 B3 N i2 : ℝ} (hE : 1 ≤ E) (k0 : 0 < κ) (k1 : κ < 1) (n0 : 0 < n) (b2 : 0 < B2) (b3 : 0 < B3) (hd : B3 < B2) (N0 : 0 < N) (N1 : N < (9 / 16) ^ 2)
    (hi : i2 = B2 - 2 * κ) (h1 : 97 / 100 < i2 * N ^ 2) (h2 : n * B2 ^ 2 * N ≤ 1) : 0 < E * (B2 + B3 - 4 * κ) + 4 * n * (B2 * B3 - κ * (B2 + B3)) := by
  have hN2 : N ^ 2 < 101 / 1000 := by
    have h3 := pow_lt_pow_left₀ N1 N0.le (n := 2) (by norm_num)
    exact lt_trans h3 (by norm_num)
  have i0 : 0 < i2 := pos_l (pow_pos N0 2) (by rw [mul_comm]; linarith)
  have hi9 : 9 < i2 := by
    by_contra h3
    have h4 : i2 * N ^ 2 ≤ 9 * N ^ 2 := mul_le_mul_of_nonneg_right (not_lt.mp h3) (sq_nonneg N)
    linarith
  have hiN : 3 < i2 * N := by
    by_contra h3
    have h4 : i2 * N * N ≤ 3 * N := mul_le_mul_of_nonneg_right (not_lt.mp h3) N0.le
    have h5 : i2 * N ^ 2 = i2 * N * N := by ring
    norm_num at N1
    linarith
  have hBN : 3 < B2 * N := by
    have h3 : i2 * N < B2 * N := mul_lt_mul_of_pos_right (by linarith) N0
    linarith
  have hnB : n * B2 < 1 / 3 := by
    by_contra h3
    have h4 : 1 / 3 * (B2 * N) ≤ n * B2 * (B2 * N) := mul_le_mul_of_nonneg_right (not_lt.mp h3) (by linarith)
    have h5 : n * B2 * (B2 * N) = n * B2 ^ 2 * N := by ring
    linarith
  have h6 : n * B3 < n * B2 := mul_lt_mul_of_pos_left hd n0
  have h7 : κ * (n * (B2 + B3)) ≤ 1 * (n * (B2 + B3)) := mul_le_mul_of_nonneg_right k1.le (mul_pos n0 (by linarith)).le
  have h8 : 0 < n * (B2 * B3) := mul_pos n0 (mul_pos b2 b3)
  have h9 : B2 + B3 - 4 * κ ≤ E * (B2 + B3 - 4 * κ) := by
    have h10 := mul_le_mul_of_nonneg_right hE (show 0 ≤ B2 + B3 - 4 * κ by linarith)
    linarith
  have h11 : 4 * n * (B2 * B3 - κ * (B2 + B3)) = 4 * (n * (B2 * B3)) - 4 * (κ * (n * (B2 + B3))) := by ring
  rw [h11]
  linarith

/-! ### the root of `chD` -/

theorem chD_ka {E κ B2 B3 n ii i2 i3 J2 J3 C0 C1 C2 di rt ka : ℝ} (k0 : 0 < κ) (E0 : 0 < E) (b2 : 0 < B2) (b3 : 0 < B3) (d : 0 < B2 - B3) (n0 : 0 < n)
    (hi2 : i2 = B2 - 2 * κ) (hi3 : i3 = B3 - 2 * κ) (hJ2 : J2 = n * B2 ^ 2 + E * κ) (hJ3 : J3 = n * B3 ^ 2 + E * κ) (hii : ii * i2 = 1)
    (hQ : 0 < E * (B2 + B3 - 4 * κ) + 4 * n * (B2 * B3 - κ * (B2 + B3)))
    (e1 : C1 = E + -4 * (J3 * ii) + ii * ii * (4 * (J2 * i3) - E * (i3 * i3))) (e0 : C0 = J3 - ii * ii * (J2 * (i3 * i3)))
    (e2 : C2 = 4 * (E * ii) + 4 * (ii * ii * (J2 - J3 - E * i3))) (ed : di = C1 * C1 + 4 * (C2 * C0)) (er : rt = di * (Real.sqrt di)⁻¹) (ek : ka = 2 * (C0 * (C1 + rt)⁻¹)) : ka = κ := by
  have i0 : i2 ≠ 0 := by rintro h; rw [h, mul_zero] at hii; exact zero_ne_one hii
  have i2p : 0 < i2 ^ 2 := by positivity
  have hs : ii * ii * i2 ^ 2 = 1 := by linear_combination (ii * i2 + 1) * hii
  have root : C0 = C2 * κ ^ 2 + C1 * κ := by
    apply mul_left_cancel₀ i2p.ne'
    have h1 : i2 ^ 2 * C0 = i2 ^ 2 * J3 - J2 * i3 ^ 2 := by rw [e0]; linear_combination -(J2 * i3 ^ 2) * hs
    have h2 : i2 ^ 2 * C1 = E * i2 ^ 2 - 4 * J3 * i2 + 4 * J2 * i3 - E * i3 ^ 2 := by rw [e1]; linear_combination -(4 * J3 * i2) * hii + (4 * J2 * i3 - E * i3 ^ 2) * hs
    have h3 : i2 ^ 2 * C2 = 4 * E * i2 + 4 * (J2 - J3 - E * i3) := by rw [e2]; linear_combination (4 * E * i2) * hii + (4 * (J2 - J3 - E * i3)) * hs
    have h4 : i2 ^ 2 * (C2 * κ ^ 2 + C1 * κ) = i2 ^ 2 * C2 * κ ^ 2 + i2 ^ 2 * C1 * κ := by ring
    rw [h4, h1, h2, h3, hi2, hi3, hJ2, hJ3]; ring
  have hr : 0 < C1 + 2 * C2 * κ := by
    apply pos_l i2p
    have h1 : i2 ^ 2 * (C1 + 2 * C2 * κ) = (B2 - B3) * (E * (B2 + B3) + 4 * n * B2 * B3) := by
      have h2 : i2 ^ 2 * C1 = E * i2 ^ 2 - 4 * J3 * i2 + 4 * J2 * i3 - E * i3 ^ 2 := by rw [e1]; linear_combination -(4 * J3 * i2) * hii + (4 * J2 * i3 - E * i3 ^ 2) * hs
      have h3 : i2 ^ 2 * C2 = 4 * E * i2 + 4 * (J2 - J3 - E * i3) := by rw [e2]; linear_combination (4 * E * i2) * hii + (4 * (J2 - J3 - E * i3)) * hs
      have h4 : i2 ^ 2 * (C1 + 2 * C2 * κ) = i2 ^ 2 * C1 + 2 * (i2 ^ 2 * C2) * κ := by ring
      rw [h4, h2, h3, hi2, hi3, hJ2, hJ3]; ring
    rw [h1]; positivity
  have hq : 0 < C1 + C2 * κ := by
    apply pos_l i2p
    have h1 : i2 ^ 2 * (C1 + C2 * κ) = (B2 - B3) * (E * (B2 + B3 - 4 * κ) + 4 * n * (B2 * B3 - κ * (B2 + B3))) := by
      have h2 : i2 ^ 2 * C1 = E * i2 ^ 2 - 4 * J3 * i2 + 4 * J2 * i3 - E * i3 ^ 2 := by rw [e1]; linear_combination -(4 * J3 * i2) * hii + (4 * J2 * i3 - E * i3 ^ 2) * hs
      have h3 : i2 ^ 2 * C2 = 4 * E * i2 + 4 * (J2 - J3 - E * i3) := by rw [e2]; linear_combination (4 * E * i2) * hii + (4 * (J2 - J3 - E * i3)) * hs
      have h4 : i2 ^ 2 * (C1 + C2 * κ) = i2 ^ 2 * C1 + i2 ^ 2 * C2 * κ := by ring
      rw [h4, h2, h3, hi2, hi3, hJ2, hJ3]; ring
    rw [h1]; exact mul_pos d hQ
  have hrt : rt = C1 + 2 * C2 * κ := by
    rw [er]; apply mul_isq hr
    rw [ed, root]; ring
  have h5 : C1 + rt = 2 * (C1 + C2 * κ) := by rw [hrt]; ring
  have h6 : (C1 + C2 * κ) * (C1 + C2 * κ)⁻¹ = 1 := mul_inv_cancel₀ hq.ne'
  rw [ek, h5, root, mul_inv]; linear_combination κ * h6

/-! ### `Ph02^-5` -/

theorem chE_vals {T a b u p s2 : ℝ} {z : SChZ ℝ} {c : SChC ℝ} {o : SChE ℝ} (hp : 0 < p) (hpN : p ^ 2 = a ^ 2 + b ^ 2) (h : PC2 T a b u p z c) (ec : EchC z p s2 c) (e : EchE z c o) :
    o.R2 = KD.k5r a b ∧ T * o.L2 = KD.k5i a b ∧ T ^ 2 * o.et2 = u * KD.k5r a b + 3 / 2 * c.i2 := by
  have ipp : p * p⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
  have hN5 : (a ^ 2 + b ^ 2) ^ 5 ≠ 0 := by rw [← hpN]; positivity
  have ip5 : c.ip5 = p⁻¹ ^ 5 := by rw [ec.ip5, ec.ip2, ec.ip]; ring
  have ip3 : c.ip2 * c.ip = p⁻¹ ^ 3 := by rw [ec.ip2, ec.ip]; ring
  have p5 : p ^ 5 * p⁻¹ ^ 5 = 1 := by rw [← mul_pow, ipp, one_pow]
  have p3 : p ^ 3 * p⁻¹ ^ 3 = 1 := by rw [← mul_pow, ipp, one_pow]
  have iT : c.Th * o.iT = 1 := by rw [e.iT]; exact mul_inv_cancel₀ h.Th0
  have c2 := h.c2
  have c5 : o.c5 * p ^ 5 = a ^ 5 - 10 * a ^ 3 * b ^ 2 + 5 * a * b ^ 4 := by
    have h1 : o.c5 * p ^ 5 = (c.co * p) * (4 * (z.c2 * p ^ 2) ^ 2 - 2 * (z.c2 * p ^ 2) * p ^ 2 - (p ^ 2) ^ 2) := by rw [e.c5, e.cc]; ring
    rw [h1, h.co, c2, hpN]; ring
  have s5 : o.s5 * p ^ 5 = 5 * a ^ 4 * b - 10 * a ^ 2 * b ^ 3 + b ^ 5 := by
    have h1 : o.s5 * p ^ 5 = (c.si * p) * (4 * (z.c2 * p ^ 2) ^ 2 + 2 * (z.c2 * p ^ 2) * p ^ 2 - (p ^ 2) ^ 2) := by rw [e.s5, e.cc]; ring
    rw [h1, h.si, c2, hpN]; ring
  have hR : o.R2 = KD.k5r a b := by
    unfold KD.k5r
    rw [eq_div_iff hN5, e.R2, ip5, ← hpN]
    linear_combination c5 + (o.c5 * p ^ 5) * p5
  have hT := h.Th
  have hL : T * o.L2 = KD.k5i a b := by
    unfold KD.k5i
    rw [eq_div_iff hN5, e.L2, e.p8, ip5, ip3, ← hpN]
    linear_combination -s5 + (p⁻¹ ^ 5 * p⁻¹ ^ 3 * (o.s5 * o.iT) * p ^ 10) * hT - (p⁻¹ ^ 5 * p⁻¹ ^ 3 * o.s5 * p ^ 13) * iT - (o.s5 * p ^ 5 * (p ^ 3 * p⁻¹ ^ 3)) * p5 - (o.s5 * p ^ 5) * p3
  refine ⟨hR, hL, ?_⟩
  rw [← hR, e.R2, e.et2, e.p8, ip5, ip3, ec.i2, ip5, h.uh]
  have hT2 : T ^ 2 = p ^ 6 * c.Th ^ 2 := by rw [← hT]; ring
  rw [hT2]
  linear_combination (p⁻¹ ^ 5 * (p ^ 3 * p⁻¹ ^ 3) ^ 2 * (3 / 2 * c.i2h + u * o.c5) * (c.Th * o.iT + 1)) * iT + (p⁻¹ ^ 5 * (3 / 2 * c.i2h + u * o.c5) * (p ^ 3 * p⁻¹ ^ 3 + 1)) * p3

/-! ### charts 3 and 4 -/

/-- `1/K < 1`, because `J3 <= E` -/
theorem ka_lt_one {T a b u t E κ m : ℝ} {y : SBody ℝ} (ha : 0 < a) (h : PB T a b u y) (ey : Ebody (T * T) t y) (t0 : 0 < t) (t1 : 0 < 1 - 3 * t) (hE : E = 1 + T ^ 2) (hm : 0 < m)
    (hJ : y.J = m + E * κ) : κ < 1 := by
  have hz : y.z = T ^ 2 * t ^ 2 := by rw [ey.z, ey.st]; ring
  have hz0 : 0 ≤ y.z := by rw [hz]; positivity
  have rp : 0 < y.rr := pos_l ha (by rw [mul_comm, h.rr]; exact one_pos)
  have r1 : y.rr ≤ 1 := by
    by_contra h1
    have h2 : 1 < y.rr ^ 3 := one_lt_pow₀ (not_le.mp h1) (by norm_num)
    rw [h.rr3, ey.q] at h2
    have h3 : 0 ≤ y.z * (1 - 3 * t) := mul_nonneg hz0 t1.le
    linarith
  have D1 : 1 ≤ y.D := by rw [ey.D]; linarith
  have g0 : 0 < y.iD := pos_l h.D0 (by rw [mul_comm, h.gD]; exact one_pos)
  have g1 : y.iD ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left D1 g0.le
    rw [h.gD] at h1; linarith
  have e0 : 0 < y.e := by rw [ey.e]; exact mul_pos rp g0
  have e1 : y.e ≤ 1 := by rw [ey.e]; exact mul_le_one₀ r1 g0.le g1
  have ee0 : 0 ≤ y.ee := by rw [ey.ee]; exact (mul_pos e0 e0).le
  have ee1 : y.ee ≤ 1 := by rw [ey.ee]; exact mul_le_one₀ e1 e0.le e1
  have hLa : y.La ≤ E := by
    rw [ey.La, ey.st, hE]
    have h1 : 0 ≤ T ^ 2 * (1 - 2 * t) := mul_nonneg (sq_nonneg T) (by linarith)
    linarith
  have hE0 : 0 < E := by rw [hE]; positivity
  have h1 : y.J ≤ E := by
    rw [ey.J]
    have h2 : y.ee * y.La ≤ y.ee * E := mul_le_mul_of_nonneg_left hLa ee0
    have h3 : y.ee * E ≤ 1 * E := mul_le_mul_of_nonneg_right ee1 hE0.le
    linarith
  rw [hJ] at h1
  have h2 : E * κ < E * 1 := by linarith
  exact lt_of_mul_lt_mul_left h2 hE0.le

theorem chartC_link : ChartCLink := by
  intro k hT hp z s2 c y d hz hs hc hy hd
  obtain ⟨xi, h⟩ := facts (br_of_tyr hT)
  have a0 := hT.a2
  have hN0 : 0 < k.a2 ^ 2 + k.b2 ^ 2 := by positivity
  have hpN : k.pp ^ 2 = k.a2 ^ 2 + k.b2 ^ 2 := by unfold KD.pp; exact Real.sq_sqrt hN0.le
  have p0 : 0 < k.pp := by unfold KD.pp; exact Real.sqrt_pos.mpr hN0
  have t3 := tb_mul hT.a3
  have ez : EchZ k.pp k.dk k.tb z := by rw [hz]; exact chZ_E _ _ _
  have ec : EchC z k.pp s2 c := by rw [hc]; exact chC_E _ _ _
  have ed : EchD z c k.dk k.tb y d := by rw [hd]; exact chD_E _ _ _ _ _
  -- the stage `chZ`
  have r33 : z.r33 = 1 - 3 * k.tb := by rw [ez.r33]; ring
  have r0 : 0 < z.r33 := by rw [r33]; exact tb_lt hT
  obtain ⟨ρ, ρ0, ρ3, ρr, ρ2⟩ := cbrt_vals r0
  have hρ : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ ρ0.ne'
  have rs : z.rs = ρ := by rw [ez.rs, ez.wr, ρr, ← ρ3]; linear_combination (ρ * (ρ * ρ⁻¹ + 1)) * hρ
  have rr2 : z.rr2 = ρ ^ 2 := by rw [ez.rr2, rs]; ring
  have hN2 : (k.a2 ^ 2 + k.b2 ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hN0.ne'
  have kap : z.kap * (k.a2 ^ 2 + k.b2 ^ 2) ^ 2 = k.a2 ^ 2 - k.b2 ^ 2 := by
    have h1 : k.rs2 = ρ ^ 2 := by unfold KD.rs2; rw [← r33]; exact ρ2
    rw [ez.kap, rr2]; unfold KD.dk; rw [h1, add_sub_cancel]; exact div_mul_cancel₀ _ hN2
  have c2 : z.c2 * k.pp ^ 2 = k.a2 ^ 2 - k.b2 ^ 2 := by rw [ez.c2, ez.p2, ← kap, ← hpN]; ring
  have hd2 : z.d2 = (2 * k.a2 * k.b2 / k.pp ^ 2) ^ 2 := by
    rw [div_pow, eq_div_iff (pow_ne_zero 2 (pow_ne_zero 2 p0.ne')), ez.d2]
    have h1 : (1 - z.c2 * z.c2) * (k.pp ^ 2) ^ 2 = (k.pp ^ 2) ^ 2 - (z.c2 * k.pp ^ 2) ^ 2 := by ring
    rw [h1, c2, hpN]; ring
  have hs2 : s2 * k.pp ^ 2 = 2 * k.a2 * k.b2 := by
    have h1 : s2 = 2 * k.a2 * k.b2 / k.pp ^ 2 := by
      rw [hs, hd2]
      rcases lt_or_gt_of_ne k.hT with hT0 | hT0
      · have hb : 0 < k.b2 := pos_n hT0 hT.b2
        rw [if_pos hT0]; exact Real.sqrt_sq (by positivity)
      · have hb : k.b2 < 0 := neg_l hT0 hT.b2
        rw [if_neg (not_lt.mpr hT0.le)]
        have h2 : (2 * k.a2 * k.b2 / k.pp ^ 2) ^ 2 = (2 * k.a2 * -k.b2 / k.pp ^ 2) ^ 2 := by ring
        have hb' : 0 < -k.b2 := by linarith
        have h3 : 0 ≤ 2 * k.a2 * -k.b2 / k.pp ^ 2 := by positivity
        rw [h2, Real.sqrt_sq h3]; ring
    rw [h1]; exact div_mul_cancel₀ _ (pow_ne_zero 2 p0.ne')
  -- the stage `chC` and the body 3
  have PX := chC_vals a0 k.hT k.hu p0 hpN k.c2r k.c2i kap ez.p2 ez.p3 ez.c2 hs2 ec
  have cs : c.s = k.T * k.T := by rw [ec.s, PX.hT]
  have ey : Ebody (k.T * k.T) k.tb y := by rw [hy, cs]; exact body_E _ _
  have PY := body_ok hT.a3 k.hT t3 k.c3r k.c3i ey
  obtain ⟨n, n0, i2, i3, J2, J3, hS⟩ := ij_vals h PX.i2 PX.J2 PY.i PY.J
  have κ0 : 0 < k.K⁻¹ := inv_pos.mpr h.K0
  have κ1 : k.K⁻¹ < 1 := ka_lt_one hT.a3 PY ey (tb_pos hT) (tb_lt hT) rfl (mul_pos n0 (pow_pos h.B3 2)) J3
  have hN1 : k.a2 ^ 2 + k.b2 ^ 2 < (9 / 16) ^ 2 := by rw [← hpN]; exact pow_lt_pow_left₀ hp p0.le (by norm_num)
  obtain ⟨-, big⟩ := i2_big a0 k.hT hT.u hT.b2 hN1 k.c2r k.c2i PX.i2
  have hE : c.E = k.E := by rw [ec.E, cs]; unfold KD.E; ring
  have hQ : 0 < k.E * (k.B2 + k.B3 - 4 * k.K⁻¹) + 4 * n * (k.B2 * k.B3 - k.K⁻¹ * (k.B2 + k.B3)) := by
    refine Qpos (by unfold KD.E; linarith [sq_nonneg k.T]) κ0 κ1 n0 h.B2 h.B3 (by linarith [h.d]) hN0 hN1 i2 big ?_
    -- `n B2^2 N <= J2 N <= 1`
    have h1 : n * k.B2 ^ 2 ≤ c.J2 := by rw [J2]; linarith [mul_pos h.E0 κ0]
    have h2 : c.J2 * (k.a2 ^ 2 + k.b2 ^ 2) ≤ 1 := by
      have h3 : (k.a2 ^ 2 + k.b2 ^ 2) * (c.J2 * (k.a2 ^ 2 + k.b2 ^ 2)) ≤ (k.a2 ^ 2 + k.b2 ^ 2) * 1 := by
        have h4 : (k.a2 ^ 2 + k.b2 ^ 2) * (c.J2 * (k.a2 ^ 2 + k.b2 ^ 2)) = k.a2 ^ 2 - k.b2 ^ 2 + 2 * k.a2 * (k.T * k.b2) := by linear_combination PX.J2
        rw [h4]; linarith [sq_nonneg k.b2, mul_neg_of_pos_of_neg a0 hT.b2]
      exact le_of_mul_le_mul_left h3 hN0
    linarith [mul_le_mul_of_nonneg_right h1 hN0.le]
  -- the stage `chD`
  have hij : c.ij = c.ii * c.ii := ec.ij
  have ka : d.ka = k.K⁻¹ := by
    refine chD_ka κ0 h.E0 h.B2 h.B3 h.d n0 i2 i3 J2 J3 PX.ii hQ ?_ ?_ ?_ ed.di ed.rt ed.ka
    · rw [ed.C1, hE, hij, ed.ie]
    · rw [ed.C0, hij, ed.ie]
    · rw [ed.C2, hE, hij]
  have B2 : d.B2 = k.B2 := by rw [ed.B2, ka, i2]; ring
  have B3 : d.B3 = k.B3 := by rw [ed.B3, ka, i3]; ring
  have dd : d.d = k.B2 - k.B3 := by rw [ed.d, i2, i3]; ring
  -- `J3 - r^2 = s de`
  have hyz : y.z = k.T * k.T * d.bb := by rw [ey.z, ey.st, ed.bb]; ring
  have hsum : y.rr * y.rr + y.rr * ρ + ρ ^ 2 ≠ 0 := by
    have rp : 0 < y.rr := pos_l hT.a3 (by rw [mul_comm, PY.rr]; exact one_pos)
    positivity
  have hig : d.ig * (y.rr * y.rr + y.rr * ρ + ρ ^ 2) = 1 := by rw [ed.ig, rs, rr2]; exact inv_mul_cancel₀ hsum
  have hg : k.T * k.T * d.g = y.rr ^ 2 - ρ ^ 2 := by
    have h1 : y.rr ^ 3 - ρ ^ 3 = k.T * k.T * (d.bb * (k.tb + -3)) := by rw [PY.rr3, ey.q, ρ3, r33, hyz]; ring
    rw [ed.g, rs]; linear_combination -((y.rr + ρ) * d.ig) * h1 + ((y.rr ^ 2 - ρ ^ 2)) * hig
  have hde : k.T * k.T * d.de = y.J - ρ ^ 2 := by
    have h1 : y.La - y.D ^ 2 = k.T * k.T * (2 * k.tb + -3 * d.bb - y.z * d.bb) := by
      have h2 : y.La = 1 + 2 * (k.T * k.T * k.tb) - y.z := by rw [ey.La, ey.st]
      rw [h2, ey.D]; linear_combination (-3 - y.z) * hyz
    rw [ed.de, rr2, ey.J, ey.ee, ey.e]
    linear_combination (y.La * (y.iD * y.iD)) * hg - (ρ ^ 2 * (y.iD * y.iD)) * h1 - (ρ ^ 2 * (y.iD * y.D + 1)) * PY.gD
  have S22 : d.S22 = k.S22 := by
    have hB : k.B2 * k.B2⁻¹ = 1 := mul_inv_cancel₀ h.B2.ne'
    have hx : d.x = k.B3 * k.B2⁻¹ := by rw [ed.x, B2, B3]
    have hx0 : 0 < d.x := by rw [hx]; exact mul_pos h.B3 (inv_pos.mpr h.B2)
    have hx1 : d.x < 1 := by rw [hx, ← hB]; exact mul_lt_mul_of_pos_right (by linarith [h.d]) (inv_pos.mpr h.B2)
    have hx2 : 1 - d.x * d.x ≠ 0 := by
      have h1 : 0 < (1 - d.x) * (1 + d.x) := mul_pos (by linarith) (by linarith)
      have h2 : 1 - d.x * d.x = (1 - d.x) * (1 + d.x) := by ring
      rw [h2]; exact h1.ne'
    have h1 : k.dk - c.pch - c.s * d.de = k.S22 * (1 - d.x * d.x) := by
      have h2 : k.dk = z.kap - ρ ^ 2 := by rw [ez.kap, rr2]; ring
      have h3 : c.J2 = z.kap - c.pch := ec.J2
      have h4 : k.B3 = d.x * k.B2 := by rw [hx]; linear_combination -k.B3 * hB
      rw [J3, h4] at hde
      rw [cs, hS, h2]
      linear_combination -hde - h3 + J2
    rw [ed.S22, h1, mul_assoc, mul_inv_cancel₀ hx2, mul_one]
  -- the results
  refine ⟨by rw [hd2]; exact sq_nonneg _, ?_, ?_⟩
  · refine ⟨PX.hT, ?_, hE, PX.hu, PY.u, ?_, B2, B3, dd, S22, ?_, S22, ?_, PY.w⟩
    · change c.s = k.T ^ 2; rw [cs]; ring
    · change d.ka = 1 / k.K; rw [ka, one_div]
    · change Real.sqrt d.S22 = Real.sqrt k.S22; rw [S22]
    · change k.pp * c.co = k.a2; rw [mul_comm]; exact PX.co
  · obtain ⟨r2, l2, et2⟩ := chE_vals p0 hpN PX ec (chE_E z c)
    obtain ⟨r3, l3, et3⟩ := k5_vals hT.a3 t3 PY ey (bodyE_E y k.tb)
    rw [i2] at et2
    rw [i3] at et3
    refine ⟨r2, l2, r3, l3, ?_, ?_⟩
    · rw [div_eq_mul_inv 2 k.K]; exact et2
    · rw [div_eq_mul_inv 2 k.K]; exact et3

end KSL

#print axioms KSL.chartC_link
