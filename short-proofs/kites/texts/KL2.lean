import KL1

set_option autoImplicit false

/-!
# KL2.lean: from the kite with `pi <= -1` in the frame `T = -t < 0` to the reduced form `Rd`
-/

namespace KS

/-- HoldC for `nu <= 1`, `r = rho`, `W = 1 + w + w^2` -/
theorem hold1 {P m n a2 a3 g y v E r W nu : ℝ} (hP : 0 < P) (hm : 0 < m) (hn : 0 < n) (hE : 0 < E) (hr : 0 < r) (hW : 0 < W) (hg : 1 < g)
    (hnu : g * nu = 1 + r) (em : m * (y * E) = 2 * (1 + P ^ 3) * r) (en : n * (v * E) = 2 * (1 + P ^ 3) * (1 + r)) (eg : (1 + P ^ 3) * (g ^ 3 - 1) = y * v * E)
    (hA : y * nu ≤ 3 * (1 - a2)) (hB : (a3 - 1) * W ≤ E * v)
    (hH : (1 + P) + 2 * m * (1 - a2) < 2 * n * (a3 - 1) + m * n * (g - 1)) : W < 4 * (P ^ 2 - P + 1) * (1 + r) := by
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = 1 + P ^ 3 := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  rw [← hτ] at em en eg
  have hg0 : 0 < g := by linarith
  have e1 : m * n * (g - 1) * E * (1 + g + g ^ 2) = 4 * τ * r * (1 + r) := by
    have : τ * (m * n * (g - 1) * E * (1 + g + g ^ 2)) = τ * (4 * τ * r * (1 + r)) := by
      linear_combination (m * n * E) * eg + (n * (v * E)) * em + (2 * τ * r) * en
    exact mul_left_cancel₀ hτ0.ne' this
  have hmn : 0 < m * n * (g - 1) * E := by have : 0 < g - 1 := by linarith
                                           positivity
  have e2 : 3 * (m * n * (g - 1) * E) ≤ 4 * τ * r * nu := by
    have i1 : (m * n * (g - 1) * E) * (3 * g) ≤ (m * n * (g - 1) * E) * (1 + g + g ^ 2) := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (g - 1)]) hmn.le
    rw [e1, ← hnu] at i1
    have i2 : (3 * (m * n * (g - 1) * E)) * g ≤ (4 * τ * r * nu) * g := by linarith
    exact le_of_mul_le_mul_right i2 hg0
  have e3 : 4 * τ * r * nu ≤ 3 * (2 * m * (1 - a2) * E) := by
    have i1 := mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ 2 * m * E)
    have i2 : 2 * m * E * (y * nu) = 4 * τ * r * nu := by linear_combination (2 * nu) * em
    linarith
  have e4 : 1 + P < 2 * n * (a3 - 1) := by
    have i1 : (m * n * (g - 1)) * E ≤ (2 * m * (1 - a2)) * E := by linarith
    have := le_of_mul_le_mul_right i1 hE
    linarith
  have e5 : 2 * n * (a3 - 1) * W ≤ 4 * τ * (1 + r) := by
    have i1 := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 2 * n)
    linarith
  have e6 := mul_lt_mul_of_pos_right e4 hW
  have e7 : (1 + P) * W < (1 + P) * (4 * (P ^ 2 - P + 1) * (1 + r)) := by
    have : (1 + P) * (4 * (P ^ 2 - P + 1) * (1 + r)) = 4 * τ * (1 + r) := by rw [hτ]; ring
    rw [this]; linarith
  exact lt_of_mul_lt_mul_left e7 (by linarith)

/-- HoldC for `nu > 1` -/
theorem hold2 {P m n a2 a3 g y v E r W s : ℝ} (hP : 0 < P) (hm : 0 < m) (hn : 0 < n) (hE : 0 < E) (hW : 0 < W) (hg : 1 < g) (hs : 0 < s)
    (hrs : r = g * s) (em : m * (y * E) = 2 * (1 + P ^ 3) * r) (en : n * (v * E) = 2 * (1 + P ^ 3) * (1 + r)) (eg : (1 + P ^ 3) * (g ^ 3 - 1) = y * v * E)
    (hA : y ≤ 3 * (1 - a2)) (hB : (a3 - 1) * W ≤ E * v)
    (hH : (1 + P) + 2 * m * (1 - a2) < 2 * n * (a3 - 1) + m * n * (g - 1)) :
    3 * E * W < 4 * (P ^ 2 - P + 1) * (3 * E * (1 + r) + W * (s ^ 2 - (r - s) * (1 - s))) := by
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = 1 + P ^ 3 := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  rw [← hτ] at em en eg
  have hG : 0 < 1 + g + g ^ 2 := by positivity
  have e1 : m * n * (g - 1) * E * (1 + g + g ^ 2) = 4 * τ * r * (1 + r) := by
    have : τ * (m * n * (g - 1) * E * (1 + g + g ^ 2)) = τ * (4 * τ * r * (1 + r)) := by
      linear_combination (m * n * E) * eg + (n * (v * E)) * em + (2 * τ * r) * en
    exact mul_left_cancel₀ hτ0.ne' this
  have e2 : 3 * (m * n * (g - 1) * E) - 4 * τ * r ≤ 4 * τ * (s ^ 2 - (r - s) * (1 - s)) := by
    have i0 : 0 ≤ s * (g - 1) ^ 2 * (g * s + 1) := by have : 0 < g := by linarith
                                                      positivity
    have i1 : (3 * (m * n * (g - 1) * E) - 4 * τ * r) * (1 + g + g ^ 2) ≤ (4 * τ * (s ^ 2 - (r - s) * (1 - s))) * (1 + g + g ^ 2) := by
      have i2 : (4 * τ * (s ^ 2 - (r - s) * (1 - s))) * (1 + g + g ^ 2) - (3 * (m * n * (g - 1) * E) - 4 * τ * r) * (1 + g + g ^ 2) = 4 * τ * (s * (g - 1) ^ 2 * (g * s + 1)) := by
        rw [hrs] at e1 ⊢; linear_combination (-3) * e1
      have := mul_nonneg (by linarith : 0 ≤ 4 * τ) i0
      linarith
    exact le_of_mul_le_mul_right i1 hG
  have e3 : 4 * τ * r ≤ 3 * (2 * m * (1 - a2) * E) := by
    have i1 := mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ 2 * m * E)
    linarith
  have e4 : 3 * (1 + P) * E < 3 * (2 * n * (a3 - 1)) * E + 4 * τ * (s ^ 2 - (r - s) * (1 - s)) := by
    have := mul_lt_mul_of_pos_right hH hE
    linarith
  have e5 : 2 * n * (a3 - 1) * W ≤ 4 * τ * (1 + r) := by
    have i1 := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 2 * n)
    linarith
  have e6 := mul_lt_mul_of_pos_right e4 hW
  have e8 := mul_le_mul_of_nonneg_left e5 (by linarith : 0 ≤ 3 * E)
  have e7 : (1 + P) * (3 * E * W) < (1 + P) * (4 * (P ^ 2 - P + 1) * (3 * E * (1 + r) + W * (s ^ 2 - (r - s) * (1 - s)))) := by
    have : (1 + P) * (4 * (P ^ 2 - P + 1) * (3 * E * (1 + r) + W * (s ^ 2 - (r - s) * (1 - s)))) = 4 * τ * (3 * E * (1 + r) + W * (s ^ 2 - (r - s) * (1 - s))) := by rw [hτ]; ring
    rw [this]; linarith
  exact lt_of_mul_lt_mul_left e7 (by linarith)

namespace Pr

variable {m n pi g t u v a2 b2 a3 b3 x2 x3 W2 W3 : ℝ} (h : Pr m n pi g t u v a2 b2 a3 b3 x2 x3 W2 W3)
include h

/-- `K (X_j / (L g))^2 = X_j |Y_j|` -/
theorem Kq {X Y : ℝ} (hg : 0 < g) (hXY : X * (W3 - W2) = Y * (x2 - x3)) : 4 * pi ^ 2 * (X / ((x2 - x3) * g)) ^ 2 = X * Y := by
  have hL := h.hL
  have hLg : (x2 - x3) * g ≠ 0 := (mul_pos hL hg).ne'
  rw [← h.d23, div_pow, mul_div_assoc', div_eq_iff (pow_ne_zero 2 hLg)]
  linear_combination (g ^ 2 * (x2 - x3) * X) * hXY

set_option maxHeartbeats 4000000 in
/-- the reduced form -/
theorem rd (hp : pi ≤ -1) (hz3 : m * (x2 - x3) < 2 * x3) : ∃ s z, Rd t (-pi) (-u) a2 (-b2) v g s z := by
  obtain ⟨ha2, ha3, hu, hv, hb2, hb3, h33, hpi⟩ := h.main
  have ht := h.ht
  have hL := h.hL
  have hD := h.hD
  have hK := h.hK
  have hB2 := h.B2
  have hB3 := h.B3
  have hP : 1 ≤ -pi := by linarith
  have hP0 : 0 < -pi := by linarith
  have hE : 0 < 1 + t ^ 2 := by positivity
  have hy : 0 < -u := by linarith
  have hτ : 0 < 1 + (-pi) ^ 3 := by positivity
  have hg : 1 < g := h.t3sign_p (by
    have h1 : pi ^ 3 - 1 < 0 := by nlinarith [sq_nonneg (pi + 1 / 2)]
    exact mul_pos_of_neg_of_neg h1 (mul_neg_of_neg_of_pos hu hv))
  have hg0 : 0 < g := by linarith
  have hX3 := h.X3pos ha3
  have hX2 := h.X2pos ha2
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = x3 - t := ⟨_, rfl⟩
  obtain ⟨L, hLd⟩ : ∃ L : ℝ, L = x2 - x3 := ⟨_, rfl⟩
  have hX0 : 0 < X := by rw [hX]; exact hX3
  have hL0 : 0 < L := by rw [hLd]; exact hL
  obtain ⟨s, hsd⟩ : ∃ s : ℝ, s = X / (L * g) := ⟨_, rfl⟩
  have hs : 0 < s := by rw [hsd]; positivity
  have hgs : g * s = X / L := by rw [hsd]; field_simp
  have hnu : 1 / g + s = (x2 - t) / (L * g) := by
    rw [hsd]; have : x2 - t = L + X := by rw [hLd, hX]; ring
    rw [this]; field_simp
  -- `K s^2`, `K nu^2`
  have ks : 4 * pi ^ 2 * s ^ 2 = X * (t - W3) := by rw [hsd, hLd, hX]; exact h.Kq hg0 h.gx3
  have kn : 4 * pi ^ 2 * (1 / g + s) ^ 2 = (x2 - t) * (t - W2) := by rw [hnu, hLd]; exact h.Kq hg0 h.gx2
  have hN2 : 0 < (a2 ^ 2 + b2 ^ 2) ^ 2 := by have := hB2.S_pos; positivity
  have hN3 : 0 < (a3 ^ 2 + b3 ^ 2) ^ 2 := by have := hB3.S_pos; positivity
  have hY2 := hB2.Yr_pos
  have hY3 := hB3.Yr_pos
  have j2 : 4 * pi ^ 2 * (a2 ^ 2 - b2 ^ 2 + 2 * a2 * b2 * t) = (a2 ^ 2 + b2 ^ 2) ^ 2 * (1 + t ^ 2 + 4 * pi ^ 2 * (1 / g + s) ^ 2) := by
    rw [kn, hB2.Yr_id]; ring
  have j3 : 4 * pi ^ 2 * (a3 ^ 2 - b3 ^ 2 + 2 * a3 * b3 * t) = (a3 ^ 2 + b3 ^ 2) ^ 2 * (1 + t ^ 2 + 4 * pi ^ 2 * s ^ 2) := by
    rw [ks, hX, hB3.Yr_id]; ring
  -- `z`
  obtain ⟨z, hz, hz2⟩ : ∃ z : ℝ, 0 < z ∧ z ^ 2 = (1 + t ^ 2 + 4 * pi ^ 2 * s ^ 2) / (1 + t ^ 2) :=
    ⟨Real.sqrt ((1 + t ^ 2 + 4 * pi ^ 2 * s ^ 2) / (1 + t ^ 2)), Real.sqrt_pos.mpr (by positivity), Real.sq_sqrt (by positivity)⟩
  have hzs : (1 + t ^ 2) * z ^ 2 = 1 + t ^ 2 + 4 * pi ^ 2 * s ^ 2 := by rw [hz2]; field_simp
  -- `w = 2 P / z`
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 2 * (-pi) / z := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; positivity
  have hwz : w * z = 2 * (-pi) := by rw [hw]; field_simp
  have hwJ : w ^ 2 * (a3 ^ 2 - b3 ^ 2 + 2 * a3 * b3 * t) = (1 + t ^ 2) * (a3 ^ 2 + b3 ^ 2) ^ 2 := by
    have e1 : z ^ 2 * (w ^ 2 * (a3 ^ 2 - b3 ^ 2 + 2 * a3 * b3 * t)) = z ^ 2 * ((1 + t ^ 2) * (a3 ^ 2 + b3 ^ 2) ^ 2) := by
      have e2 : z ^ 2 * w ^ 2 = 4 * pi ^ 2 := by rw [← mul_pow, mul_comm z w, hwz]; ring
      rw [← hzs] at j3
      linear_combination (a3 ^ 2 - b3 ^ 2 + 2 * a3 * b3 * t) * e2 + j3
    exact mul_left_cancel₀ (pow_pos hz 2).ne' e1
  have hWz : z ^ 2 * (1 + w + w ^ 2) = z ^ 2 + 2 * (-pi) * z + 4 * (-pi) ^ 2 := by
    linear_combination (z + w * z + 2 * (-pi)) * hwz
  have hW0 : 0 < 1 + w + w ^ 2 := by positivity
  -- masses
  have em : m * ((-u) * (1 + t ^ 2)) = 2 * (1 + (-pi) ^ 3) * (g * s) := by
    rw [hgs, mul_div_assoc', eq_div_iff hL0.ne', hLd, hX]; linear_combination h.r3
  have en : n * (v * (1 + t ^ 2)) = 2 * (1 + (-pi) ^ 3) * (1 + g * s) := by
    have e1 : 1 + g * s = (x2 - t) / L := by rw [hgs, eq_div_iff hL0.ne', add_mul, div_mul_cancel₀ _ hL0.ne', hLd, hX]; ring
    rw [e1, mul_div_assoc', eq_div_iff hL0.ne', hLd]; linear_combination h.r2
  have eg : (1 + (-pi) ^ 3) * (g ^ 3 - 1) = -u * v * (1 + t ^ 2) := by linear_combination -h.htt
  have hB : (a3 - 1) * (1 + w + w ^ 2) ≤ (1 + t ^ 2) * v := hB3.A2 ha3 hb3 h33 hv hwJ
  have hH : (1 + -pi) + 2 * m * (1 - a2) < 2 * n * (a3 - 1) + m * n * (g - 1) := by linarith [h.hH]
  have hA := A1low (a := a2) (B := -b2) (y := -u) (Y := a2 ^ 2 - b2 ^ 2 + 2 * a2 * b2 * t) ha2 (hB2.A_lt ha2 hu) (by linear_combination h.c2r) hy
    (by linear_combination -hB2.I3) hY2
  rw [neg_sq] at hA
  have hν0 : 0 < 1 / g + s := by positivity
  have hgn : g * (1 / g + s) = 1 + g * s := by field_simp
  -- `Yr2 >= N2 nu^2`
  have hJn : (a2 ^ 2 + b2 ^ 2) ^ 2 * (1 / g + s) ^ 2 ≤ a2 ^ 2 - b2 ^ 2 + 2 * a2 * b2 * t := by
    have e1 : 4 * pi ^ 2 * ((a2 ^ 2 + b2 ^ 2) ^ 2 * (1 / g + s) ^ 2) ≤ 4 * pi ^ 2 * (a2 ^ 2 - b2 ^ 2 + 2 * a2 * b2 * t) := by
      rw [j2]; have := mul_pos hN2 hE; linarith
    exact le_of_mul_le_mul_left e1 hK
  refine ⟨s, z, ?_⟩
  exact {
    ht := ht
    hP := hP
    hE := by
      have p2 : 1 ≤ (-pi) ^ 2 := one_le_pow₀ hP
      rcases h.main2.1 with h1 | h1
      · have := pow_lt_one₀ ht.le h1 (n := 2) (by norm_num)
        linarith
      · rw [neg_sq]; exact h1.le
    hy := hy
    ha := ha2
    hB := by linarith
    c1 := by linear_combination h.c2r
    c2 := by linear_combination -h.c2i
    hy32 := by have := hB2.eta32 ha2 hb2; linarith
    hv := hv
    hg := hg
    hs := hs
    hz := hz
    hgv := eg
    hzs := by rw [neg_sq]; exact hzs
    hJ := by rw [neg_sq, neg_sq]; linear_combination j2
    hRB := by
      have e1 := mul_le_mul_of_nonneg_right (hB3.RB hwJ) (pow_pos hz 12).le
      have e2 : w ^ 12 * z ^ 12 = (8 * (-pi) ^ 3) ^ 4 := by rw [← mul_pow, hwz]; ring
      rw [e2] at e1
      refine le_trans (le_of_eq ?_) e1
      ring
    hT := by
      intro h1
      have e1 := hB2.AJ ha2 hb2 hu h1
      have e2 : (a2 ^ 2 + b2 ^ 2) ^ 2 * (1 / g + s) ^ 2 ≤ (a2 ^ 2 + b2 ^ 2) ^ 2 * 1 := by linarith
      have e3 := le_of_mul_le_mul_left e2 hN2
      have e4 : 1 / g + s ≤ 1 := by
        by_contra h2; push Not at h2
        exact absurd (one_lt_pow₀ h2 (n := 2) (by norm_num)) (not_lt.mpr e3)
      rw [← hgn]; exact mul_le_of_le_one_right hg0.le e4
    hH1 := by
      intro h1
      have hν1 : 1 / g + s ≤ 1 := by
        rw [← hgn] at h1
        by_contra h2; push Not at h2
        exact absurd (lt_mul_of_one_lt_right hg0 h2) (not_lt.mpr h1)
      have hA' : -u * (1 / g + s) ≤ 3 * (1 - a2) := by
        rcases le_total ((a2 ^ 2 + b2 ^ 2) ^ 2) (a2 ^ 2 - b2 ^ 2 + 2 * a2 * b2 * t) with h2 | h2
        · have := hA.1 h2
          linarith [mul_le_mul_of_nonneg_left hν1 hy.le]
        · have e1 := hA.2 h2
          have e2 : (a2 ^ 2 + b2 ^ 2) ^ 2 * (-u * (1 + (1 / g + s) ^ 2)) ≤ (a2 ^ 2 + b2 ^ 2) ^ 2 * (6 * (1 - a2)) := by
            have := mul_le_mul_of_nonneg_left hJn hy.le
            linarith
          have e3 := le_of_mul_le_mul_left e2 hN2
          nlinarith [mul_nonneg hy.le (sq_nonneg (1 / g + s - 1))]
      have := hold1 hP0 h.hm h.hn hE (mul_pos hg0 hs) hW0 hg hgn em en eg hA' hB hH
      rw [← hWz]
      have := mul_lt_mul_of_pos_left this (pow_pos hz 2)
      linarith
    hH2 := by
      intro h1
      have hν1 : 1 ≤ 1 / g + s := by
        rw [← hgn] at h1
        by_contra h2; push Not at h2
        exact absurd (mul_lt_of_lt_one_right hg0 h2) (not_lt.mpr h1.le)
      have e1 : (a2 ^ 2 + b2 ^ 2) ^ 2 ≤ a2 ^ 2 - b2 ^ 2 + 2 * a2 * b2 * t := by
        have : 1 ≤ (1 / g + s) ^ 2 := one_le_pow₀ hν1
        linarith [mul_le_mul_of_nonneg_left this hN2.le]
      have := hold2 hP0 h.hm h.hn hE hW0 hg hs rfl em en eg (hA.1 e1) hB hH
      rw [← hWz]
      have := mul_lt_mul_of_pos_left this (pow_pos hz 2)
      linarith
    hX := by
      refine ⟨X, hX0, ?_, ?_⟩
      · have e1 : 2 * (1 + (-pi) ^ 3) * X = m * (x2 - x3) * ((-u) * (1 + t ^ 2)) := by rw [hX]; linear_combination -h.r3
        have e2 := mul_lt_mul_of_pos_right hz3 (mul_pos hy hE)
        have e3 : x3 * ((-u) * (1 + t ^ 2)) = (X + t) * ((-u) * (1 + t ^ 2)) := by rw [hX]; ring
        linarith
      · rw [neg_sq, ks]
        have e1 := hB3.Nq
        have e2 : 0 < (a3 ^ 2 + b3 ^ 2) ^ 2 * (x3 + W3) := by rw [e1]; exact mul_pos hK (by positivity)
        have e3 := pos_l e2 hN3
        exact mul_le_mul_of_nonneg_left (by rw [hX]; linarith) hX0.le }

end Pr

end KS
