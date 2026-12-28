import CD0

set_option autoImplicit false

/-!
# CD1.lean: `dk = Re Ph02^-2 - r^2`, `r^3 = 1 - 3 tb`, for `p = |Ph02| < 9/16`, frame `T = -t < 0`
`J2 - J3 = (1 + 2 X3/L) / g^2` in `[0, 1.42]`, `Re h2 = J2 + I t`, `I t <= .69`, `r^2 - 6 s tb^2 <= J3 <= r^2 + 2 s tb`.
-/

namespace KS

/-- `J3` against `r^2` -/
theorem rsB {c s τ r : ℝ} (hc0 : 0 < c) (hc2 : c < 2) (hs : 0 < s) (hs1 : s < 1) (h0 : 0 < τ) (h1 : 24 * τ < 7)
    (hq : c ^ 3 * (1 - 3 * τ - 3 * s * τ ^ 2 + s * τ ^ 3) = 1) (hr : 0 < r) (hr3 : r ^ 3 = 1 - 3 * τ) :
    r ^ 2 - 6 * s * τ ^ 2 ≤ (1 + 2 * s * τ - s * τ ^ 2) / (c ^ 2 * (1 + s * τ ^ 2) ^ 2) ∧
    (1 + 2 * s * τ - s * τ ^ 2) / (c ^ 2 * (1 + s * τ ^ 2) ^ 2) ≤ r ^ 2 + 2 * s * τ := by
  have hsτ : 0 < s * τ := mul_pos hs h0
  have hsτ2 : 0 < s * τ ^ 2 := by positivity
  have hsm : s * τ ^ 2 < 1 / 11 := by nlinarith
  have hz3 : (r * c) ^ 3 = 1 + c ^ 3 * (s * τ ^ 2 * (3 - τ)) := by
    rw [mul_pow, hr3]; linear_combination hq
  have hz0 : 0 < r * c := mul_pos hr hc0
  have hw : 0 ≤ c ^ 3 * (s * τ ^ 2 * (3 - τ)) := mul_nonneg (by positivity) (mul_nonneg hsτ2.le (by linarith))
  have hz1 : 1 ≤ r * c := by
    by_contra h; push Not at h
    have := pow_lt_one₀ hz0.le h (n := 3) (by norm_num)
    linarith
  have hr1 : r ≤ 1 := by
    by_contra h; push Not at h
    have := one_lt_pow₀ h (n := 3) (by norm_num)
    linarith
  have hc : 0 < c ^ 2 := by positivity
  have hd : 0 < c ^ 2 * (1 + s * τ ^ 2) ^ 2 := by positivity
  constructor
  · rw [le_div_iff₀ hd]
    have e1 : (r * c) ^ 2 - 1 ≤ 3 * c ^ 3 * (s * τ ^ 2) := by
      have : (r * c) ^ 2 - 1 ≤ (r * c) ^ 3 - 1 := by nlinarith [sq_nonneg (r * c)]
      have h3 : 0 ≤ c ^ 3 * (s * τ ^ 2) * τ := by positivity
      rw [hz3] at this; linarith
    have e2 : 3 * c ^ 3 * (s * τ ^ 2) ≤ 6 * c ^ 2 * (s * τ ^ 2) := by
      have : 0 ≤ c ^ 2 * (s * τ ^ 2) * (2 - c) := mul_nonneg (by positivity) (by linarith)
      linarith
    have e3 : (r ^ 2 - 6 * s * τ ^ 2) * c ^ 2 ≤ 1 := by nlinarith
    have e4 : (1 + s * τ ^ 2) ^ 2 ≤ 1 + 2 * s * τ - s * τ ^ 2 := by nlinarith [mul_pos hsτ h0]
    calc (r ^ 2 - 6 * s * τ ^ 2) * (c ^ 2 * (1 + s * τ ^ 2) ^ 2) = ((r ^ 2 - 6 * s * τ ^ 2) * c ^ 2) * (1 + s * τ ^ 2) ^ 2 := by ring
      _ ≤ 1 * (1 + s * τ ^ 2) ^ 2 := mul_le_mul_of_nonneg_right e3 (sq_nonneg _)
      _ ≤ 1 + 2 * s * τ - s * τ ^ 2 := by linarith
  · rw [div_le_iff₀ hd]
    have e1 : 1 ≤ r ^ 2 * c ^ 2 := by rw [← mul_pow]; exact one_le_pow₀ hz1
    have e2 : 1 ≤ (1 + s * τ ^ 2) ^ 2 := one_le_pow₀ (by linarith)
    have e3 : r ^ 2 * (1 + 2 * s * τ) ≤ r ^ 2 + 2 * s * τ := by
      have : r ^ 2 ≤ 1 := pow_le_one₀ hr.le hr1
      nlinarith
    have e4 : 1 + 2 * s * τ ≤ (r ^ 2 + 2 * s * τ) * c ^ 2 := by nlinarith
    have e5 : 0 < 1 + 2 * s * τ := by linarith
    calc 1 + 2 * s * τ - s * τ ^ 2 ≤ (1 + 2 * s * τ) * 1 := by linarith
      _ ≤ ((r ^ 2 + 2 * s * τ) * c ^ 2) * (1 + s * τ ^ 2) ^ 2 := mul_le_mul e4 e2 zero_le_one (by linarith)
      _ = (r ^ 2 + 2 * s * τ) * (c ^ 2 * (1 + s * τ ^ 2) ^ 2) := by ring

/-- `I = 2 a B / p^4` : `t <= 1.22 p^3`, `I t <= 1.22 p`, `t <= .105 I` -/
theorem smallI {a B y t p I : ℝ} (ht : 0 < t) (hp : 0 < p) (hp1 : p < 9 / 16) (_hB : 0 < B) (hI : 0 < I)
    (s1 : 1 - p ^ 3 ≤ y) (s2 : y * t ≤ p ^ 3) (s3 : a ≤ p) (s4 : 2 * a * B ≤ p ^ 2) (s5 : p ^ 3 < 9 / 50) (s6 : y * t ≤ 3 * a ^ 2 * B) (_ha : 0 < a)
    (hI1 : I * p ^ 4 = 2 * a * B) : 41 / 50 * t ≤ p ^ 3 ∧ 41 / 50 * (I * t) ≤ p ∧ 2 * t ≤ 21 / 100 * I := by
  have hy : 41 / 50 < y := by linarith
  have hyt : 41 / 50 * t ≤ y * t := mul_le_mul_of_nonneg_right hy.le ht.le
  have hp4 : 0 < p ^ 4 := by positivity
  have hp5 : p ^ 5 < 57 / 1000 := by
    have hp2 : p ^ 2 < 81 / 256 := by nlinarith
    have h1 : p ^ 5 = p ^ 2 * p ^ 3 := by ring
    rw [h1]
    have := mul_lt_mul'' hp2 s5 (by positivity) (by positivity)
    linarith
  refine ⟨by linarith, ?_, ?_⟩
  · have e1 : (41 / 50 * (I * t)) * p ^ 4 ≤ p * p ^ 4 := by
      calc (41 / 50 * (I * t)) * p ^ 4 = (I * p ^ 4) * (41 / 50 * t) := by ring
        _ ≤ (I * p ^ 4) * (y * t) := mul_le_mul_of_nonneg_left hyt (by positivity)
        _ = (2 * a * B) * (y * t) := by rw [hI1]
        _ ≤ p ^ 2 * p ^ 3 := mul_le_mul s4 s2 (by positivity) (by positivity)
        _ = p * p ^ 4 := by ring
    exact le_of_mul_le_mul_right e1 hp4
  · have e1 : 41 / 50 * t ≤ 3 / 2 * p ^ 5 * I := by
      calc 41 / 50 * t ≤ y * t := hyt
        _ ≤ 3 * a ^ 2 * B := s6
        _ = 3 / 2 * a * (I * p ^ 4) := by rw [hI1]; ring
        _ ≤ 3 / 2 * p * (I * p ^ 4) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 3 / 2 * p ^ 5 * I := by ring
    have e2 : 3 / 2 * p ^ 5 * I ≤ 3 / 2 * (57 / 1000) * I := mul_le_mul_of_nonneg_right (by linarith) hI.le
    linarith

theorem lowp {t p τ : ℝ} (ht : 0 < t) (hp : 0 < p) (hp1 : p < 9 / 16) (ht1 : 41 / 50 * t ≤ p ^ 3) (ht2 : t < 9 / 41) (h0 : 0 < τ) (h1 : 24 * τ < 7) :
    6 * t ^ 2 * τ ^ 2 ≤ p / 4 := by
  have e2 : t ≤ 50 / 41 * p ^ 3 := by linarith
  have e3 : t ^ 2 ≤ (50 / 41 * p ^ 3) * (9 / 41) := by
    rw [sq]; exact mul_le_mul e2 ht2.le ht.le (by positivity)
  have e4 : p ^ 3 ≤ 81 / 256 * p := by
    have h2 : p ^ 2 ≤ 81 / 256 := by nlinarith
    calc p ^ 3 = p ^ 2 * p := by ring
      _ ≤ 81 / 256 * p := mul_le_mul_of_nonneg_right h2 hp.le
  have e5 : τ ^ 2 ≤ 1 / 10 := by nlinarith
  have e6 : t ^ 2 * τ ^ 2 ≤ t ^ 2 * (1 / 10) := mul_le_mul_of_nonneg_left e5 (sq_nonneg t)
  linarith

namespace Pr

variable {m n pi g t u v a2 b2 a3 b3 x2 x3 W2 W3 : ℝ} (h : Pr m n pi g t u v a2 b2 a3 b3 x2 x3 W2 W3)
include h

/-- `K (J2 - J3) = L D + 2 X3 D` with `K = g^2 L D` and `X3 < c L` -/
theorem J23 (hK1 : 1 < 4 * pi ^ 2) (hg : 1 < g) (hX3 : 0 < x3 - t) (h3 : 0 < x3 + W3) {I c : ℝ} (hI : 0 < I) (hI2 : x2 + W2 = -(4 * pi ^ 2 * I)) (hc : 2 * t ≤ c * I) :
    0 ≤ (x3 - t) * (W3 - t) - (x2 - t) * (W2 - t) ∧ (x3 - t) * (W3 - t) - (x2 - t) * (W2 - t) ≤ (1 + 2 * c) * (4 * pi ^ 2) := by
  have hL := h.hL
  have hD := h.hD
  have ht := h.ht
  have hc0 : 0 < c := by
    by_contra h1; push Not at h1
    nlinarith [mul_nonneg (neg_nonneg.mpr h1) hI.le]
  have e1 : (x3 - t) * (W3 - t) - (x2 - t) * (W2 - t) = (x2 - x3) * (W3 - W2) + 2 * ((x3 - t) * (W3 - W2)) := by linear_combination -h.gx3
  have e2 : (x3 - t) * ((W3 - W2) - (x2 - x3)) = (x2 - x3) * (2 * t - (x3 + W3)) := by linear_combination h.gx3
  have e3 : 4 * pi ^ 2 * I < (W3 - W2) - (x2 - x3) := by linarith
  have e4 : (x3 - t) * (4 * pi ^ 2 * I) < (x2 - x3) * (2 * t) := by
    have := mul_lt_mul_of_pos_left e3 hX3
    nlinarith [mul_pos hL h3]
  have e5 : x3 - t < c * (x2 - x3) := by
    have h1 : (x3 - t) * I ≤ (x3 - t) * (4 * pi ^ 2 * I) := mul_le_mul_of_nonneg_left (by nlinarith) hX3.le
    have h2 : (x2 - x3) * (2 * t) ≤ (x2 - x3) * (c * I) := mul_le_mul_of_nonneg_left hc hL.le
    have h4 : (x3 - t) * I < (c * (x2 - x3)) * I := by nlinarith
    exact lt_of_mul_lt_mul_right h4 hI.le
  have hLD : 0 < (x2 - x3) * (W3 - W2) := mul_pos hL hD
  have e6 : (x2 - x3) * (W3 - W2) ≤ 4 * pi ^ 2 := by
    have h1 : 1 ≤ g ^ 2 := one_le_pow₀ hg.le
    have h2 := mul_le_mul_of_nonneg_right h1 hLD.le
    rw [one_mul, h.d23] at h2; exact h2
  rw [e1]
  constructor
  · have := mul_pos hX3 hD; linarith
  · have h1 : (x3 - t) * (W3 - W2) ≤ c * ((x2 - x3) * (W3 - W2)) := by nlinarith [mul_lt_mul_of_pos_right e5 hD]
    have h2 : (1 + 2 * c) * ((x2 - x3) * (W3 - W2)) ≤ (1 + 2 * c) * (4 * pi ^ 2) := mul_le_mul_of_nonneg_left e6 (by linarith)
    linarith

set_option maxHeartbeats 1600000 in
/-- the range of `dk` -/
theorem dkr (hK4 : 4 * pi ^ 2 < 4) {p r : ℝ} (hp : 0 < p) (hp1 : p < 9 / 16) (hpp : p ^ 2 = a2 ^ 2 + b2 ^ 2) (hr : 0 < r) (hr3 : r ^ 3 = 1 - 3 * (b3 / (t * a3))) :
    -(p / 4) ≤ (a2 ^ 2 - b2 ^ 2) / (a2 ^ 2 + b2 ^ 2) ^ 2 - r ^ 2 ∧ (a2 ^ 2 - b2 ^ 2) / (a2 ^ 2 + b2 ^ 2) ^ 2 - r ^ 2 ≤ 9 / 4 := by
  obtain ⟨ha2, ha3, hu, hv, hb2, hb3, h33, hpi⟩ := h.main
  have hK1 := h.main2.2.1
  have ht := h.ht
  have hB2 := h.B2
  have hB3 := h.B3
  have hta : 0 < t * a3 := mul_pos ht ha3
  -- body 2
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := smallA (a := a2) (B := -b2) (y := -u) (t := t) (p := p) ha2 (by linarith) hp hp1 (by rw [hpp]; ring)
    (by linear_combination h.c2r) (by linear_combination -h.c2i)
  have hN : (a2 ^ 2 + b2 ^ 2) ^ 2 = p ^ 4 := by rw [← hpp]; ring
  have hN0 : 0 < (a2 ^ 2 + b2 ^ 2) ^ 2 := by rw [hN]; positivity
  set I : ℝ := 2 * a2 * (-b2) / (a2 ^ 2 + b2 ^ 2) ^ 2 with hIdef
  have hI0 : 0 < I := div_pos (mul_pos (by linarith) (by linarith)) hN0
  have hI1 : I * p ^ 4 = 2 * a2 * (-b2) := by rw [← hN, hIdef]; exact div_mul_cancel₀ _ hN0.ne'
  obtain ⟨ht1, hIt, hcI⟩ := smallI ht hp hp1 (by linarith) hI0 s1 s2 s3 s4 s5 s6 ha2 hI1
  have ht2 : t < 9 / 41 := by linarith
  -- the pair
  have hg : 1 < g := h.t3sign_p (by
    have h1 : pi ^ 3 - 1 < 0 := by nlinarith [sq_nonneg (pi + 1 / 2)]
    exact mul_pos_of_neg_of_neg h1 (mul_neg_of_neg_of_pos hu hv))
  have hX3 := h.X3pos ha3
  have hN3 : 0 < (a3 ^ 2 + b3 ^ 2) ^ 2 := by have := hB3.S_pos; positivity
  have h3 : 0 < x3 + W3 := by
    have e1 := hB3.Nq
    have e2 : 0 < (a3 ^ 2 + b3 ^ 2) ^ 2 * (x3 + W3) := by rw [e1]; have := h.hK; positivity
    exact pos_l e2 hN3
  have hI2 : x2 + W2 = -(4 * pi ^ 2 * I) := by
    have e1 := hB2.Nq
    have e2 : (a2 ^ 2 + b2 ^ 2) ^ 2 * (x2 + W2 + 4 * pi ^ 2 * I) = 0 := by
      have : (a2 ^ 2 + b2 ^ 2) ^ 2 * I = 2 * a2 * (-b2) := by rw [hN]; linarith
      linear_combination e1 + 4 * pi ^ 2 * this
    have e3 := (mul_eq_zero.mp e2).resolve_left hN0.ne'
    linarith
  obtain ⟨j1, j2⟩ := h.J23 hK1 hg hX3 h3 hI0 hI2 hcI
  have hK := h.hK
  -- `J2`, `J3`
  have hJ2 : (a2 ^ 2 - b2 ^ 2) / (a2 ^ 2 + b2 ^ 2) ^ 2 = (1 + t ^ 2 - (x2 - t) * (W2 - t)) / (4 * pi ^ 2) + I * t := by
    rw [hIdef, div_mul_eq_mul_div, div_add_div _ _ hK.ne' hN0.ne', div_eq_div_iff hN0.ne' (mul_ne_zero hK.ne' hN0.ne')]
    linear_combination (a2 ^ 2 + b2 ^ 2) ^ 2 * hB2.Yr_id
  set τ : ℝ := b3 / (t * a3) with hτdef
  have hτ : b3 = τ * (t * a3) := by rw [hτdef]; exact (div_mul_cancel₀ _ hta.ne').symm
  have hτ0 : 0 < τ := div_pos hb3 hta
  have hτ1 : 3 * τ < 1 := by
    have : 3 * τ * (t * a3) < 1 * (t * a3) := by nlinarith
    exact lt_of_mul_lt_mul_right this hta.le
  obtain ⟨hc2, hτ2⟩ := hB3.tbB hK4 hτ ha3 hτ0 hτ1
  have hJ3 : (1 + t ^ 2 - (x3 - t) * (W3 - t)) / (4 * pi ^ 2) = (1 + 2 * t ^ 2 * τ - t ^ 2 * τ ^ 2) / (a3 ^ 2 * (1 + t ^ 2 * τ ^ 2) ^ 2) := by
    have hd : 0 < a3 ^ 2 * (1 + t ^ 2 * τ ^ 2) ^ 2 := by positivity
    rw [div_eq_div_iff hK.ne' hd.ne']
    have e1 := hB3.Yr_id
    have ha32 : a3 ^ 2 ≠ 0 := by positivity
    have e2 : a3 ^ 2 * ((1 + t ^ 2 - (x3 - t) * (W3 - t)) * (a3 ^ 2 * (1 + t ^ 2 * τ ^ 2) ^ 2) - (1 + 2 * t ^ 2 * τ - t ^ 2 * τ ^ 2) * (4 * pi ^ 2)) = 0 := by
      rw [hτ] at e1; linear_combination -e1
    have e3 := (mul_eq_zero.mp e2).resolve_left ha32
    linarith
  obtain ⟨r1, r2⟩ := rsB (c := a3) (s := t ^ 2) (τ := τ) (r := r) ha3 hc2 (by positivity) (by nlinarith) hτ0 hτ2
    (by have := hB3.tau_q hτ; linear_combination this) hr hr3
  rw [← hJ3] at r1 r2
  have hdJ : (1 + t ^ 2 - (x2 - t) * (W2 - t)) / (4 * pi ^ 2) = (1 + t ^ 2 - (x3 - t) * (W3 - t)) / (4 * pi ^ 2) + ((x3 - t) * (W3 - t) - (x2 - t) * (W2 - t)) / (4 * pi ^ 2) := by
    rw [← add_div]; congr 1; ring
  have hd1 : 0 ≤ ((x3 - t) * (W3 - t) - (x2 - t) * (W2 - t)) / (4 * pi ^ 2) := div_nonneg j1 hK.le
  have hd2 : ((x3 - t) * (W3 - t) - (x2 - t) * (W2 - t)) / (4 * pi ^ 2) ≤ 1 + 2 * (21 / 100) := by rw [div_le_iff₀ hK]; exact j2
  have hIt0 : 0 < I * t := mul_pos hI0 ht
  have hs1 : t ^ 2 ≤ 1 / 20 := by nlinarith
  rw [hJ2, hdJ]
  constructor
  · -- lower bound
    have e1 := lowp ht hp hp1 ht1 ht2 hτ0 hτ2
    linarith
  · have e1 : t ^ 2 * τ ≤ 1 / 20 * (7 / 24) := mul_le_mul hs1 (by linarith) hτ0.le (by norm_num)
    linarith

/-- the other ranges -/
theorem rng (hK4 : 4 * pi ^ 2 < 4) :
    t ^ 2 < 3 ∧ b2 / (t * a2) < 0 ∧ 0 < b3 / (t * a3) ∧ b3 / (t * a3) < 5 / 16 ∧ (81 / 256 ≤ a2 ^ 2 + b2 ^ 2 → -6 < b2 / (t * a2)) := by
  obtain ⟨ha2, ha3, hu, hv, hb2, hb3, h33, hpi⟩ := h.main
  have ht := h.ht
  have hta : 0 < t * a3 := mul_pos ht ha3
  have hta2 : 0 < t * a2 := mul_pos ht ha2
  have hτ0 : 0 < b3 / (t * a3) := div_pos hb3 hta
  have hτ1 : 3 * (b3 / (t * a3)) < 1 := by rw [← mul_div_assoc, div_lt_one hta]; exact h33
  refine ⟨?_, div_neg_of_neg_of_pos hb2 hta2, hτ0, ?_, fun hp => h.B2.taB hK4 (div_mul_cancel₀ _ hta2.ne').symm ha2 hp⟩
  · rcases h.main2.1 with h1 | h1
    · nlinarith
    · linarith
  · have := (h.B3.tbB hK4 (div_mul_cancel₀ _ hta.ne').symm ha3 hτ0 hτ1).2
    linarith

end Pr

end KS
