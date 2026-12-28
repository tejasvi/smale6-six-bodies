import PT.T1L

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.deprecated false
set_option maxHeartbeats 1000000

/-! # PT.Br (k40Tm4, 2026-12-23): packed Taylor evaluator, part 15: branches

* `ih_re_pos`, `cb_re_pos`, `ih3_re_pos`: the branches near 1 of `(1 + η)^(-1/2)`, `(1 + η)^(1/3)`, `(1 + η)^(-3/2)` have positive real part for `|η| ≤ 3/4`;
* `branch_v`: `v = L r`, `r^3 = g`, `Re r > 0`, `Re g > 0`, `lam^3 L^3 g = 1 + η`: a rough value `Lc` of `L` decides that `lam v` is the branch near 1;
* `Rg.low`: a lower bound of a register. -/

namespace PT

open Finset

theorem re_one_add {η : ℂ} (h : ‖η‖ ≤ 3 / 4) : 0 < (1 + η).re ∧ (1 + η).im ^ 2 < 3 * (1 + η).re ^ 2 := by
  have h2 : η.re ^ 2 + η.im ^ 2 ≤ 9 / 16 := by
    have := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this
    norm_num at this ⊢; nlinarith
  have e1 : (1 + η).re = 1 + η.re := by simp
  have e2 : (1 + η).im = η.im := by simp
  rw [e1, e2]
  constructor
  · nlinarith [sq_nonneg η.im, sq_nonneg (η.re + 3 / 4)]
  · nlinarith [sq_nonneg (η.re + 3 / 4)]

/-- a real power with a small exponent keeps the real part positive -/
theorem cpow_re_pos {z : ℂ} (hz : 0 < z.re) {a : ℝ} (ha : |a| ≤ 1) : 0 < (z ^ (a : ℂ)).re := by
  have h0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  rw [Complex.cpow_def_of_ne_zero h0, Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have e : (Complex.log z * (a : ℂ)).im = Complex.arg z * a := by simp [Complex.mul_im, Complex.log_im]
  rw [e]
  have h1 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  have h2 : |Complex.arg z * a| < Real.pi / 2 := by
    rw [abs_mul]
    calc |Complex.arg z| * |a| ≤ |Complex.arg z| * 1 := mul_le_mul_of_nonneg_left ha (abs_nonneg _)
      _ < Real.pi / 2 := by rw [mul_one]; exact h1
  exact abs_lt.mp h2

theorem ih_re_pos {η : ℂ} (h : ‖η‖ ≤ 3 / 4) : 0 < (ih η).re := by
  have := cpow_re_pos (re_one_add h).1 (a := -(1 / 2)) (by rw [abs_neg]; norm_num [abs_of_pos])
  unfold ih; push_cast at this; exact this
theorem cb_re_pos {η : ℂ} (h : ‖η‖ ≤ 3 / 4) : 0 < (cb η).re := by
  have := cpow_re_pos (re_one_add h).1 (a := 1 / 3) (by norm_num [abs_of_pos])
  unfold cb; push_cast at this; exact this

/-- `(1 + η)^(-3/2)` has a positive real part -/
theorem ih3_re_pos {η : ℂ} (h : ‖η‖ ≤ 3 / 4) : 0 < (ih η ^ 3).re := by
  have hp := ih_re_pos h
  have h1 := one_add_ne (h.trans_lt (by norm_num))
  have hs := ih_sq h1
  obtain ⟨k1, k2⟩ := re_one_add h
  generalize ih η = s at hp hs ⊢
  generalize 1 + η = w at h1 hs k1 k2
  -- `s^2 = conj w / |w|^2`
  have hn : 0 < Complex.normSq w := Complex.normSq_pos.mpr h1
  have e1 : (s ^ 2).re * Complex.normSq w = w.re := by
    have := congrArg Complex.re (show s ^ 2 * w * (starRingEnd ℂ) w = (starRingEnd ℂ) w by rw [hs, one_mul])
    rw [mul_assoc, Complex.mul_conj, mul_comm, Complex.re_ofReal_mul, Complex.conj_re] at this
    linarith
  have e2 : (s ^ 2).im * Complex.normSq w = -w.im := by
    have := congrArg Complex.im (show s ^ 2 * w * (starRingEnd ℂ) w = (starRingEnd ℂ) w by rw [hs, one_mul])
    rw [mul_assoc, Complex.mul_conj, mul_comm, Complex.im_ofReal_mul, Complex.conj_im] at this
    linarith
  have q1 : (s ^ 2).re = s.re ^ 2 - s.im ^ 2 := by rw [pow_two, Complex.mul_re]; ring
  have q2 : (s ^ 2).im = 2 * s.re * s.im := by rw [pow_two, Complex.mul_im]; ring
  have q3 : (s ^ 3).re = s.re * (s.re ^ 2 - 3 * s.im ^ 2) := by rw [show s ^ 3 = s * s * s by ring, Complex.mul_re, Complex.mul_re, Complex.mul_im]; ring
  rw [q1] at e1
  rw [q2] at e2
  rw [q3]
  refine mul_pos hp ?_
  -- the angle of `s^2` is at most 60 degrees
  have e4 : 0 < s.re ^ 2 - s.im ^ 2 := by
    by_contra hno
    rw [not_lt] at hno
    have := mul_nonpos_of_nonpos_of_nonneg hno hn.le
    linarith
  have hn2 : 0 < Complex.normSq w ^ 2 := by positivity
  have e3 : (2 * s.re * s.im) ^ 2 < 3 * (s.re ^ 2 - s.im ^ 2) ^ 2 := by
    have k : ((2 * s.re * s.im) * Complex.normSq w) ^ 2 < 3 * ((s.re ^ 2 - s.im ^ 2) * Complex.normSq w) ^ 2 := by rw [e1, e2]; nlinarith
    refine lt_of_mul_lt_mul_right ?_ hn2.le
    calc (2 * s.re * s.im) ^ 2 * Complex.normSq w ^ 2 = ((2 * s.re * s.im) * Complex.normSq w) ^ 2 := by ring
      _ < 3 * ((s.re ^ 2 - s.im ^ 2) * Complex.normSq w) ^ 2 := k
      _ = 3 * (s.re ^ 2 - s.im ^ 2) ^ 2 * Complex.normSq w ^ 2 := by ring
  -- with `P = re^2 > Q = im^2`: `4 P Q < 3 (P - Q)^2` is `(3 P - Q) (P - 3 Q) > 0`
  have hP : 0 < s.re ^ 2 := by positivity
  have hQ : 0 ≤ s.im ^ 2 := sq_nonneg _
  have e5 : 0 < (3 * s.re ^ 2 - s.im ^ 2) * (s.re ^ 2 - 3 * s.im ^ 2) := by nlinarith
  exact (pos_iff_pos_of_mul_pos e5).mp (by nlinarith)

/-! ## the third letter: `lam v` is the branch near 1 -/

/-- a number with positive real part whose cube has positive real part lies in the sector of 30 degrees -/
theorem sector {a : ℂ} (h1 : 0 < a.re) (h3 : 0 < (a ^ 3).re) : 3 * a.im ^ 2 < a.re ^ 2 := by
  have e : (a ^ 3).re = a.re * (a.re ^ 2 - 3 * a.im ^ 2) := by rw [show a ^ 3 = a * a * a by ring, Complex.mul_re, Complex.mul_re, Complex.mul_im]; ring
  rw [e] at h3
  have := (pos_iff_pos_of_mul_pos h3).mp h1
  linarith

/-- a third root of unity other than 1 turns a number of the sector of 60 degrees out of the sector of 60 degrees -/
theorem turn {w b : ℂ} (hw : w ^ 3 = 1) (hne : w ≠ 1) (h1 : 0 < b.re) (h2 : b.im ^ 2 < 3 * b.re ^ 2) : 2 * (w * b).re < ‖w * b‖ := by
  have h0 : w ^ 2 + w + 1 = 0 := by
    have : (w - 1) * (w ^ 2 + w + 1) = 0 := by linear_combination hw
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hne
    · exact h
  have re1 := congrArg Complex.re h0
  have im1 := congrArg Complex.im h0
  simp [pow_two] at re1 im1
  have hi : w.im ≠ 0 := fun h => by rw [h] at re1; nlinarith [sq_nonneg (w.re + 1 / 2)]
  have hre : w.re = -1 / 2 := by
    have : w.im * (2 * w.re + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hi
    · linarith
  have him : w.im ^ 2 = 3 / 4 := by rw [hre] at re1; nlinarith
  have wn : ‖w‖ = 1 := by
    have : ‖w‖ ^ 3 = 1 := by rw [← norm_pow, hw, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp this
  rw [norm_mul, wn, one_mul, Complex.mul_re, hre]
  have nb : ‖b‖ ^ 2 = b.re ^ 2 + b.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hb : 0 ≤ ‖b‖ := norm_nonneg _
  -- `(2 t)^2 < |b|^2` or `t <= 0`
  by_contra hno
  rw [not_lt] at hno
  have ht : 0 ≤ 2 * (-1 / 2 * b.re - w.im * b.im) := hb.trans hno
  have k := pow_le_pow_left₀ hb hno 2
  rw [nb] at k
  have hx : 0 ≤ -(w.im * b.im) - 1 / 2 * b.re := by linarith
  have hx2 : (w.im * b.im) ^ 2 = 3 / 4 * b.im ^ 2 := by rw [mul_pow, him]
  -- `(−2 w.im b.im − b.re)^2 >= b.re^2 + b.im^2`
  have k2 : 4 * (w.im * b.im) ^ 2 + 4 * (w.im * b.im) * b.re ≥ b.im ^ 2 := by nlinarith
  rw [hx2] at k2
  have k3 : -(4 * (w.im * b.im) * b.re) ≤ 2 * b.im ^ 2 := by linarith
  have hx3 : 0 < -(w.im * b.im) := by linarith
  have k4 : (4 * (w.im * b.im) * b.re) ^ 2 ≤ (2 * b.im ^ 2) ^ 2 := by
    have : 0 ≤ -(4 * (w.im * b.im) * b.re) := by nlinarith
    have := pow_le_pow_left₀ this k3 2
    linarith [show (-(4 * (w.im * b.im) * b.re)) ^ 2 = (4 * (w.im * b.im) * b.re) ^ 2 by ring]
  have k5 : (4 * (w.im * b.im) * b.re) ^ 2 = 12 * b.im ^ 2 * b.re ^ 2 := by
    calc (4 * (w.im * b.im) * b.re) ^ 2 = 16 * (w.im * b.im) ^ 2 * b.re ^ 2 := by ring
      _ = 12 * b.im ^ 2 * b.re ^ 2 := by rw [hx2]; ring
  rw [k5] at k4
  have hbi : 0 < b.im ^ 2 := by
    rcases eq_or_ne b.im 0 with h | h
    · rw [h, mul_zero, neg_zero] at hx3; exact absurd hx3 (lt_irrefl _)
    · positivity
  nlinarith

/-- **the branch of the third letter**: `v = L r` with the principal root `r`; `Lc` a rough value of `L` with `Re (lam Lc) ≥ 5/8 |lam Lc|` -/
theorem branch_v {lam L Lc r g η : ℂ} (hr : r ^ 3 = g) (hr0 : 0 < r.re) (hg : 0 < g.re) (hη : lam ^ 3 * (L ^ 3 * g) = 1 + η) (he : ‖η‖ ≤ 3 / 4) (hL : ‖L - Lc‖ ≤ ‖L‖ / 16) (h58 : 5 * ‖lam * Lc‖ ≤ 8 * (lam * Lc).re) :
    lam * (L * r) = cb η := by
  obtain ⟨w, hw, h1⟩ := letcbs (r := L * r) (g := L ^ 3 * g) hη (by rw [mul_pow, hr]) (he.trans_lt (by norm_num))
  rcases eq_or_ne w 1 with h | hne
  · rw [h1, h, one_mul]
  exfalso
  have r0 : r ≠ 0 := fun h => by rw [h] at hr0; simp at hr0
  have a1 := cb_re_pos he
  have s1 := sector a1 (by rw [cb_cb]; exact (re_one_add he).1)
  have s2 := sector hr0 (by rw [hr]; exact hg)
  -- the quotient `cb η / r` lies in the sector of 60 degrees
  have hn : 0 < Complex.normSq r := Complex.normSq_pos.mpr r0
  obtain ⟨b, hb⟩ : ∃ b, b = cb η / r := ⟨_, rfl⟩
  have e1 : lam * L = w * b := by rw [hb, mul_div_assoc', eq_div_iff r0]; linear_combination h1
  have b1 : b.re * Complex.normSq r = (cb η).re * r.re + (cb η).im * r.im := by
    have : b * (r * (starRingEnd ℂ) r) = cb η * (starRingEnd ℂ) r := by rw [hb]; field_simp
    have k := congrArg Complex.re this
    rw [Complex.mul_conj, mul_comm b, Complex.re_ofReal_mul, Complex.mul_re, Complex.conj_re, Complex.conj_im] at k
    linarith
  have b2 : b.im * Complex.normSq r = (cb η).im * r.re - (cb η).re * r.im := by
    have : b * (r * (starRingEnd ℂ) r) = cb η * (starRingEnd ℂ) r := by rw [hb]; field_simp
    have k := congrArg Complex.im this
    rw [Complex.mul_conj, mul_comm b, Complex.im_ofReal_mul, Complex.mul_im, Complex.conj_re, Complex.conj_im] at k
    linarith
  obtain ⟨A, hA⟩ : ∃ A, A = (cb η).re := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = (cb η).im := ⟨_, rfl⟩
  rw [← hA] at a1 s1 b1 b2
  rw [← hB] at s1 b1 b2
  -- `|B| < A / sqrt 3`, `|r.im| < r.re / sqrt 3`
  have c1 : 9 * (B * r.im) ^ 2 < (A * r.re) ^ 2 := by
    have hA2 : 0 < A ^ 2 := by positivity
    have hr2 : 0 < r.re ^ 2 := by positivity
    calc 9 * (B * r.im) ^ 2 = (3 * B ^ 2) * (3 * r.im ^ 2) := by ring
      _ ≤ (3 * B ^ 2) * r.re ^ 2 := mul_le_mul_of_nonneg_left s2.le (by positivity)
      _ < A ^ 2 * r.re ^ 2 := mul_lt_mul_of_pos_right s1 hr2
      _ = (A * r.re) ^ 2 := by ring
  have hAr : 0 < A * r.re := mul_pos a1 hr0
  have c2 : |3 * (B * r.im)| < A * r.re := by
    refine abs_lt_of_sq_lt_sq ?_ hAr.le
    linarith [show (3 * (B * r.im)) ^ 2 = 9 * (B * r.im) ^ 2 by ring]
  have c2' := (abs_lt.mp c2).1
  have p1 : 0 < b.re := by
    have : 0 < b.re * Complex.normSq r := by rw [b1]; linarith
    exact (pos_iff_pos_of_mul_pos this).mpr hn
  have p2 : b.im ^ 2 < 3 * b.re ^ 2 := by
    have hn2 : 0 < Complex.normSq r ^ 2 := by positivity
    have : (b.im * Complex.normSq r) ^ 2 < 3 * (b.re * Complex.normSq r) ^ 2 := by
      rw [b1, b2]
      -- `(B r - A i)^2 < 3 (A r + B i)^2` with `3 B^2 < A^2`, `3 i^2 < r^2`
      nlinarith [mul_pos hAr hAr, mul_nonneg (sub_nonneg.mpr s1.le) (sub_nonneg.mpr s2.le), mul_pos (sub_pos.mpr s1) (by positivity : 0 < r.re ^ 2), mul_nonneg (by positivity : 0 ≤ A ^ 2) (sub_nonneg.mpr s2.le)]
    refine lt_of_mul_lt_mul_right ?_ hn2.le
    calc b.im ^ 2 * Complex.normSq r ^ 2 = (b.im * Complex.normSq r) ^ 2 := by ring
      _ < 3 * (b.re * Complex.normSq r) ^ 2 := this
      _ = 3 * b.re ^ 2 * Complex.normSq r ^ 2 := by ring
  have t := turn hw hne p1 p2
  rw [← e1] at t
  -- `L` against `Lc`
  have d1 : (lam * Lc).re ≤ (lam * L).re + ‖lam * L‖ / 16 := by
    have k : lam * Lc = lam * L - lam * (L - Lc) := by ring
    have k1 : -(lam * (L - Lc)).re ≤ ‖lam * L‖ / 16 := by
      refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ?_)
      rw [norm_mul, norm_mul]; have := mul_le_mul_of_nonneg_left hL (norm_nonneg lam); linarith
    rw [k, Complex.sub_re]; linarith
  have d2 : 15 / 16 * ‖lam * L‖ ≤ ‖lam * Lc‖ := by
    have k : lam * L = lam * Lc + lam * (L - Lc) := by ring
    have k1 : ‖lam * (L - Lc)‖ ≤ ‖lam * L‖ / 16 := by rw [norm_mul, norm_mul]; have := mul_le_mul_of_nonneg_left hL (norm_nonneg lam); linarith
    have k2 := norm_add_le (lam * Lc) (lam * (L - Lc))
    rw [← k] at k2; linarith
  have hnn := norm_nonneg (lam * L)
  linarith

end PT
#print axioms PT.ih3_re_pos
#print axioms PT.branch_v
