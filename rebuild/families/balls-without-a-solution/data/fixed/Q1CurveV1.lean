import EqMass.Q1PolyV1

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

/-! EqMass.Q1CurveV1 (eqMass1, 2026-12-13): the degenerate Q = 1 curve as comparison points of the NSRegQOne contraction.
`cpt Pk yh a t` (tau = 0): mu3 = (1 + t^6)/(1 - t^6), u = i t, v = Q = 1, l3 = -(1 + i t^3)/(1 - i t^3), P = Pk / t, yhat = yh, a,
bhat = 2 / (3 (1 - t^6)), theta1 = -(1 + t^6) a yh / 2.  With Pk^3 = i, yh^3 = -1, a^2 = 3 it solves every blown-up row (tau = 0 kills
X12, X23, eta) for mu2 = cmu2 t = 2 t^2 / (1 - t^6) (`cpt_rows`); `cpt_l3` (|l3| = 1); `exists_t` (IVT for cmu2); Lipschitz bounds
of the moving coordinates on a t-interval (`lip_*`). -/

namespace EqMass.Q1Cv

open EqMass.Kit EqMass.Q1Kit EqMass.Q1P

noncomputable section

def cmu2 (t : ℝ) : ℝ := 2 * t ^ 2 / (1 - t ^ 6)

def cpt (Pk yh a : ℂ) (t : ℝ) : Pt where
  tau := 0
  mu3 := (1 + t ^ 6) / (1 - t ^ 6)
  u := Complex.I * (t : ℂ)
  v := 1
  l3 := -(1 + Complex.I * (t : ℂ) ^ 3) / (1 - Complex.I * (t : ℂ) ^ 3)
  P := Pk / (t : ℂ)
  Q := 1
  yh := yh
  a := a
  bh := 2 / (3 * (1 - t ^ 6))
  th1 := -(1 + (t : ℂ) ^ 6) * a * yh / 2

theorem one_sub_It3_ne (t : ℝ) : (1 : ℂ) - Complex.I * (t : ℂ) ^ 3 ≠ 0 := by
  intro h
  have h2 : (1 : ℂ) - Complex.I * ((t ^ 3 : ℝ) : ℂ) = 0 := by push_cast; exact h
  have h4 := congrArg Complex.re h2
  rw [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.zero_re] at h4
  norm_num at h4

theorem one_sub_t3I_ne (t : ℝ) : (1 : ℂ) - (t : ℂ) ^ 3 * Complex.I ≠ 0 := by
  rw [mul_comm]; exact one_sub_It3_ne t

theorem t6_lt (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) : t ^ 6 < 1 := pow_lt_one₀ ht0.le ht1 (by norm_num)

theorem cpt_rows (Pk yh a : ℂ) (t : ℝ) (p : Par) (hp : p.mu2 = cmu2 t) (ht0 : 0 < t) (ht1 : t < 1)
    (hPk : Pk ^ 3 = Complex.I) (hyh3 : yh ^ 3 = -1) (ha2 : a ^ 2 = 3) :
    rb1 (cpt Pk yh a t) p = 0 ∧ rb2 (cpt Pk yh a t) p = 0 ∧ rcub (cpt Pk yh a t) p = 0 ∧ rEv (cpt Pk yh a t) p = 0 ∧
    rEQ (cpt Pk yh a t) p = 0 ∧ rL (cpt Pk yh a t) p = 0 ∧ rR1 (cpt Pk yh a t) p = 0 ∧ rRW (cpt Pk yh a t) p = 0 ∧
    rR2 (cpt Pk yh a t) p = 0 ∧ rcomy (cpt Pk yh a t) p = 0 := by
  have hD : (1 : ℝ) - t ^ 6 ≠ 0 := by have := t6_lt t ht0 ht1; linarith
  have hDc : (1 : ℂ) - (t : ℂ) ^ 6 ≠ 0 := by exact_mod_cast hD
  have ht : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
  have h3 := one_sub_It3_ne t
  have h3' := one_sub_t3I_ne t
  have hI := Complex.I_sq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [rb1, cpt, hp, cmu2]; push_cast; field_simp; grind
  · simp only [rb2, cpt, hp, cmu2]; push_cast; field_simp; grind
  · simp only [rcub, cpt, hp, cmu2]; push_cast; field_simp; grind
  · simp only [rEv, cpt]; push_cast; ring
  · simp only [rEQ, cpt]; push_cast; ring
  · simp only [rL, cpt]; push_cast; field_simp; grind
  · simp only [rR1, cpt, hp, cmu2]; push_cast; field_simp; grind
  · simp only [rRW, cpt]; push_cast; field_simp; grind
  · simp only [rR2, cpt, hp, cmu2]; push_cast; field_simp; grind
  · simp only [rcomy, cpt, hp, cmu2]; push_cast; field_simp; grind

theorem normSq_one_add_mul_I (x : ℝ) (sg : ℝ) (hs : sg ^ 2 = 1) :
    Complex.normSq (1 + (sg : ℂ) * Complex.I * (x : ℂ)) = 1 + x ^ 2 := by
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  nlinarith [hs]

theorem cpt_l3 (Pk yh a : ℂ) (t : ℝ) : Complex.normSq (cpt Pk yh a t).l3 = 1 := by
  simp only [cpt]
  rw [Complex.normSq_div, Complex.normSq_neg]
  have e1 : (1 : ℂ) + Complex.I * (t : ℂ) ^ 3 = 1 + ((1 : ℝ) : ℂ) * Complex.I * ((t ^ 3 : ℝ) : ℂ) := by push_cast; ring
  have e2 : (1 : ℂ) - Complex.I * (t : ℂ) ^ 3 = 1 + ((-1 : ℝ) : ℂ) * Complex.I * ((t ^ 3 : ℝ) : ℂ) := by push_cast; ring
  rw [e1, e2, normSq_one_add_mul_I _ _ (by norm_num), normSq_one_add_mul_I _ _ (by norm_num)]
  have : (0 : ℝ) < 1 + (t ^ 3) ^ 2 := by positivity
  field_simp

theorem cmu2_cont (t1 t2 : ℝ) (h0 : 0 < t1) (h2 : t2 < 1) : ContinuousOn cmu2 (Set.Icc t1 t2) := by
  unfold cmu2
  apply ContinuousOn.div
  · exact (continuous_const.mul (continuous_pow 2)).continuousOn
  · exact (continuous_const.sub (continuous_pow 6)).continuousOn
  · intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le h0 hx.1
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 h2
    have := t6_lt x hx0 hx1
    linarith

theorem exists_t (t1 t2 m : ℝ) (h0 : 0 < t1) (h12 : t1 ≤ t2) (h2 : t2 < 1) (hm1 : cmu2 t1 ≤ m) (hm2 : m ≤ cmu2 t2) :
    ∃ t, t1 ≤ t ∧ t ≤ t2 ∧ cmu2 t = m := by
  obtain ⟨t, ht, htm⟩ := intermediate_value_Icc h12 (cmu2_cont t1 t2 h0 h2) ⟨hm1, hm2⟩
  exact ⟨t, ht.1, ht.2, htm⟩

/-! ### Lipschitz bounds on `[lo, hi]` -/

theorem cube_diff (t s m : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) (htm : t ≤ m) (hsm : s ≤ m) :
    |t ^ 3 - s ^ 3| ≤ 3 * m ^ 2 * |t - s| := by
  have e : t ^ 3 - s ^ 3 = (t - s) * (t ^ 2 + t * s + s ^ 2) := by ring
  have h1 : 0 ≤ t ^ 2 + t * s + s ^ 2 := by positivity
  have hm : 0 ≤ m := le_trans ht htm
  have h2 : t ^ 2 + t * s + s ^ 2 ≤ 3 * m ^ 2 := by
    have a1 : t ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ ht htm 2
    have a2 : s ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hs hsm 2
    have a3 : t * s ≤ m * m := mul_le_mul htm hsm hs hm
    nlinarith
  rw [e, abs_mul, abs_of_nonneg h1]
  calc |t - s| * (t ^ 2 + t * s + s ^ 2) ≤ |t - s| * (3 * m ^ 2) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    _ = 3 * m ^ 2 * |t - s| := by ring

theorem six_diff (t s m : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) (htm : t ≤ m) (hsm : s ≤ m) :
    |t ^ 6 - s ^ 6| ≤ 6 * m ^ 5 * |t - s| := by
  have e : t ^ 6 - s ^ 6 = (t ^ 3 - s ^ 3) * (t ^ 3 + s ^ 3) := by ring
  have h1 := cube_diff t s m ht hs htm hsm
  have hm : 0 ≤ m := le_trans ht htm
  have h2 : |t ^ 3 + s ^ 3| ≤ 2 * m ^ 3 := by
    rw [abs_of_nonneg (by positivity)]
    have a1 : t ^ 3 ≤ m ^ 3 := pow_le_pow_left₀ ht htm 3
    have a2 : s ^ 3 ≤ m ^ 3 := pow_le_pow_left₀ hs hsm 3
    linarith
  rw [e, abs_mul]
  calc |t ^ 3 - s ^ 3| * |t ^ 3 + s ^ 3| ≤ (3 * m ^ 2 * |t - s|) * (2 * m ^ 3) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = 6 * m ^ 5 * |t - s| := by ring

theorem one_sub_six_lower (t hi : ℝ) (ht0 : 0 ≤ t) (hth : t ≤ hi) : 1 - hi ^ 6 ≤ 1 - t ^ 6 := by
  have := pow_le_pow_left₀ ht0 hth 6; linarith

theorem lip_frac (t s lo hi c : ℝ) (hlo : 0 < lo) (hhi : hi < 1) (ht : lo ≤ t ∧ t ≤ hi) (hs : lo ≤ s ∧ s ≤ hi) (hc : 0 ≤ c) :
    |c / (1 - t ^ 6) - c / (1 - s ^ 6)| ≤ c * (6 * hi ^ 5 * |t - s|) / (1 - hi ^ 6) ^ 2 := by
  have hD0 : 0 < 1 - hi ^ 6 := by have := t6_lt hi (by linarith) hhi; linarith
  have hDt := one_sub_six_lower t hi (by linarith) ht.2
  have hDs := one_sub_six_lower s hi (by linarith) hs.2
  have hDt0 : 0 < 1 - t ^ 6 := by linarith
  have hDs0 : 0 < 1 - s ^ 6 := by linarith
  have e : c / (1 - t ^ 6) - c / (1 - s ^ 6) = c * (t ^ 6 - s ^ 6) / ((1 - t ^ 6) * (1 - s ^ 6)) := by
    field_simp; ring
  have h6 := six_diff t s hi (by linarith) (by linarith) ht.2 hs.2
  have hprod : (1 - hi ^ 6) ^ 2 ≤ (1 - t ^ 6) * (1 - s ^ 6) := by
    rw [sq]; exact mul_le_mul hDt hDs hD0.le hDt0.le
  rw [e, abs_div, abs_mul, abs_of_nonneg hc, abs_of_pos (mul_pos hDt0 hDs0)]
  rw [div_le_div_iff₀ (mul_pos hDt0 hDs0) (pow_pos hD0 2)]
  calc c * |t ^ 6 - s ^ 6| * (1 - hi ^ 6) ^ 2 ≤ c * (6 * hi ^ 5 * |t - s|) * ((1 - t ^ 6) * (1 - s ^ 6)) := by
        have hhi0 : 0 ≤ hi := by linarith
        apply mul_le_mul (mul_le_mul_of_nonneg_left h6 hc) hprod (by positivity) (mul_nonneg hc (by positivity))

theorem norm_one_sub_I_mul_ge (x : ℝ) : 1 ≤ ‖(1 : ℂ) - Complex.I * (x : ℂ)‖ := by
  have h : Complex.normSq ((1 : ℂ) - Complex.I * (x : ℂ)) = 1 + x ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [Complex.norm_def, h]
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + x ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])

theorem lip_l3 (t s hi : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) (hth : t ≤ hi) (hsh : s ≤ hi) :
    ‖(-(1 + Complex.I * (t : ℂ) ^ 3) / (1 - Complex.I * (t : ℂ) ^ 3)) - (-(1 + Complex.I * (s : ℂ) ^ 3) / (1 - Complex.I * (s : ℂ) ^ 3))‖
      ≤ 2 * (3 * hi ^ 2 * |t - s|) := by
  have h3t := one_sub_It3_ne t
  have h3s := one_sub_It3_ne s
  have h3t' := one_sub_t3I_ne t
  have h3s' := one_sub_t3I_ne s
  have hI := Complex.I_sq
  have e : (-(1 + Complex.I * (t : ℂ) ^ 3) / (1 - Complex.I * (t : ℂ) ^ 3)) - (-(1 + Complex.I * (s : ℂ) ^ 3) / (1 - Complex.I * (s : ℂ) ^ 3))
      = 2 * Complex.I * ((s ^ 3 - t ^ 3 : ℝ) : ℂ) / ((1 - Complex.I * (t : ℂ) ^ 3) * (1 - Complex.I * (s : ℂ) ^ 3)) := by
    push_cast
    field_simp
    grind
  rw [e, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
  have n1 : 1 ≤ ‖(1 : ℂ) - Complex.I * (t : ℂ) ^ 3‖ := by
    have := norm_one_sub_I_mul_ge (t ^ 3); push_cast at this; exact this
  have n2 : 1 ≤ ‖(1 : ℂ) - Complex.I * (s : ℂ) ^ 3‖ := by
    have := norm_one_sub_I_mul_ge (s ^ 3); push_cast at this; exact this
  have hc := cube_diff t s hi ht hs hth hsh
  rw [abs_sub_comm] at hc
  have hn2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [hn2]
  rw [div_le_iff₀ (by positivity)]
  calc 2 * 1 * |s ^ 3 - t ^ 3| ≤ 2 * (3 * hi ^ 2 * |t - s|) * 1 := by
        have : |s ^ 3 - t ^ 3| ≤ 3 * hi ^ 2 * |t - s| := by rw [abs_sub_comm]; exact (cube_diff t s hi ht hs hth hsh)
        nlinarith
    _ ≤ 2 * (3 * hi ^ 2 * |t - s|) * (‖(1 : ℂ) - Complex.I * (t : ℂ) ^ 3‖ * ‖(1 : ℂ) - Complex.I * (s : ℂ) ^ 3‖) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith

theorem lip_P (Pk : ℂ) (t s lo : ℝ) (hlo : 0 < lo) (ht : lo ≤ t) (hs : lo ≤ s) :
    ‖Pk / (t : ℂ) - Pk / (s : ℂ)‖ ≤ ‖Pk‖ * |t - s| / lo ^ 2 := by
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (by linarith : t ≠ 0)
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast (by linarith : s ≠ 0)
  have e : Pk / (t : ℂ) - Pk / (s : ℂ) = Pk * ((s - t : ℝ) : ℂ) / ((t * s : ℝ) : ℂ) := by
    push_cast; field_simp
  rw [e, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by nlinarith : (0 : ℝ) < t * s), abs_sub_comm]
  rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
  have hts : lo ^ 2 ≤ t * s := by nlinarith
  exact mul_le_mul_of_nonneg_left hts (by positivity)

theorem lip_th1 (a yh : ℂ) (t s hi : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) (hth : t ≤ hi) (hsh : s ≤ hi) :
    ‖-(1 + (t : ℂ) ^ 6) * a * yh / 2 - -(1 + (s : ℂ) ^ 6) * a * yh / 2‖ ≤ ‖a‖ * ‖yh‖ * (6 * hi ^ 5 * |t - s|) / 2 := by
  have e : -(1 + (t : ℂ) ^ 6) * a * yh / 2 - -(1 + (s : ℂ) ^ 6) * a * yh / 2 = -(a * yh * ((t ^ 6 - s ^ 6 : ℝ) : ℂ)) / 2 := by
    push_cast; ring
  rw [e, norm_div, norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h6 := six_diff t s hi ht hs hth hsh
  have hn2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [hn2]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact mul_le_mul_of_nonneg_left h6 (by positivity)

theorem lip_u (t s : ℝ) : ‖Complex.I * (t : ℂ) - Complex.I * (s : ℂ)‖ = |t - s| := by
  rw [← mul_sub, norm_mul, Complex.norm_I, one_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

end

end EqMass.Q1Cv
