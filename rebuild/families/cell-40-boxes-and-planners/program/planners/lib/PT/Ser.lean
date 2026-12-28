import PT.Test
import Mathlib.Analysis.Analytic.Binomial

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.deprecated false
set_option maxHeartbeats 1000000

/-! # PT.Ser (k40Tm4, 2026-12-23): packed Taylor evaluator, part 11: root letters with the binomial series, relative variation up to 3/4

`ser4`: `(1 + η)^a` is its Taylor polynomial of degree 3 up to `C e^4 / (1 - Q e)`. `let32s`: `r^2 d^3 = 1`, `lam^2 d = 1 + η`: `r = ± lam^3 (1 + η)^(-3/2)`. `letcbs`: `r^3 = g`, `lam^3 g = 1 + η`. -/

namespace PT

open Finset

theorem ch_succ (a : ℂ) (n : ℕ) : Ring.choose a (n + 1) = Ring.choose a n * ((a - n) / (n + 1)) := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose a n
  have h2 := Ring.descPochhammer_eq_factorial_smul_choose a (n + 1)
  rw [descPochhammer_succ_right, Polynomial.smeval_mul, h1, Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast] at h2
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  simp only [pow_one, pow_zero, nsmul_eq_mul, mul_one] at h2
  rw [Nat.factorial_succ] at h2
  push_cast at h2
  field_simp
  have : (n.factorial : ℂ) * (Ring.choose a (n + 1) * (n + 1)) = n.factorial * (Ring.choose a n * (a - n)) := by linear_combination -h2
  exact mul_left_cancel₀ hf this

theorem ch0 (a : ℂ) : Ring.choose a 0 = 1 := Ring.choose_zero_right a
theorem ch1 (a : ℂ) : Ring.choose a 1 = a := Ring.choose_one_right a
theorem ch2 (a : ℂ) : Ring.choose a 2 = a * (a - 1) / 2 := by have := ch_succ a 1; rw [ch1] at this; rw [this]; push_cast; ring
theorem ch3 (a : ℂ) : Ring.choose a 3 = a * (a - 1) * (a - 2) / 6 := by have := ch_succ a 2; rw [ch2] at this; rw [this]; push_cast; ring
theorem ch4 (a : ℂ) : Ring.choose a 4 = a * (a - 1) * (a - 2) * (a - 3) / 24 := by have := ch_succ a 3; rw [ch3] at this; rw [this]; push_cast; ring

/-- **the binomial series, degree 3**: `Q` bounds the quotients of the coefficients from the fourth on -/
theorem ser4 {a η : ℂ} {e Q C : ℝ} (hη : ‖η‖ ≤ e) (he : e < 1) (hQ : 0 ≤ Q) (hr : ∀ n : ℕ, 4 ≤ n → ‖a - n‖ ≤ Q * (n + 1)) (hC : ‖a * (a - 1) * (a - 2) * (a - 3) / 24‖ ≤ C) (hQe : Q * e < 1) :
    ‖(1 + η) ^ a - (1 + a * η + a * (a - 1) / 2 * η ^ 2 + a * (a - 1) * (a - 2) / 6 * η ^ 3)‖ ≤ C * e ^ 4 / (1 - Q * e) := by
  have h0 : 0 ≤ e := (norm_nonneg _).trans hη
  have hs : HasSum (fun n => Ring.choose a n * η ^ n) ((1 + η) ^ a) := by
    have := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum (y := η) (by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _) |>.mpr (hη.trans_lt he))
    have e : (fun n => (binomialSeries ℂ a) n fun _ => η) = fun n => Ring.choose a n * η ^ n := funext fun n => by rw [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
    simpa only [e, zero_add] using this
  -- the coefficients from the fourth on
  have hc : ∀ k : ℕ, ‖Ring.choose a (k + 4)‖ ≤ C * Q ^ k := by
    intro k
    induction k with
    | zero => rw [zero_add, pow_zero, mul_one, ch4]; exact hC
    | succ k ih =>
      rw [show k + 1 + 4 = k + 4 + 1 by ring, ch_succ, norm_mul, pow_succ, ← mul_assoc]
      refine mul_le_mul ih ?_ (norm_nonneg _) ((norm_nonneg _).trans ih)
      rw [norm_div]
      have hn : ‖((k + 4 : ℕ) : ℂ) + 1‖ = ((k + 4 : ℕ) : ℝ) + 1 := by
        rw [← Nat.cast_succ, Complex.norm_natCast]; push_cast; ring
      rw [hn, div_le_iff₀ (by positivity)]
      exact hr (k + 4) (by omega)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans hC
  have ht : ∀ k : ℕ, ‖Ring.choose a (k + 4) * η ^ (k + 4)‖ ≤ C * e ^ 4 * (Q * e) ^ k := fun k => by
    rw [norm_mul, norm_pow]
    calc ‖Ring.choose a (k + 4)‖ * ‖η‖ ^ (k + 4) ≤ C * Q ^ k * e ^ (k + 4) := mul_le_mul (hc k) (pow_le_pow_left₀ (norm_nonneg _) hη _) (by positivity) (by positivity)
      _ = C * e ^ 4 * (Q * e) ^ k := by rw [mul_pow, pow_add]; ring
  have hg : HasSum (fun k => C * e ^ 4 * (Q * e) ^ k) (C * e ^ 4 * (1 - Q * e)⁻¹) := (hasSum_geometric_of_lt_one (by positivity) hQe).mul_left _
  have hs4 := (hasSum_nat_add_iff' 4).mpr hs
  have e1 : ∑ i ∈ range 4, Ring.choose a i * η ^ i = 1 + a * η + a * (a - 1) / 2 * η ^ 2 + a * (a - 1) * (a - 2) / 6 * η ^ 3 := by
    simp only [sum_range_succ, sum_range_zero, ch0, ch1, ch2, ch3]; ring
  rw [e1] at hs4
  rw [← hs4.tsum_eq, div_eq_mul_inv]
  exact tsum_of_norm_bounded hg ht

/-! ## the two letters -/

theorem one_add_ne {η : ℂ} (h : ‖η‖ < 1) : 1 + η ≠ 0 := fun h0 => by
  have : η = -1 := by linear_combination h0
  rw [this, norm_neg, norm_one] at h; exact lt_irrefl _ h

/-- the branch of `(1 + η)^(-1/2)`, `(1 + η)^(-3/2)`, `(1 + η)^(1/3)` near 1 -/
noncomputable def ih (η : ℂ) : ℂ := (1 + η) ^ (-(1 / 2) : ℂ)
noncomputable def cb (η : ℂ) : ℂ := (1 + η) ^ (1 / 3 : ℂ)

theorem ih_sq {η : ℂ} (h : 1 + η ≠ 0) : ih η ^ 2 * (1 + η) = 1 := by
  unfold ih
  rw [← Complex.cpow_nat_mul, show ((2 : ℕ) : ℂ) * (-(1 / 2)) = -1 by push_cast; ring, Complex.cpow_neg_one, inv_mul_cancel₀ h]
theorem ih_cb (η : ℂ) : ih η ^ 3 = (1 + η) ^ (-(3 / 2) : ℂ) := by
  unfold ih
  rw [← Complex.cpow_nat_mul]; congr 1; push_cast; ring
theorem cb_cb (η : ℂ) : cb η ^ 3 = 1 + η := by
  unfold cb
  rw [← Complex.cpow_nat_mul, show ((3 : ℕ) : ℂ) * (1 / 3) = 1 by push_cast; ring, Complex.cpow_one]

theorem ih3_ser {η : ℂ} {e : ℝ} (hη : ‖η‖ ≤ e) (he : e ≤ 3 / 4) : ‖ih η ^ 3 - (1 - η * (24 - η * (30 - 35 * η)) / 16)‖ ≤ 315 / 128 * e ^ 4 / (1 - 11 / 10 * e) := by
  rw [ih_cb η]
  have := ser4 (a := -(3 / 2)) (Q := 11 / 10) (C := 315 / 128) hη (by linarith) (by norm_num) (fun n hn => ?_) (by norm_num) (by linarith)
  · rwa [show (1 : ℂ) + -(3 / 2) * η + -(3 / 2) * (-(3 / 2) - 1) / 2 * η ^ 2 + -(3 / 2) * (-(3 / 2) - 1) * (-(3 / 2) - 2) / 6 * η ^ 3 = 1 - η * (24 - η * (30 - 35 * η)) / 16 by ring] at this
  · have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have : (-(3 / 2) : ℂ) - n = ((-(3 / 2 + n) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    linarith

theorem cb_ser {η : ℂ} {e : ℝ} (hη : ‖η‖ ≤ e) (he : e ≤ 3 / 4) : ‖cb η - (81 + η * (27 - η * (9 - 5 * η))) / 81‖ ≤ 10 / 243 * e ^ 4 / (1 - e) := by
  have := ser4 (a := 1 / 3) (Q := 1) (C := 10 / 243) hη (by linarith) (by norm_num) (fun n hn => ?_) (by norm_num) (by linarith)
  · rw [one_mul, show (1 : ℂ) + 1 / 3 * η + 1 / 3 * (1 / 3 - 1) / 2 * η ^ 2 + 1 / 3 * (1 / 3 - 1) * (1 / 3 - 2) / 6 * η ^ 3 = (81 + η * (27 - η * (9 - 5 * η))) / 81 by ring] at this
    exact this
  · have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have : (1 / 3 : ℂ) - n = ((-(n - 1 / 3) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith)]
    linarith

/-- **letter `r^2 d^3 = 1`** -/
theorem let32s {η d r lam : ℂ} (hη : lam ^ 2 * d = 1 + η) (hr : r ^ 2 * d ^ 3 = 1) (h : ‖η‖ < 1) : r = (lam * ih η) ^ 3 ∨ r = -(lam * ih η) ^ 3 := by
  have h1 := one_add_ne h
  have h2 := ih_sq h1
  have hd : d ≠ 0 := fun h => by rw [h] at hr; norm_num at hr
  have h3 : (lam * ih η) ^ 2 * d = 1 := by linear_combination ih η ^ 2 * hη + h2
  have h4 : (r - (lam * ih η) ^ 3) * (r + (lam * ih η) ^ 3) = 0 := by
    have h5 : ((r - (lam * ih η) ^ 3) * (r + (lam * ih η) ^ 3)) * d ^ 3 = 0 := by
      linear_combination hr - (((lam * ih η) ^ 2 * d) ^ 2 + (lam * ih η) ^ 2 * d + 1) * h3
    exact (mul_eq_zero.mp h5).resolve_right (pow_ne_zero 3 hd)
  rcases mul_eq_zero.mp h4 with h | h
  · left; linear_combination h
  · right; linear_combination h

/-- **letter `r^3 = g`** -/
theorem letcbs {η g r lam : ℂ} (hη : lam ^ 3 * g = 1 + η) (hr : r ^ 3 = g) (h : ‖η‖ < 1) : ∃ w : ℂ, w ^ 3 = 1 ∧ lam * r = w * cb η := by
  have h1 := one_add_ne h
  have h2 := cb_cb η
  have h3 : cb η ≠ 0 := fun h => h1 (by rw [← h2, h]; ring)
  refine ⟨lam * r / cb η, ?_, by field_simp⟩
  rw [div_pow, mul_pow, hr, hη, h2, div_self h1]

end PT
#print axioms PT.ser4
#print axioms PT.ih3_ser
#print axioms PT.cb_ser
#print axioms PT.let32s
#print axioms PT.letcbs
