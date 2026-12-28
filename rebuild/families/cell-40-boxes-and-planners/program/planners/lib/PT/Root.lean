import PT.Sums

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.deprecated false
set_option maxHeartbeats 1000000

/-! # PT.Root (k40Tm4, 2026-12-23): packed Taylor evaluator, part 8: root letters from ONE constant

The kernel chooses any dyadic number `lam` near `d(0)^(-1/2)` (no proof about it). With `lam^2 d = 1 + η`, `|η| ≤ e ≤ 1/4`, every `r` with `r^2 d^3 = 1` is `± lam^3 r'`, and `r'` is the polynomial
`1 - 3/2 η + 15/8 η^2 - 35/16 η^3` up to `9/2 e^4`. The same for `r^2 g = 1`, `r^3 = g`, `r^3 g = 1`, `r g = 1`, with polynomials of degree 2 or 3. -/

namespace PT

/-! ## numbers whose square or cube is near 1 -/

theorem sq_near {s θ : ℂ} {ε : ℝ} (h : s ^ 2 = 1 + θ) (hθ : ‖θ‖ ≤ ε) (hε : ε ≤ 1) : ‖s - 1‖ ≤ ε / (2 - ε) ∨ ‖s + 1‖ ≤ ε / (2 - ε) := by
  have hp : ‖s - 1‖ * ‖s + 1‖ ≤ ε := by rw [← norm_mul, show (s - 1) * (s + 1) = θ by linear_combination h]; exact hθ
  have h2 : 2 ≤ ‖s - 1‖ + ‖s + 1‖ := by
    have := norm_sub_le (s + 1) (s - 1)
    rw [show s + 1 - (s - 1) = 2 by ring] at this
    norm_num at this; linarith
  have a0 := norm_nonneg (s - 1)
  have b0 := norm_nonneg (s + 1)
  have hd : 0 < 2 - ε := by linarith
  rcases le_total ‖s - 1‖ ‖s + 1‖ with h3 | h3
  · left; rw [le_div_iff₀ hd]
    have h4 : ‖s - 1‖ ≤ ε := by nlinarith
    nlinarith
  · right; rw [le_div_iff₀ hd]
    have h4 : ‖s + 1‖ ≤ ε := by nlinarith
    nlinarith

/-- a primitive third root of unity -/
noncomputable def om3 : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩
theorem om3_sq : om3 ^ 2 + om3 + 1 = 0 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  refine Complex.ext ?_ ?_
  · simp [om3, pow_two]; nlinarith
  · simp [om3, pow_two]; ring
theorem om3_cb : om3 ^ 3 = 1 := by linear_combination (om3 - 1) * om3_sq
theorem om3_norm : ‖om3‖ = 1 := by
  have h : ‖om3‖ ^ 3 = 1 := by rw [← norm_pow, om3_cb, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp h

theorem cb_near1 {s θ : ℂ} {ε : ℝ} (h : s ^ 3 = 1 + θ) (hθ : ‖θ‖ ≤ ε) (hε : ε ≤ 1 / 8) (h1 : ‖s - 1‖ ≤ ‖s - om3‖) (h2 : ‖s - 1‖ ≤ ‖s - om3 ^ 2‖) : ‖s - 1‖ ≤ ε / 2 := by
  have a0 := norm_nonneg (s - 1)
  have e : (s - 1) * (s ^ 2 + s + 1) = θ := by linear_combination h
  have e' : (s - om3) * (s - om3 ^ 2) = s ^ 2 + s + 1 := by linear_combination (-s + om3 - 1) * om3_sq + 0 * om3_cb
  -- the distances of the third roots of unity are the square root of 3
  have dist : ∀ w : ℂ, ‖w‖ = Real.sqrt 3 → ∀ x : ℂ, ‖s - 1‖ ≤ ‖x‖ → s - 1 - x = w → 3 / 4 ≤ ‖x‖ ^ 2 := fun w hw x hx he => by
    have k1 := norm_sub_le (s - 1) x
    rw [he, hw] at k1
    have k2 : Real.sqrt 3 ≤ 2 * ‖x‖ := by linarith
    have k3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have k4 := pow_le_pow_left₀ (Real.sqrt_nonneg 3) k2 2
    nlinarith
  have n1 : ‖om3 - 1‖ = Real.sqrt 3 := by
    rw [Complex.norm_def, Complex.normSq_apply]; congr 1
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    simp [om3]; nlinarith
  have n2 : ‖om3 ^ 2 - 1‖ = Real.sqrt 3 := by
    have : om3 ^ 2 - 1 = -(om3 ^ 2 * (om3 - 1)) := by linear_combination om3_cb
    rw [this, norm_neg, norm_mul, norm_pow, om3_norm, one_pow, one_mul, n1]
  have d1 := dist _ n1 (s - om3) h1 (by ring)
  have d2 := dist _ n2 (s - om3 ^ 2) h2 (by ring)
  have d3 : (3 / 4 : ℝ) ≤ ‖s ^ 2 + s + 1‖ := by
    rw [← e', norm_mul]
    have k1 := norm_nonneg (s - om3)
    have k2 := norm_nonneg (s - om3 ^ 2)
    have : (3 / 4 : ℝ) ^ 2 ≤ (‖s - om3‖ * ‖s - om3 ^ 2‖) ^ 2 := by rw [mul_pow]; nlinarith
    exact le_of_sq_le_sq this (by positivity)
  have p1 : ‖s - 1‖ * ‖s ^ 2 + s + 1‖ ≤ ε := by rw [← norm_mul, e]; exact hθ
  have x1 : ‖s - 1‖ ≤ 1 / 6 := by nlinarith
  have d4 : 3 - 3 * ‖s - 1‖ - ‖s - 1‖ ^ 2 ≤ ‖s ^ 2 + s + 1‖ := by
    have k := norm_sub_norm_le (3 : ℂ) (-(3 * (s - 1) + (s - 1) ^ 2))
    have k2 : ‖3 * (s - 1) + (s - 1) ^ 2‖ ≤ 3 * ‖s - 1‖ + ‖s - 1‖ ^ 2 := (norm_add_le _ _).trans (by rw [norm_mul, norm_pow]; norm_num)
    rw [show (3 : ℂ) - -(3 * (s - 1) + (s - 1) ^ 2) = s ^ 2 + s + 1 by ring, norm_neg] at k
    norm_num at k; linarith
  nlinarith

theorem cb_near {s θ : ℂ} {ε : ℝ} (h : s ^ 3 = 1 + θ) (hθ : ‖θ‖ ≤ ε) (hε : ε ≤ 1 / 8) : ∃ w : ℂ, w ^ 3 = 1 ∧ ‖w‖ = 1 ∧ ‖s * w - 1‖ ≤ ε / 2 := by
  -- turn the nearest root to 1
  have key : ∀ w : ℂ, w ^ 3 = 1 → ‖w‖ = 1 → ‖s * w - 1‖ ≤ ‖s * w - om3‖ → ‖s * w - 1‖ ≤ ‖s * w - om3 ^ 2‖ → ∃ w : ℂ, w ^ 3 = 1 ∧ ‖w‖ = 1 ∧ ‖s * w - 1‖ ≤ ε / 2 := fun w hw hn h1 h2 =>
    ⟨w, hw, hn, cb_near1 (by rw [mul_pow, hw, mul_one]; exact h) hθ hε h1 h2⟩
  have o4 : om3 ^ 4 = om3 := by linear_combination om3 * om3_cb
  have o2 : ‖om3 ^ 2‖ = 1 := by rw [norm_pow, om3_norm, one_pow]
  have r1 : ∀ x : ℂ, ‖x * om3‖ = ‖x‖ := fun x => by rw [norm_mul, om3_norm, mul_one]
  have r2 : ∀ x : ℂ, ‖x * om3 ^ 2‖ = ‖x‖ := fun x => by rw [norm_mul, o2, mul_one]
  rcases le_total ‖s - 1‖ ‖s - om3‖ with a | a <;> rcases le_total ‖s - 1‖ ‖s - om3 ^ 2‖ with b | b <;> rcases le_total ‖s - om3‖ ‖s - om3 ^ 2‖ with c | c
  · exact key 1 (by norm_num) (by norm_num) (by simpa using a) (by simpa using b)
  · exact key 1 (by norm_num) (by norm_num) (by simpa using a) (by simpa using b)
  · exact key 1 (by norm_num) (by norm_num) (by simpa using a) (by simpa using a.trans c)
  · -- `om3^2` is nearest
    refine key om3 om3_cb om3_norm ?_ ?_
    · rw [show s * om3 - 1 = (s - om3 ^ 2) * om3 by linear_combination om3_cb, show s * om3 - om3 = (s - 1) * om3 by ring, r1, r1]; exact b
    · rw [show s * om3 - 1 = (s - om3 ^ 2) * om3 by linear_combination om3_cb, show s * om3 - om3 ^ 2 = (s - om3) * om3 by ring, r1, r1]; exact c
  · -- `om3` is nearest
    refine key (om3 ^ 2) (by linear_combination (om3 ^ 3 + 1) * om3_cb) o2 ?_ ?_
    · rw [show s * om3 ^ 2 - 1 = (s - om3) * om3 ^ 2 by linear_combination om3_cb, show s * om3 ^ 2 - om3 = (s - om3 ^ 2) * om3 ^ 2 by linear_combination o4, r2, r2]; exact c
    · rw [show s * om3 ^ 2 - 1 = (s - om3) * om3 ^ 2 by linear_combination om3_cb, show s * om3 ^ 2 - om3 ^ 2 = (s - 1) * om3 ^ 2 by ring, r2, r2]; exact a
  · refine key om3 om3_cb om3_norm ?_ ?_
    · rw [show s * om3 - 1 = (s - om3 ^ 2) * om3 by linear_combination om3_cb, show s * om3 - om3 = (s - 1) * om3 by ring, r1, r1]; exact c.trans a
    · rw [show s * om3 - 1 = (s - om3 ^ 2) * om3 by linear_combination om3_cb, show s * om3 - om3 ^ 2 = (s - om3) * om3 by ring, r1, r1]; exact c
  · refine key (om3 ^ 2) (by linear_combination (om3 ^ 3 + 1) * om3_cb) o2 ?_ ?_
    · rw [show s * om3 ^ 2 - 1 = (s - om3) * om3 ^ 2 by linear_combination om3_cb, show s * om3 ^ 2 - om3 = (s - om3 ^ 2) * om3 ^ 2 by linear_combination o4, r2, r2]; exact c
    · rw [show s * om3 ^ 2 - 1 = (s - om3) * om3 ^ 2 by linear_combination om3_cb, show s * om3 ^ 2 - om3 ^ 2 = (s - 1) * om3 ^ 2 by ring, r2, r2]; exact a
  · refine key om3 om3_cb om3_norm ?_ ?_
    · rw [show s * om3 - 1 = (s - om3 ^ 2) * om3 by linear_combination om3_cb, show s * om3 - om3 = (s - 1) * om3 by ring, r1, r1]; exact b
    · rw [show s * om3 - 1 = (s - om3 ^ 2) * om3 by linear_combination om3_cb, show s * om3 - om3 ^ 2 = (s - om3) * om3 by ring, r1, r1]; exact c

/-! ## polynomials of a small number -/

/-- one Horner step for bounds -/
theorem hb {x a b : ℂ} {e A B C : ℝ} (hx : ‖x‖ ≤ e) (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) (hC : A + e * B ≤ C) : ‖a + x * b‖ ≤ C := by
  refine (norm_add_le _ _).trans (le_trans (add_le_add ha ?_) hC)
  rw [norm_mul]; exact mul_le_mul hx hb (norm_nonneg _) ((norm_nonneg _).trans hx)

/-- the same with a real constant in front -/
theorem hbc (c : ℝ) {x b : ℂ} {e B C : ℝ} (hx : ‖x‖ ≤ e) (h : ‖b‖ ≤ B) (hC : |c| + e * B ≤ C) : ‖(c : ℂ) + x * b‖ ≤ C := hb hx (by rw [Complex.norm_real, Real.norm_eq_abs]) h hC

/-- the letter `r^2 d^3 = 1` from an approximation `p` of `(1 + η)^(-3/2)` with `(1 + η)^3 p^2 = 1 + δ` -/
theorem let32_of {η d r lam p δ : ℂ} {b P : ℝ} (hη : lam ^ 2 * d = 1 + η) (hr : r ^ 2 * d ^ 3 = 1) (hp : (1 + η) ^ 3 * p ^ 2 = 1 + δ) (hδ : ‖δ‖ ≤ b) (hb : b ≤ 1 / 4) (hP : ‖p‖ ≤ P) :
    ∃ r' : ℂ, (r = lam ^ 3 * r' ∨ r = -(lam ^ 3 * r')) ∧ ‖r' - p‖ ≤ P * (b / (2 - 3 * b)) := by
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hδ
  have n1 : 1 - b ≤ ‖1 + δ‖ := by have := norm_sub_norm_le (1 : ℂ) (-δ); rw [sub_neg_eq_add, norm_neg, norm_one] at this; linarith
  have h1 : 1 + δ ≠ 0 := fun h => by rw [h, norm_zero] at n1; linarith
  have hd : d ≠ 0 := fun h => by rw [h] at hr; norm_num at hr
  have hη1 : 1 + η ≠ 0 := fun h => by rw [h] at hp; exact h1 (by rw [← hp]; ring)
  have hl : lam ≠ 0 := fun h => hη1 (by rw [← hη, h]; ring)
  have hp0 : p ≠ 0 := fun h => h1 (by rw [← hp, h]; ring)
  -- the quotient
  have hs : (r / (lam ^ 3 * p)) ^ 2 = 1 + -δ / (1 + δ) := by
    have e1 : 1 + -δ / (1 + δ) = 1 / (1 + δ) := by field_simp; ring
    rw [e1, ← hp, ← hη, div_pow, div_eq_div_iff (by positivity) (by rw [hη]; positivity)]
    linear_combination (lam ^ 6 * p ^ 2) * hr
  have hθ : ‖-δ / (1 + δ)‖ ≤ b / (1 - b) := by
    rw [norm_div, norm_neg]; exact div_le_div₀ hb0 hδ (by linarith) n1
  have hb1 : b / (1 - b) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have e2 : b / (1 - b) / (2 - b / (1 - b)) = b / (2 - 3 * b) := by
    have : 1 - b ≠ 0 := by linarith
    have : 2 - 3 * b ≠ 0 := by linarith
    have h3 : 2 - b / (1 - b) = (2 - 3 * b) / (1 - b) := by field_simp; ring
    rw [h3]; field_simp
  have pp : ∀ x : ℂ, ‖x‖ ≤ b / (2 - 3 * b) → ‖p * x‖ ≤ P * (b / (2 - 3 * b)) := fun x hx => by rw [norm_mul]; exact mul_le_mul hP hx (norm_nonneg _) ((norm_nonneg _).trans hP)
  rcases sq_near hs hθ hb1 with h | h
  · rw [e2] at h
    exact ⟨r / lam ^ 3, Or.inl (by field_simp), by rw [show r / lam ^ 3 - p = p * (r / (lam ^ 3 * p) - 1) by field_simp]; exact pp _ h⟩
  · rw [e2] at h
    exact ⟨-(r / lam ^ 3), Or.inr (by field_simp), by rw [show -(r / lam ^ 3) - p = -(p * (r / (lam ^ 3 * p) + 1)) by field_simp; ring, norm_neg]; exact pp _ h⟩

/-- **letter `r^2 d^3 = 1`, degree 3** -/
theorem let32 {η d r lam : ℂ} {e : ℝ} (hη : lam ^ 2 * d = 1 + η) (hr : r ^ 2 * d ^ 3 = 1) (he : ‖η‖ ≤ e) (h4 : e ≤ 1 / 4) :
    ∃ r' : ℂ, (r = lam ^ 3 * r' ∨ r = -(lam ^ 3 * r')) ∧ ‖r' - (1 - η * (24 - η * (30 - 35 * η)) / 16)‖ ≤ 9 / 2 * e ^ 4 := by
  have h0 : 0 ≤ e := (norm_nonneg _).trans he
  have nn : ∀ (c : ℝ), ‖((c : ℝ) : ℂ)‖ ≤ |c| := fun c => by rw [Complex.norm_real, Real.norm_eq_abs]
  set p : ℂ := 1 - η * (24 - η * (30 - 35 * η)) / 16 with hp
  have he' : ‖η‖ ≤ 1 / 4 := he.trans h4
  have hP : ‖p‖ ≤ 1.527 := by
    have : p = 1 + η * (((-3 / 2 : ℝ) : ℂ) + η * (((15 / 8 : ℝ) : ℂ) + η * ((-35 / 16 : ℝ) : ℂ))) := by rw [hp]; push_cast; ring
    rw [this]
    exact hb he' (A := 1) (B := 2.1056) (by norm_num) (hbc _ he' (B := 2.4219) (hbc _ he' ((nn _).trans le_rfl) (by norm_num)) (by norm_num)) (by norm_num)
  have hq : (1 + η) ^ 3 * p ^ 2 = 1 + η ^ 4 * (((-315 / 64 : ℝ) : ℂ) + η * (((-63 / 32 : ℝ) : ℂ) + η * (((105 / 256 : ℝ) : ℂ) + η * (((-45 / 256 : ℝ) : ℂ) + η * (((1575 / 256 : ℝ) : ℂ) + η * ((1225 / 256 : ℝ) : ℂ)))))) := by
    rw [hp]; push_cast; ring
  have hδ : ‖η ^ 4 * (((-315 / 64 : ℝ) : ℂ) + η * (((-63 / 32 : ℝ) : ℂ) + η * (((105 / 256 : ℝ) : ℂ) + η * (((-45 / 256 : ℝ) : ℂ) + η * (((1575 / 256 : ℝ) : ℂ) + η * ((1225 / 256 : ℝ) : ℂ))))))‖ ≤ 5.472 * e ^ 4 := by
    rw [norm_mul, norm_pow, mul_comm]
    refine mul_le_mul ?_ (pow_le_pow_left₀ (norm_nonneg _) he 4) (by positivity) (by norm_num)
    refine hbc _ he' (B := 2.199) (hbc _ he' (B := 0.917) (hbc _ he' (B := 2.0134) (hbc _ he' (B := 7.35)
      (hbc _ he' ((nn _).trans le_rfl) (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)
  have e4 : e ^ 4 ≤ 1 / 256 := by have := pow_le_pow_left₀ h0 h4 4; norm_num at this ⊢; exact this
  have e40 : 0 ≤ e ^ 4 := by positivity
  obtain ⟨r', h1, h2⟩ := let32_of hη hr hq hδ (by linarith) hP
  refine ⟨r', h1, h2.trans ?_⟩
  have hd : (0 : ℝ) < 2 - 3 * (5.472 * e ^ 4) := by linarith
  rw [← mul_div_assoc, div_le_iff₀ hd]
  nlinarith

/-- letter `r^2 d^3 = 1`, degree 2 -/
theorem let32' {η d r lam : ℂ} {e : ℝ} (hη : lam ^ 2 * d = 1 + η) (hr : r ^ 2 * d ^ 3 = 1) (he : ‖η‖ ≤ e) (h4 : e ≤ 1 / 4) :
    ∃ r' : ℂ, (r = lam ^ 3 * r' ∨ r = -(lam ^ 3 * r')) ∧ ‖r' - (1 - η * (12 - 15 * η) / 8)‖ ≤ 17 / 4 * e ^ 3 := by
  have h0 : 0 ≤ e := (norm_nonneg _).trans he
  have nn : ∀ (c : ℝ), ‖((c : ℝ) : ℂ)‖ ≤ |c| := fun c => by rw [Complex.norm_real, Real.norm_eq_abs]
  set p : ℂ := 1 - η * (12 - 15 * η) / 8 with hp
  have he' : ‖η‖ ≤ 1 / 4 := he.trans h4
  have hP : ‖p‖ ≤ 1.4922 := by
    have : p = 1 + η * (((-3 / 2 : ℝ) : ℂ) + η * ((15 / 8 : ℝ) : ℂ)) := by rw [hp]; push_cast; ring
    rw [this]
    exact hb he' (A := 1) (B := 1.96875) (by norm_num) (hbc _ he' ((nn _).trans le_rfl) (by norm_num)) (by norm_num)
  have hq : (1 + η) ^ 3 * p ^ 2 = 1 + η ^ 3 * (((35 / 8 : ℝ) : ℂ) + η * (((105 / 64 : ℝ) : ℂ) + η * (((-21 / 64 : ℝ) : ℂ) + η * (((315 / 64 : ℝ) : ℂ) + η * ((225 / 64 : ℝ) : ℂ))))) := by
    rw [hp]; push_cast; ring
  have hδ : ‖η ^ 3 * (((35 / 8 : ℝ) : ℂ) + η * (((105 / 64 : ℝ) : ℂ) + η * (((-21 / 64 : ℝ) : ℂ) + η * (((315 / 64 : ℝ) : ℂ) + η * ((225 / 64 : ℝ) : ℂ)))))‖ ≤ 4.8965 * e ^ 3 := by
    rw [norm_mul, norm_pow, mul_comm]
    refine mul_le_mul ?_ (pow_le_pow_left₀ (norm_nonneg _) he 3) (by positivity) (by norm_num)
    exact hbc _ he' (B := 2.0854) (hbc _ he' (B := 1.7784) (hbc _ he' (B := 5.801)
      (hbc _ he' ((nn _).trans le_rfl) (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)
  have e3 : e ^ 3 ≤ 1 / 64 := by have := pow_le_pow_left₀ h0 h4 3; norm_num at this ⊢; exact this
  have e30 : 0 ≤ e ^ 3 := by positivity
  obtain ⟨r', h1, h2⟩ := let32_of hη hr hq hδ (by linarith) hP
  refine ⟨r', h1, h2.trans ?_⟩
  have hd : (0 : ℝ) < 2 - 3 * (4.8965 * e ^ 3) := by linarith
  rw [← mul_div_assoc, div_le_iff₀ hd]
  nlinarith

/-- **letter `r^3 = g`, degree 2**: `r = w c r'` with a third root of unity `w` and a constant `c` near `1 / lam` -/
theorem letcb {η g r lam c : ℂ} {e κ : ℝ} (hη : lam ^ 3 * g = 1 + η) (hr : r ^ 3 = g) (he : ‖η‖ ≤ e) (h4 : e ≤ 1 / 4) (hc : ‖c * lam - 1‖ ≤ κ) (hκ : κ ≤ 1 / 4) :
    ∃ w r' : ℂ, w ^ 3 = 1 ∧ r = w * (c * r') ∧ ‖r' - (1 + η / 3 - η ^ 2 / 9)‖ ≤ 1 / 6 * e ^ 3 + 3 / 2 * κ := by
  have h0 : 0 ≤ e := (norm_nonneg _).trans he
  have k0 : 0 ≤ κ := (norm_nonneg _).trans hc
  have he' : ‖η‖ ≤ 1 / 4 := he.trans h4
  have nn : ∀ (c : ℝ), ‖((c : ℝ) : ℂ)‖ ≤ |c| := fun c => by rw [Complex.norm_real, Real.norm_eq_abs]
  set p : ℂ := 1 + η / 3 - η ^ 2 / 9 with hp
  have hP : ‖p‖ ≤ 1.0903 := by
    have : p = 1 + η * (((1 / 3 : ℝ) : ℂ) + η * ((-1 / 9 : ℝ) : ℂ)) := by rw [hp]; push_cast; ring
    rw [this]
    exact hb he' (A := 1) (B := 13 / 36) (by norm_num) (hbc _ he' ((nn _).trans le_rfl) (by norm_num)) (by norm_num)
  have hq : p ^ 3 = 1 + η + η ^ 3 * (((-5 / 27 : ℝ) : ℂ) + η * (((0 : ℝ) : ℂ) + η * (((1 / 81 : ℝ) : ℂ) + η * ((-1 / 729 : ℝ) : ℂ)))) := by rw [hp]; push_cast; ring
  set δ : ℂ := η ^ 3 * (((-5 / 27 : ℝ) : ℂ) + η * (((0 : ℝ) : ℂ) + η * (((1 / 81 : ℝ) : ℂ) + η * ((-1 / 729 : ℝ) : ℂ)))) with hδd
  have hδ : ‖δ‖ ≤ 0.1861 * e ^ 3 := by
    rw [hδd, norm_mul, norm_pow, mul_comm]
    refine mul_le_mul ?_ (pow_le_pow_left₀ (norm_nonneg _) he 3) (by positivity) (by norm_num)
    exact hbc _ he' (B := 0.0033) (hbc _ he' (B := 0.0128) (hbc _ he' ((nn _).trans le_rfl) (by norm_num)) (by norm_num)) (by norm_num)
  have e3 : e ^ 3 ≤ 1 / 64 := by have := pow_le_pow_left₀ h0 h4 3; norm_num at this ⊢; exact this
  have e30 : 0 ≤ e ^ 3 := by positivity
  have n1 : 0.747 ≤ ‖p ^ 3‖ := by
    have k := norm_sub_norm_le (1 : ℂ) (-(η + δ))
    rw [show (1 : ℂ) - -(η + δ) = p ^ 3 by rw [hq]; ring, norm_neg, norm_one] at k
    have := norm_add_le η δ
    linarith
  have hp0 : p ≠ 0 := fun h => by rw [h] at n1; norm_num at n1
  have hl : lam ≠ 0 := fun h => by
    rw [h] at hη; have : η = -1 := by linear_combination -hη
    rw [this] at he'; norm_num at he'
  have hs : (lam * r / p) ^ 3 = 1 + -δ / p ^ 3 := by
    rw [div_pow, mul_pow, hr, hη]; field_simp; rw [hq]; ring
  have hθ : ‖-δ / p ^ 3‖ ≤ 0.25 * e ^ 3 := by
    rw [norm_div, norm_neg, div_le_iff₀ (by linarith)]; nlinarith
  obtain ⟨w, hw, hwn, h1⟩ := cb_near hs hθ (by linarith)
  -- the number `c lam`
  have hcl : 3 / 4 ≤ ‖c * lam‖ := by have k := norm_sub_norm_le (1 : ℂ) (1 - c * lam); rw [sub_sub_cancel, norm_one, norm_sub_rev] at k; linarith
  have hc0 : c ≠ 0 := fun h => by rw [h] at hcl; norm_num at hcl
  have hw0 : w ≠ 0 := fun h => by rw [h] at hw; norm_num at hw
  refine ⟨w ^ 2, r * w / c, by rw [← pow_mul, show 2 * 3 = 3 * 2 by norm_num, pow_mul, hw, one_pow], ?_, ?_⟩
  · rw [show w ^ 2 * (c * (r * w / c)) = w ^ 3 * r by field_simp, hw, one_mul]
  · have e1 : r * w / c - p = p * (lam * r / p * w - 1) + (r * w * lam) * ((1 - c * lam) / (c * lam)) := by field_simp; ring
    have e2 : ‖p * (lam * r / p * w - 1)‖ ≤ 1.0903 * (0.25 * e ^ 3 / 2) := by rw [norm_mul]; exact mul_le_mul hP h1 (norm_nonneg _) (by norm_num)
    have e4 : ‖r * w * lam‖ ≤ 1.0925 := by
      have : r * w * lam = p + p * (lam * r / p * w - 1) := by field_simp; ring
      rw [this]; refine (norm_add_le _ _).trans ?_; linarith
    have e5 : ‖(1 - c * lam) / (c * lam)‖ ≤ 4 / 3 * κ := by
      rw [norm_div, div_le_iff₀ (by linarith), norm_sub_rev]; nlinarith
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    have e6 : ‖r * w * lam * ((1 - c * lam) / (c * lam))‖ ≤ 1.0925 * (4 / 3 * κ) := by rw [norm_mul]; exact mul_le_mul e4 e5 (norm_nonneg _) (by norm_num)
    linarith

/-- the principal branch: `Re r > 0` excludes the other two roots -/
theorem branch_one {w c r x : ℂ} {ξ : ℝ} (hw : w ^ 3 = 1) (hr : r = w * (c * (1 + x))) (h0 : 0 < r.re) (hx : ‖x‖ ≤ ξ) (hc : 7 * |c.im| + 8 * (|c.re| + |c.im|) * ξ ≤ 4 * c.re) : w = 1 := by
  by_contra hne
  have h1 : w ^ 2 + w + 1 = 0 := by
    have : (w - 1) * (w ^ 2 + w + 1) = 0 := by linear_combination hw
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hne
    · exact h
  -- real and imaginary part of `w`
  have re1 := congrArg Complex.re h1
  have im1 := congrArg Complex.im h1
  simp [pow_two] at re1 im1
  have hi : w.im ≠ 0 := fun h => by rw [h] at re1; nlinarith [sq_nonneg (w.re + 1 / 2)]
  have hre : w.re = -1 / 2 := by
    have : w.im * (2 * w.re + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hi
    · linarith
  have him : w.im ^ 2 = 3 / 4 := by rw [hre] at re1; nlinarith
  have hia : |w.im| ≤ 7 / 8 := by rw [← Real.sqrt_sq_eq_abs, him]; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have wn : ‖w‖ = 1 := by
    have : ‖w‖ ^ 3 = 1 := by rw [← norm_pow, hw, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp this
  have cn : ‖c‖ ≤ |c.re| + |c.im| := Complex.norm_le_abs_re_add_abs_im c
  have e : r.re = (w * c).re + (w * c * x).re := by rw [hr, ← Complex.add_re]; congr 1; ring
  have e1 : (w * c * x).re ≤ (|c.re| + |c.im|) * ξ := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (by rw [norm_mul, norm_mul, wn, one_mul]; exact mul_le_mul cn hx (norm_nonneg _) (by positivity)))
  have e2 : (w * c).re = -1 / 2 * c.re - w.im * c.im := by rw [Complex.mul_re, hre]
  have e3 : -(w.im * c.im) ≤ 7 / 8 * |c.im| := (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hia (abs_nonneg _))
  rw [e, e2] at h0
  nlinarith

/-- **letter `r g = 1`, degree 3** -/
theorem letinv {η g r lam : ℂ} {e : ℝ} (hη : lam * g = 1 + η) (hr : r * g = 1) (he : ‖η‖ ≤ e) (h4 : e ≤ 1 / 4) : ∃ r' : ℂ, r = lam * r' ∧ ‖r' - (1 - η * (1 - η * (1 - η)))‖ ≤ 4 / 3 * e ^ 4 := by
  have h0 : 0 ≤ e := (norm_nonneg _).trans he
  have n1 : 3 / 4 ≤ ‖1 + η‖ := by have k := norm_sub_norm_le (1 : ℂ) (-η); rw [sub_neg_eq_add, norm_neg, norm_one] at k; linarith
  have h1 : 1 + η ≠ 0 := fun h => by rw [h] at n1; norm_num at n1
  have hl : lam ≠ 0 := fun h => h1 (by rw [← hη, h]; ring)
  refine ⟨r / lam, by field_simp, ?_⟩
  have e1 : r / lam = 1 / (1 + η) := by rw [← hη, div_eq_div_iff hl (by rw [hη]; exact h1)]; linear_combination lam * hr
  have e2 : r / lam - (1 - η * (1 - η * (1 - η))) = η ^ 4 / (1 + η) := by rw [e1]; field_simp; ring
  rw [e2, norm_div, norm_pow, div_le_iff₀ (by linarith)]
  have := pow_le_pow_left₀ (norm_nonneg _) he 4
  nlinarith [pow_nonneg h0 4]

end PT
#print axioms PT.let32
#print axioms PT.let32'
#print axioms PT.letcb
#print axioms PT.branch_one
#print axioms PT.letinv
