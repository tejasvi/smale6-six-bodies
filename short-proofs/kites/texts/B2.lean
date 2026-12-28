import B1c

set_option autoImplicit false

/-!
# B2.lean: the square roots `KT` and the T1 relations

* `kt_of_kd`: every `KD` extends to a `KT`.
* `roots`: the full proof's square roots `y` (`y_k^2 Z_k = 1`, `y1 = conj y0`, `y2, y3` real) are `y0 = s0 r (p + i q)`, `y2 = s2 r y2`, `y3 = s3 r y3`, `r = c^(-1/2)`, signs `s0, s2, s3`.
* `ee_rel`, `mx_rel`, `oo_rel`, `anti_rel`: the relations `EE`, `Mx`, `OO`, `Anti` of the four classes.
-/

namespace KSB

open KS KSM

/-! ### every `KD` extends to a `KT` -/

theorem kt_of_kd (k : KD) : ∃ K : KT, K.toKD = k := by
  have h2 : 0 < k.z2 := k.kz2
  have h3 : 0 < k.z3 := k.kz3
  have hM : 0 < k.M := by unfold KD.M; linarith [k.hm, k.hn]
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = k.z0 ^ 2 + k.M ^ 2 :=
    ⟨Real.sqrt (k.z0 ^ 2 + k.M ^ 2), Real.sqrt_pos.mpr (by positivity), Real.sq_sqrt (by positivity)⟩
  have hM2 : 0 < k.M ^ 2 := by positivity
  have hrp : 0 < r + k.z0 := by
    by_contra h
    have h1 : r ≤ -k.z0 := by linarith [not_lt.mp h]
    have h4 : r ^ 2 ≤ (-k.z0) ^ 2 := pow_le_pow_left₀ hr0.le h1 2
    nlinarith only [h4, hr, hM2]
  have hrm : 0 < r - k.z0 := by
    by_contra h
    have h1 : r ≤ k.z0 := by linarith [not_lt.mp h]
    have h4 : r ^ 2 ≤ k.z0 ^ 2 := pow_le_pow_left₀ hr0.le h1 2
    nlinarith only [h4, hr, hM2]
  obtain ⟨a, ha0, ha⟩ : ∃ a : ℝ, 0 < a ∧ a ^ 2 = (r + k.z0) / 2 := ⟨Real.sqrt ((r + k.z0) / 2), Real.sqrt_pos.mpr (by linarith), Real.sq_sqrt (by linarith)⟩
  obtain ⟨b, hb0, hb⟩ : ∃ b : ℝ, 0 < b ∧ b ^ 2 = (r - k.z0) / 2 := ⟨Real.sqrt ((r - k.z0) / 2), Real.sqrt_pos.mpr (by linarith), Real.sq_sqrt (by linarith)⟩
  have hab : 2 * (a * b) = k.M := by
    have h1 : (2 * (a * b)) ^ 2 = k.M ^ 2 := by
      have h5 : (2 * (a * b)) ^ 2 = 4 * (a ^ 2 * b ^ 2) := by ring
      rw [h5, ha, hb]; linear_combination hr
    exact (pow_left_inj₀ (by positivity) hM.le two_ne_zero).mp h1
  have hr2 : r ^ 2 ≠ 0 := by positivity
  have hu2 : (Real.sqrt k.z2)⁻¹ ^ 2 * k.z2 = 1 := by rw [inv_pow, Real.sq_sqrt h2.le, inv_mul_cancel₀ h2.ne']
  have hu3 : (Real.sqrt k.z3)⁻¹ ^ 2 * k.z3 = 1 := by rw [inv_pow, Real.sq_sqrt h3.le, inv_mul_cancel₀ h3.ne']
  have ep : ((a / r) ^ 2 - (-(b / r)) ^ 2) * k.z0 - 2 * (a / r) * -(b / r) * k.M = 1 := by
    have h1 : ((a / r) ^ 2 - (-(b / r)) ^ 2) * k.z0 - 2 * (a / r) * -(b / r) * k.M = ((a ^ 2 - b ^ 2) * k.z0 + 2 * (a * b) * k.M) / r ^ 2 := by field_simp; ring
    rw [h1, hab, ha, hb, div_eq_one_iff_eq hr2]; linear_combination -hr
  have ei : ((a / r) ^ 2 - (-(b / r)) ^ 2) * k.M + 2 * (a / r) * -(b / r) * k.z0 = 0 := by
    have h1 : ((a / r) ^ 2 - (-(b / r)) ^ 2) * k.M + 2 * (a / r) * -(b / r) * k.z0 = ((a ^ 2 - b ^ 2) * k.M - 2 * (a * b) * k.z0) / r ^ 2 := by field_simp; ring
    rw [h1, hab, ha, hb]
    have h2 : ((r + k.z0) / 2 - (r - k.z0) / 2) * k.M - k.M * k.z0 = 0 := by ring
    rw [h2, zero_div]
  exact ⟨{ toKD := k, y2 := (Real.sqrt k.z2)⁻¹, y3 := (Real.sqrt k.z3)⁻¹, p := a / r, q := -(b / r)
           hy2 := inv_pos.mpr (Real.sqrt_pos.mpr h2), hy3 := inv_pos.mpr (Real.sqrt_pos.mpr h3)
           hp := div_pos ha0 hr0, hq := neg_neg_of_pos (div_pos hb0 hr0), hy2s := hu2, hy3s := hu3, hpr := ep, hpi := ei }, rfl⟩

/-! ### the full proof's square roots -/

theorem sgn_sq {a : ℝ} (h : a = 1 ∨ a = -1) : a * a = 1 := by rcases h with rfl | rfl <;> norm_num

theorem sq_eq_pm {a b : ℂ} (h : a ^ 2 = b ^ 2) : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ a = (σ : ℂ) * b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h1 | h1
  · exact ⟨1, Or.inl rfl, by rw [h1]; simp⟩
  · exact ⟨-1, Or.inr rfl, by rw [h1]; simp⟩

/-- the full proof's square roots in the numbers of `K` -/
structure Roots (K : KT) (r σ0 σ2 σ3 : ℝ) (y : Fin 4 → ℂ) : Prop where
  h0s : σ0 = 1 ∨ σ0 = -1
  h2s : σ2 = 1 ∨ σ2 = -1
  h3s : σ3 = 1 ∨ σ3 = -1
  h0 : y 0 = ((σ0 * r : ℝ) : ℂ) * ((K.p : ℂ) + (K.q : ℂ) * Complex.I)
  h1 : y 1 = ((σ0 * r : ℝ) : ℂ) * ((K.p : ℂ) - (K.q : ℂ) * Complex.I)
  h2 : y 2 = ((σ2 * r * K.y2 : ℝ) : ℂ)
  h3 : y 3 = ((σ3 * r * K.y3 : ℝ) : ℂ)

theorem KT_root (K : KT) : ((K.p : ℂ) + (K.q : ℂ) * Complex.I) ^ 2 * ((K.toKD.z0 : ℂ) + (K.toKD.M : ℂ) * Complex.I) = 1 := by
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
  have h1 : ((K.p : ℂ) ^ 2 - (K.q : ℂ) ^ 2) * K.toKD.z0 - 2 * K.p * K.q * K.toKD.M = 1 := by exact_mod_cast K.hpr
  have h2 : ((K.p : ℂ) ^ 2 - (K.q : ℂ) ^ 2) * K.toKD.M + 2 * K.p * K.q * K.toKD.z0 = 0 := by exact_mod_cast K.hpi
  linear_combination h1 + Complex.I * h2 + ((K.q : ℂ) ^ 2 * K.toKD.z0 + 2 * K.p * K.q * K.toKD.M) * hI2 + ((K.q : ℂ) ^ 2 * K.toKD.M) * hI3

theorem roots {K : KT} {m0 c c' s : ℝ} {Z W y : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ} (h : Frame K.toKD m0 c c' s Z W P)
    (hy : ∀ i, y i ^ 2 * Z i = 1) (hy1 : y 1 = starRingEnd ℂ (y 0)) :
    ∃ r σ0 σ2 σ3 : ℝ, 0 < r ∧ r ^ 2 * c = 1 ∧ Roots K r σ0 σ2 σ3 y := by
  have hc := h.hc
  have hr2 : (Real.sqrt c)⁻¹ ^ 2 * c = 1 := by rw [inv_pow, Real.sq_sqrt hc.le, inv_mul_cancel₀ hc.ne']
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 * c = 1 := ⟨(Real.sqrt c)⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr hc), hr2⟩
  have hrC : (r : ℂ) ^ 2 * c = 1 := by exact_mod_cast hr
  have key : ∀ {a b z : ℂ}, a ^ 2 * z = 1 → b ^ 2 * z = 1 → a ^ 2 = b ^ 2 := by
    intro a b z h1 h2
    have hz : z ≠ 0 := by intro h3; rw [h3, mul_zero] at h1; exact zero_ne_one h1
    exact mul_right_cancel₀ hz (h1.trans h2.symm)
  obtain ⟨σ0, s0, e0⟩ := sq_eq_pm (key (b := (r : ℂ) * ((K.p : ℂ) + (K.q : ℂ) * Complex.I)) (hy 0)
    (by rw [h.hZ0]; linear_combination ((r : ℂ) ^ 2 * c) * KT_root K + hrC))
  have hy2C : (K.y2 : ℂ) ^ 2 * K.toKD.z2 = 1 := by exact_mod_cast K.hy2s
  have hy3C : (K.y3 : ℂ) ^ 2 * K.toKD.z3 = 1 := by exact_mod_cast K.hy3s
  obtain ⟨σ2, s2, e2⟩ := sq_eq_pm (key (b := (r : ℂ) * (K.y2 : ℂ)) (hy 2) (by rw [h.hZ2]; linear_combination ((r : ℂ) ^ 2 * c) * hy2C + hrC))
  obtain ⟨σ3, s3, e3⟩ := sq_eq_pm (key (b := (r : ℂ) * (K.y3 : ℂ)) (hy 3) (by rw [h.hZ3]; linear_combination ((r : ℂ) ^ 2 * c) * hy3C + hrC))
  refine ⟨r, σ0, σ2, σ3, hr0, hr, s0, s2, s3, ?_, ?_, ?_, ?_⟩
  · rw [e0]; push_cast; ring
  · rw [hy1, e0]; simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  · rw [e2]; push_cast; ring
  · rw [e3]; push_cast; ring

/-! ### the T1 relations of the classes -/

/-- real and imaginary part of `Psum` -/
theorem psum_val {K : KT} {m0 r σ0 σ2 σ3 : ℝ} {y : Fin 4 → ℂ} (hR : Roots K r σ0 σ2 σ3 y) (a : Fin 4 → ℝ) :
    PsumK ![m0, m0, m0 * K.m, m0 * K.n] a y =
      ((m0 * r * (σ0 * (a 0 + a 1) * K.p + a 2 * σ2 * (K.m * K.y2) + a 3 * σ3 * (K.n * K.y3)) : ℝ) : ℂ) + ((m0 * r * (σ0 * (a 0 - a 1) * K.q) : ℝ) : ℂ) * Complex.I := by
  have h : PsumK ![m0, m0, m0 * K.m, m0 * K.n] a y = ((m0 * a 0 : ℝ) : ℂ) * y 0 + ((m0 * a 1 : ℝ) : ℂ) * y 1 + ((m0 * K.m * a 2 : ℝ) : ℂ) * y 2 + ((m0 * K.n * a 3 : ℝ) : ℂ) * y 3 := rfl
  rw [h, hR.h0, hR.h1, hR.h2, hR.h3]; push_cast; ring

theorem re_im_zero {a b : ℝ} (h : (a : ℂ) + (b : ℂ) * Complex.I = 0) : a = 0 ∧ b = 0 := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im] at hr hi
  exact ⟨by linarith, by linarith⟩

/-- class EE: `s2 = al0 s0 al2 s2`, `s3 = al0 s0 al3 s3` (products of the signs `alpha` and of the branches of `y`) -/
theorem ee_rel {K : KT} {m0 r σ0 σ2 σ3 : ℝ} {y : Fin 4 → ℂ} (hm0 : 0 < m0) (hr : 0 < r) (hR : Roots K r σ0 σ2 σ3 y) {a : Fin 4 → ℝ} (ha0 : a 0 = 1 ∨ a 0 = -1)
    (h01 : a 0 = a 1) (hP : PsumK ![m0, m0, m0 * K.m, m0 * K.n] a y = 0) : K.EE (a 0 * σ0 * (a 2 * σ2)) (a 0 * σ0 * (a 3 * σ3)) := by
  rw [psum_val hR] at hP
  have h1 := (mul_eq_zero.mp (re_im_zero hP).1).resolve_left (mul_pos hm0 hr).ne'
  rw [← h01] at h1
  have e0 := sgn_sq ha0
  have e1 := sgn_sq hR.h0s
  unfold KT.EE
  linear_combination (a 0 * σ0) * h1 - 2 * K.p * (σ0 * σ0) * e0 - 2 * K.p * e1

/-- class Mx: on the full proof's curve `m2^2 Z3 = m3^2 Z2` -/
theorem mx_rel {K : KT} {m0 c c' s : ℝ} {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ} (h : Frame K.toKD m0 c c' s Z W P)
    (hc : (m0 * K.m) ^ 2 * (Z 3).re = (m0 * K.n) ^ 2 * (Z 2).re) : K.Mx := by
  have e2 : (Z 2).re = c * K.toKD.z2 := by rw [h.hZ2]; simp
  have e3 : (Z 3).re = c * K.toKD.z3 := by rw [h.hZ3]; simp
  rw [e2, e3] at hc
  have h1 : K.m ^ 2 * K.toKD.z3 = K.n ^ 2 * K.toKD.z2 := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 h.hm0.ne') h.hc.ne')
    linear_combination hc
  have h2 : (K.m * K.y2) ^ 2 = (K.n * K.y3) ^ 2 := by
    linear_combination -(K.m ^ 2 * K.y2 ^ 2) * K.hy3s + (K.n ^ 2 * K.y3 ^ 2) * K.hy2s + (K.y2 ^ 2 * K.y3 ^ 2) * h1
  unfold KT.Mx
  exact (pow_left_inj₀ (mul_pos K.hm K.hy2).le (mul_pos K.hn K.hy3).le two_ne_zero).mp h2

/-- class OO with the signs `al0 be0 al2 be2 = 1`, `al0 be0 al3 be3 = -1` of the full proof's normal form -/
theorem oo_rel {K : KT} {m0 r σ0 σ2 σ3 : ℝ} {y : Fin 4 → ℂ} (hm0 : 0 < m0) (hr : 0 < r) (hR : Roots K r σ0 σ2 σ3 y) {a b : Fin 4 → ℝ}
    (ha : ∀ i, a i = 1 ∨ a i = -1) (hb : ∀ i, b i = 1 ∨ b i = -1)
    (hrel : (m0 * K.m * a 2 * (y 2).re + m0 * K.n * a 3 * (y 3).re) * (m0 * K.m * b 2 * (y 2).re + m0 * K.n * b 3 * (y 3).re) + 4 * m0 ^ 2 * a 0 * b 0 * (y 0).im ^ 2 = 0)
    (h2 : a 0 * b 0 * a 2 * b 2 = 1) (h3 : a 0 * b 0 * a 3 * b 3 = -1) : K.OO := by
  have e2 : (y 2).re = σ2 * r * K.y2 := by rw [hR.h2]; simp
  have e3 : (y 3).re = σ3 * r * K.y3 := by rw [hR.h3]; simp
  have e0 : (y 0).im = σ0 * r * K.q := by rw [hR.h0]; simp
  rw [e2, e3, e0] at hrel
  have s0 := sgn_sq hR.h0s
  have s2 := sgn_sq hR.h2s
  have s3 := sgn_sq hR.h3s
  have A0 := sgn_sq (ha 0)
  have A2 := sgn_sq (ha 2)
  have A3 := sgn_sq (ha 3)
  have B0 := sgn_sq (hb 0)
  have hb2 : b 2 = a 0 * b 0 * a 2 := by
    linear_combination (a 0 * b 0 * a 2) * h2 - (b 2 * (b 0 * b 0) * (a 2 * a 2)) * A0 - (b 2 * (a 2 * a 2)) * B0 - b 2 * A2
  have hb3 : b 3 = -(a 0 * b 0 * a 3) := by
    linear_combination (a 0 * b 0 * a 3) * h3 - (b 3 * (b 0 * b 0) * (a 3 * a 3)) * A0 - (b 3 * (a 3 * a 3)) * B0 - b 3 * A3
  rw [hb2, hb3] at hrel
  unfold KT.OO
  apply (mul_eq_zero.mp (?_ : (m0 ^ 2 * r ^ 2) * ((K.m * K.y2) ^ 2 - (K.n * K.y3) ^ 2 + 4 * K.q ^ 2) = 0)).resolve_left (by positivity)
  linear_combination (a 0 * b 0) * hrel -
    m0 ^ 2 * r ^ 2 * ((K.m * K.y2) ^ 2 * (a 2 * a 2 * (σ2 * σ2)) - (K.n * K.y3) ^ 2 * (a 3 * a 3 * (σ3 * σ3)) + 4 * K.q ^ 2 * (σ0 * σ0)) * (b 0 * b 0 * A0 + B0) -
    m0 ^ 2 * r ^ 2 * (K.m * K.y2) ^ 2 * (σ2 * σ2 * A2 + s2) + m0 ^ 2 * r ^ 2 * (K.n * K.y3) ^ 2 * (σ3 * σ3 * A3 + s3) - m0 ^ 2 * r ^ 2 * (4 * K.q ^ 2) * s0

/-- class OO antiphase (`mu = 1`): `s2 = be0 s0 al2 s2`, `s3 = be0 s0 al3 s3` -/
theorem anti_rel {K : KT} {m0 r σ0 σ2 σ3 : ℝ} {y : Fin 4 → ℂ} (hm0 : 0 < m0) (hr : 0 < r) (hR : Roots K r σ0 σ2 σ3 y) {a b : Fin 4 → ℝ}
    (hb0 : b 0 = 1 ∨ b 0 = -1) (h01 : a 0 = -a 1) (g01 : b 0 = -b 1)
    (hT : PsumK ![m0, m0, m0 * K.m, m0 * K.n] a y * ((1 : ℝ) : ℂ) + Complex.I * PsumK ![m0, m0, m0 * K.m, m0 * K.n] b y = 0) :
    K.Anti (b 0 * σ0 * (a 2 * σ2)) (b 0 * σ0 * (a 3 * σ3)) := by
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  rw [psum_val hR, psum_val hR] at hT
  have h1 : ((m0 * r * (σ0 * (a 0 + a 1) * K.p + a 2 * σ2 * (K.m * K.y2) + a 3 * σ3 * (K.n * K.y3) - σ0 * (b 0 - b 1) * K.q) : ℝ) : ℂ) +
      ((m0 * r * (σ0 * (a 0 - a 1) * K.q + (σ0 * (b 0 + b 1) * K.p + b 2 * σ2 * (K.m * K.y2) + b 3 * σ3 * (K.n * K.y3))) : ℝ) : ℂ) * Complex.I = 0 := by
    push_cast at hT ⊢
    linear_combination hT - ((m0 : ℂ) * r * (σ0 * (b 0 - b 1) * K.q)) * hI2
  have h2 := (mul_eq_zero.mp (re_im_zero h1).1).resolve_left (mul_pos hm0 hr).ne'
  have e0 := sgn_sq hb0
  have e1 := sgn_sq hR.h0s
  have a1 : a 1 = -a 0 := by linarith
  have b1 : b 1 = -b 0 := by linarith
  rw [a1, b1] at h2
  unfold KT.Anti
  linear_combination (b 0 * σ0) * h2 + 2 * K.q * (σ0 * σ0) * e0 + 2 * K.q * e1

end KSB

#print axioms KSB.kt_of_kd
#print axioms KSB.roots
#print axioms KSB.ee_rel
#print axioms KSB.mx_rel
#print axioms KSB.oo_rel
#print axioms KSB.anti_rel
