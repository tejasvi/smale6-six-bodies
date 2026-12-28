import B4b

set_option autoImplicit false

/-!
# B4c.lean: the four classes in the frame

Signs: `s2 = al0 s0 al2 s2'`, `s3 = al0 s0 al3 s3'` (EE, Mx, OO), `be0 s0 ..` (antiphase); `s0, s2', s3'` are the branches of the full proof's `y`.
* `mx_frame`, `oo_frame`: `K42HData` gives `HH B B = HH C C`, `HH B C = 0`.
* `ee_frame`, `anti_frame`: `sum b dz = 0` gives `HH b b = 0`.
-/

namespace KSB

open KS KSM

/-- the mass vector of the frame -/
abbrev mvF (K : KT) (m0 : ℝ) : Fin 4 → ℝ := ![m0, m0, m0 * K.m, m0 * K.n]

variable {K : KT} {m0 c c' s r σ0 σ2 σ3 : ℝ} {Z W y : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ} {a b : Fin 4 → ℝ}

theorem re_im_y (hR : Roots K r σ0 σ2 σ3 y) : (y 0).re = σ0 * r * K.p ∧ (y 0).im = σ0 * r * K.q ∧ (y 2).re = σ2 * r * K.y2 ∧ (y 3).re = σ3 * r * K.y3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hR.h0]; simp
  · rw [hR.h0]; simp
  · rw [hR.h2]; simp
  · rw [hR.h3]; simp

theorem Qim_val (hR : Roots K r σ0 σ2 σ3 y) (g : Fin 4 → ℝ) : k42Qim (mvF K m0) y g = 2 * m0 * g 0 * (σ0 * r * K.q) := by
  have h : k42Qim (mvF K m0) y g = 2 * m0 * g 0 * (y 0).im := rfl
  rw [h, (re_im_y hR).2.1]
theorem Pre_val (hR : Roots K r σ0 σ2 σ3 y) (g : Fin 4 → ℝ) :
    k42Pre (mvF K m0) y g = m0 * r * (2 * g 0 * σ0 * K.p + (g 2 * σ2 * (K.m * K.y2) + g 3 * σ3 * (K.n * K.y3))) := by
  have h : k42Pre (mvF K m0) y g = 2 * m0 * g 0 * (y 0).re + m0 * K.m * g 2 * (y 2).re + m0 * K.n * g 3 * (y 3).re := rfl
  rw [h, (re_im_y hR).1, (re_im_y hR).2.2.1, (re_im_y hR).2.2.2]; ring
theorem Sa_val (hR : Roots K r σ0 σ2 σ3 y) (g : Fin 4 → ℝ) :
    k42Sa (mvF K m0) y g = m0 * r * (g 2 * σ2 * (K.m * K.y2) + g 3 * σ3 * (K.n * K.y3)) := by
  have h : k42Sa (mvF K m0) y g = m0 * K.m * g 2 * (y 2).re + m0 * K.n * g 3 * (y 3).re := rfl
  rw [h, (re_im_y hR).2.2.1, (re_im_y hR).2.2.2]; ring

/-! ### the full proof's forcings have the shape `Sgn` -/

/-- the full proof's forcing `b0` of the class EE -/
noncomputable def b0E (mv : Fin 4 → ℝ) (Z y : Fin 4 → ℂ) (alpha : Fin 4 → ℝ) : Fin 4 → ℂ :=
  fun k => (((![mv 0, mv 0, mv 2, mv 3] : Fin 4 → ℝ) k * alpha k : ℝ) : ℂ) * (y k / Z k)

theorem sgn_E (h1 : a 0 = a 1) : Sgn K m0 Z y (a 0) 0 (a 2) (a 3) (b0E (mvF K m0) Z y a) := by
  constructor
  · show ((m0 * a 0 : ℝ) : ℂ) * (y 0 / Z 0) = _; push_cast; ring
  · show ((m0 * a 1 : ℝ) : ℂ) * (y 1 / Z 1) = _; rw [← h1]; push_cast; ring
  · show ((m0 * K.m * a 2 : ℝ) : ℂ) * (y 2 / Z 2) = _; push_cast; ring
  · show ((m0 * K.n * a 3 : ℝ) : ℂ) * (y 3 / Z 3) = _; push_cast; ring

theorem sgn_A (h1 : a 0 = -a 1) : Sgn K m0 Z y 0 (-a 0) (-(a 0 * b 0) * a 2) (-(a 0 * b 0) * a 3) (b0K (mvF K m0) Z y a b) := by
  have h2 : a 1 = -a 0 := by linarith
  constructor
  · show ((m0 * a 0 : ℝ) : ℂ) * (-Complex.I) * (y 0 / Z 0) = _; push_cast; ring
  · show ((m0 * a 1 : ℝ) : ℂ) * (-Complex.I) * (y 1 / Z 1) = _; rw [h2]; push_cast; ring
  · show ((m0 * K.m * (-(a 0 * b 0) * a 2) : ℝ) : ℂ) * (y 2 / Z 2) = _; push_cast; ring
  · show ((m0 * K.n * (-(a 0 * b 0) * a 3) : ℝ) : ℂ) * (y 3 / Z 3) = _; push_cast; ring

theorem sgn_B1 (h1 : a 0 = a 1) (g1 : b 0 = -b 1) :
    Sgn K m0 Z y (k42Qim (mvF K m0) y b * a 0) (k42Pre (mvF K m0) y a * b 0) (k42Qim (mvF K m0) y b * a 2) (k42Qim (mvF K m0) y b * a 3) (k42BpB1 (mvF K m0) Z y a b) := by
  have g2 : b 1 = -b 0 := by linarith
  constructor
  · show (m0 : ℂ) * (((k42Qim (mvF K m0) y b * a 0 : ℝ) : ℂ) + Complex.I * ((k42Pre (mvF K m0) y a * b 0 : ℝ) : ℂ)) * (y 0 / Z 0) = _; push_cast; ring
  · show (m0 : ℂ) * (((k42Qim (mvF K m0) y b * a 1 : ℝ) : ℂ) + Complex.I * ((k42Pre (mvF K m0) y a * b 1 : ℝ) : ℂ)) * (y 1 / Z 1) = _; rw [← h1, g2]; push_cast; ring
  · show ((m0 * K.m : ℝ) : ℂ) * ((k42Qim (mvF K m0) y b * a 2 : ℝ) : ℂ) * (y 2 / Z 2) = _; push_cast; ring
  · show ((m0 * K.n : ℝ) : ℂ) * ((k42Qim (mvF K m0) y b * a 3 : ℝ) : ℂ) * (y 3 / Z 3) = _; push_cast; ring

theorem sgn_C1 : Sgn K m0 Z y 0 0 (k42Pre (mvF K m0) y a * b 2) (k42Pre (mvF K m0) y a * b 3) (k42CpB1 (mvF K m0) Z y a b) := by
  constructor
  · show (0 : ℂ) = _; push_cast; ring
  · show (0 : ℂ) = _; push_cast; ring
  · show ((m0 * K.m : ℝ) : ℂ) * ((k42Pre (mvF K m0) y a * b 2 : ℝ) : ℂ) * (y 2 / Z 2) = _; push_cast; ring
  · show ((m0 * K.n : ℝ) : ℂ) * ((k42Pre (mvF K m0) y a * b 3 : ℝ) : ℂ) * (y 3 / Z 3) = _; push_cast; ring

theorem sgn_BO (h1 : a 0 = -a 1) :
    Sgn K m0 Z y 0 (-(k42Qim (mvF K m0) y b * a 0)) (k42Sa (mvF K m0) y a * b 2) (k42Sa (mvF K m0) y a * b 3) (k42BpOO (mvF K m0) Z y a b) := by
  have h2 : a 1 = -a 0 := by linarith
  constructor
  · show (m0 : ℂ) * (-Complex.I * ((k42Qim (mvF K m0) y b * a 0 : ℝ) : ℂ)) * (y 0 / Z 0) = _; push_cast; ring
  · show (m0 : ℂ) * (-Complex.I * ((k42Qim (mvF K m0) y b * a 1 : ℝ) : ℂ)) * (y 1 / Z 1) = _; rw [h2]; push_cast; ring
  · show ((m0 * K.m : ℝ) : ℂ) * ((k42Sa (mvF K m0) y a * b 2 : ℝ) : ℂ) * (y 2 / Z 2) = _; push_cast; ring
  · show ((m0 * K.n : ℝ) : ℂ) * ((k42Sa (mvF K m0) y a * b 3 : ℝ) : ℂ) * (y 3 / Z 3) = _; push_cast; ring

theorem sgn_CO (g1 : b 0 = -b 1) :
    Sgn K m0 Z y 0 (-(k42Sa (mvF K m0) y a * b 0)) (-(k42Qim (mvF K m0) y b * a 2)) (-(k42Qim (mvF K m0) y b * a 3)) (k42CpOO (mvF K m0) Z y a b) := by
  have g2 : b 1 = -b 0 := by linarith
  constructor
  · show (m0 : ℂ) * (-Complex.I * ((k42Sa (mvF K m0) y a * b 0 : ℝ) : ℂ)) * (y 0 / Z 0) = _; push_cast; ring
  · show (m0 : ℂ) * (-Complex.I * ((k42Sa (mvF K m0) y a * b 1 : ℝ) : ℂ)) * (y 1 / Z 1) = _; rw [g2]; push_cast; ring
  · show ((m0 * K.m : ℝ) : ℂ) * ((-(k42Qim (mvF K m0) y b * a 2) : ℝ) : ℂ) * (y 2 / Z 2) = _; push_cast; ring
  · show ((m0 * K.n : ℝ) : ℂ) * ((-(k42Qim (mvF K m0) y b * a 3) : ℝ) : ℂ) * (y 3 / Z 3) = _; push_cast; ring

theorem pm_ne {x : ℝ} (h : x = 1 ∨ x = -1) : x ≠ 0 := by rcases h with rfl | rfl <;> norm_num

/-! ### class EE -/

theorem ee_frame (h : Frame K.toKD m0 c c' s Z W P) (hD : K.toKD.D3 ≠ 0) (hr0 : 0 < r) (hrc : r ^ 2 * c = 1) (hR : Roots K r σ0 σ2 σ3 y)
    (ha0 : a 0 = 1 ∨ a 0 = -1) (h01 : a 0 = a 1) (hE : K.EE (a 0 * σ0 * (a 2 * σ2)) (a 0 * σ0 * (a 3 * σ3))) {dz dw : Fin 4 → ℂ}
    (hZ : ∀ i, K4LinRowZ (mvF K m0) Z W P dz dw i = 0) (hW : ∀ i, K4LinRowW (mvF K m0) Z W P dz dw i = b0E (mvF K m0) Z y a i)
    (hS : b0E (mvF K m0) Z y a 0 * dz 0 + b0E (mvF K m0) Z y a 1 * dz 1 + b0E (mvF K m0) Z y a 2 * dz 2 + b0E (mvF K m0) Z y a 3 * dz 3 = 0) :
    K.HH (K.bEE (a 0 * σ0 * (a 2 * σ2)) (a 0 * σ0 * (a 3 * σ3))) (K.bEE (a 0 * σ0 * (a 2 * σ2)) (a 0 * σ0 * (a 3 * σ3))) = 0 := by
  have s0 := sgn_sq hR.h0s
  have A0 := sgn_sq ha0
  have hb := sgn_E (K := K) (m0 := m0) (Z := Z) (y := y) h01
  unfold KT.EE at hE
  have ht : 2 * σ0 * (a 0 * K.p - 0 * K.q) + a 2 * σ2 * (K.m * K.y2) + a 3 * σ3 * (K.n * K.y3) = 0 := by
    linear_combination (a 0 * σ0) * hE - (a 2 * σ2 * (K.m * K.y2) + a 3 * σ3 * (K.n * K.y3)) * (σ0 * σ0 * A0 + s0)
  have e0 : σ0 * r ^ 3 * (a 0 * K.cr - 0 * K.ci) = a 0 * σ0 * r ^ 3 * (K.bEE (a 0 * σ0 * (a 2 * σ2)) (a 0 * σ0 * (a 3 * σ3))).1 := by
    show _ = a 0 * σ0 * r ^ 3 * K.cr; ring
  have e2 : a 2 * σ2 * r ^ 3 * K.y2 ^ 3 = a 0 * σ0 * r ^ 3 * (K.bEE (a 0 * σ0 * (a 2 * σ2)) (a 0 * σ0 * (a 3 * σ3))).2.1 := by
    show _ = a 0 * σ0 * r ^ 3 * (a 0 * σ0 * (a 2 * σ2) * K.y2 ^ 3)
    linear_combination -(a 2 * σ2 * r ^ 3 * K.y2 ^ 3) * (σ0 * σ0 * A0 + s0)
  have e3 : a 3 * σ3 * r ^ 3 * K.y3 ^ 3 = a 0 * σ0 * r ^ 3 * (K.bEE (a 0 * σ0 * (a 2 * σ2)) (a 0 * σ0 * (a 3 * σ3))).2.2 := by
    show _ = a 0 * σ0 * r ^ 3 * (a 0 * σ0 * (a 3 * σ3) * K.y3 ^ 3)
    linear_combination -(a 3 * σ3 * r ^ 3 * K.y3 ^ 3) * (σ0 * σ0 * A0 + s0)
  have v := val_HH h hD hrc hR hb hb ht hZ hW e0 e2 e3 e0 e2 e3
  have hk : a 0 * σ0 * r ^ 3 ≠ 0 := mul_ne_zero (mul_ne_zero (pm_ne ha0) (pm_ne hR.h0s)) (pow_ne_zero 3 hr0.ne')
  exact HH_zero h hD hk hk (by rw [hS]; rfl) v

/-! ### class OO, antiphase -/

theorem anti_frame (h : Frame K.toKD m0 c c' s Z W P) (hD : K.toKD.D3 ≠ 0) (hr0 : 0 < r) (hrc : r ^ 2 * c = 1) (hR : Roots K r σ0 σ2 σ3 y)
    (ha0 : a 0 = 1 ∨ a 0 = -1) (h01 : a 0 = -a 1) (hE : K.Anti (b 0 * σ0 * (a 2 * σ2)) (b 0 * σ0 * (a 3 * σ3))) {dz dw : Fin 4 → ℂ}
    (hZ : ∀ i, K4LinRowZ (mvF K m0) Z W P dz dw i = 0) (hW : ∀ i, K4LinRowW (mvF K m0) Z W P dz dw i = b0K (mvF K m0) Z y a b i)
    (hS : b0K (mvF K m0) Z y a b 0 * dz 0 + b0K (mvF K m0) Z y a b 1 * dz 1 + b0K (mvF K m0) Z y a b 2 * dz 2 + b0K (mvF K m0) Z y a b 3 * dz 3 = 0) :
    K.HH (K.bAnti (b 0 * σ0 * (a 2 * σ2)) (b 0 * σ0 * (a 3 * σ3))) (K.bAnti (b 0 * σ0 * (a 2 * σ2)) (b 0 * σ0 * (a 3 * σ3))) = 0 := by
  have s0 := sgn_sq hR.h0s
  have hb := sgn_A (K := K) (m0 := m0) (Z := Z) (y := y) (b := b) h01
  unfold KT.Anti at hE
  have ht : 2 * σ0 * (0 * K.p - -a 0 * K.q) + -(a 0 * b 0) * a 2 * σ2 * (K.m * K.y2) + -(a 0 * b 0) * a 3 * σ3 * (K.n * K.y3) = 0 := by
    linear_combination -(a 0 * σ0) * hE + (a 0 * b 0 * (a 2 * σ2 * (K.m * K.y2) + a 3 * σ3 * (K.n * K.y3))) * s0
  have e0 : σ0 * r ^ 3 * (0 * K.cr - -a 0 * K.ci) = a 0 * σ0 * r ^ 3 * (K.bAnti (b 0 * σ0 * (a 2 * σ2)) (b 0 * σ0 * (a 3 * σ3))).1 := by
    show _ = a 0 * σ0 * r ^ 3 * K.ci; ring
  have e2 : -(a 0 * b 0) * a 2 * σ2 * r ^ 3 * K.y2 ^ 3 = a 0 * σ0 * r ^ 3 * (K.bAnti (b 0 * σ0 * (a 2 * σ2)) (b 0 * σ0 * (a 3 * σ3))).2.1 := by
    show _ = a 0 * σ0 * r ^ 3 * (-(b 0 * σ0 * (a 2 * σ2)) * K.y2 ^ 3)
    linear_combination (a 0 * b 0 * a 2 * σ2 * r ^ 3 * K.y2 ^ 3) * s0
  have e3 : -(a 0 * b 0) * a 3 * σ3 * r ^ 3 * K.y3 ^ 3 = a 0 * σ0 * r ^ 3 * (K.bAnti (b 0 * σ0 * (a 2 * σ2)) (b 0 * σ0 * (a 3 * σ3))).2.2 := by
    show _ = a 0 * σ0 * r ^ 3 * (-(b 0 * σ0 * (a 3 * σ3)) * K.y3 ^ 3)
    linear_combination (a 0 * b 0 * a 3 * σ3 * r ^ 3 * K.y3 ^ 3) * s0
  have v := val_HH h hD hrc hR hb hb ht hZ hW e0 e2 e3 e0 e2 e3
  have hk : a 0 * σ0 * r ^ 3 ≠ 0 := mul_ne_zero (mul_ne_zero (pm_ne ha0) (pm_ne hR.h0s)) (pow_ne_zero 3 hr0.ne')
  exact HH_zero h hD hk hk (by rw [hS]; rfl) v

/-! ### two forcings -/

/-- from the three values of the form to the two equations -/
theorem two_eq {κ κ' x xx z : ℝ} {S1 S2 S3 : ℂ} (h : Frame K.toKD m0 c c' s Z W P) (hD : K.toKD.D3 ≠ 0) (hk : κ ≠ 0) (hk' : κ' ≠ 0) (hkk : κ * κ = κ' * κ')
    (h1 : S1 * (K.toKD.D3 : ℂ) = ((cst K.toKD m0 c c' * (κ * κ * x) : ℝ) : ℂ)) (h2 : S2 * (K.toKD.D3 : ℂ) = ((cst K.toKD m0 c c' * (κ' * κ' * xx) : ℝ) : ℂ))
    (h3 : S3 * (K.toKD.D3 : ℂ) = ((cst K.toKD m0 c c' * (κ' * κ * z) : ℝ) : ℂ)) (e : S1.re = S2.re) (e' : S3.re = 0) : x = xx ∧ z = 0 := by
  have r1 := congrArg Complex.re h1
  have r2 := congrArg Complex.re h2
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at r1 r2
  refine ⟨?_, HH_zero h hD hk' hk e' h3⟩
  rw [e, r2, ← hkk] at r1
  have h4 := mul_left_cancel₀ (cst_pos h hD).ne' r1
  exact (mul_left_cancel₀ (mul_ne_zero hk hk) h4).symm

/-! ### class Mx -/

theorem mx_frame (h : Frame K.toKD m0 c c' s Z W P) (hD : K.toKD.D3 ≠ 0) (hr0 : 0 < r) (hrc : r ^ 2 * c = 1) (hR : Roots K r σ0 σ2 σ3 y)
    (ha0 : a 0 = 1 ∨ a 0 = -1) (hb0 : b 0 = 1 ∨ b 0 = -1) (hb2 : b 2 = 1 ∨ b 2 = -1) (h01 : a 0 = a 1) (g01 : b 0 = -b 1)
    (hrel : m0 * K.m * b 2 * (y 2).re + m0 * K.n * b 3 * (y 3).re = 0) (hMx : K.Mx)
    (hH : K42HData (mvF K m0) Z W P (k42BpB1 (mvF K m0) Z y a b) (k42CpB1 (mvF K m0) Z y a b)) :
    K.HH (K.BMx (a 0 * σ0 * (a 2 * σ2)) (a 0 * σ0 * (a 3 * σ3))) (K.BMx (a 0 * σ0 * (a 2 * σ2)) (a 0 * σ0 * (a 3 * σ3))) =
      K.HH (K.CMx (a 0 * σ0 * (a 2 * σ2)) (a 0 * σ0 * (a 3 * σ3))) (K.CMx (a 0 * σ0 * (a 2 * σ2)) (a 0 * σ0 * (a 3 * σ3))) ∧
    K.HH (K.BMx (a 0 * σ0 * (a 2 * σ2)) (a 0 * σ0 * (a 3 * σ3))) (K.CMx (a 0 * σ0 * (a 2 * σ2)) (a 0 * σ0 * (a 3 * σ3))) = 0 := by
  have s0 := sgn_sq hR.h0s
  have t2 := sgn_sq hR.h2s
  have A0 := sgn_sq ha0
  have B0 := sgn_sq hb0
  have B2 := sgn_sq hb2
  have hm0 := h.hm0
  obtain ⟨dzB, dwB, dzC, dwC, -, -, z1, w1, z2, w2, e, e'⟩ := hH
  change ∀ i, K4LinRowZ (mvF K m0) Z W P dzB dwB i = 0 at z1
  change ∀ i, K4LinRowW (mvF K m0) Z W P dzB dwB i = _ at w1
  change ∀ i, K4LinRowZ (mvF K m0) Z W P dzC dwC i = 0 at z2
  change ∀ i, K4LinRowW (mvF K m0) Z W P dzC dwC i = _ at w2
  have sB := sgn_B1 (K := K) (m0 := m0) (Z := Z) (y := y) h01 g01
  have sC := sgn_C1 (K := K) (m0 := m0) (Z := Z) (y := y) (a := a) (b := b)
  rw [Qim_val hR, Pre_val hR] at sB
  rw [Pre_val hR] at sC
  -- the relation of the signs `be`
  have hrel' : b 2 * σ2 * (K.m * K.y2) + b 3 * σ3 * (K.n * K.y3) = 0 := by
    rw [(re_im_y hR).2.2.1, (re_im_y hR).2.2.2] at hrel
    apply (mul_eq_zero.mp (?_ : m0 * r * (b 2 * σ2 * (K.m * K.y2) + b 3 * σ3 * (K.n * K.y3)) = 0)).resolve_left (mul_pos hm0 hr0).ne'
    linear_combination hrel
  have hbs : b 3 * σ3 = -(b 2 * σ2) := by
    have h1 : K.n * K.y3 * (b 3 * σ3 + b 2 * σ2) = 0 := by unfold KT.Mx at hMx; linear_combination hrel' - (b 2 * σ2) * hMx
    have h2 := (mul_eq_zero.mp h1).resolve_left (mul_pos K.hn K.hy3).ne'
    linarith
  set S := a 2 * σ2 * (K.m * K.y2) + a 3 * σ3 * (K.n * K.y3) with hSd
  have hP : K.PreMx (a 0 * σ0 * (a 2 * σ2)) (a 0 * σ0 * (a 3 * σ3)) = 2 * K.p + a 0 * σ0 * S := by unfold KT.PreMx; rw [hSd]; ring
  -- numbers of `B`
  have tB : 2 * σ0 * (2 * m0 * b 0 * (σ0 * r * K.q) * a 0 * K.p - m0 * r * (2 * a 0 * σ0 * K.p + S) * b 0 * K.q) +
      2 * m0 * b 0 * (σ0 * r * K.q) * a 2 * σ2 * (K.m * K.y2) + 2 * m0 * b 0 * (σ0 * r * K.q) * a 3 * σ3 * (K.n * K.y3) = 0 := by rw [hSd]; ring
  have e0 : σ0 * r ^ 3 * (2 * m0 * b 0 * (σ0 * r * K.q) * a 0 * K.cr - m0 * r * (2 * a 0 * σ0 * K.p + S) * b 0 * K.ci) =
      m0 * r ^ 4 * (a 0 * b 0) * (K.BMx (a 0 * σ0 * (a 2 * σ2)) (a 0 * σ0 * (a 3 * σ3))).1 := by
    show _ = m0 * r ^ 4 * (a 0 * b 0) * (2 * K.q * K.cr - K.PreMx (a 0 * σ0 * (a 2 * σ2)) (a 0 * σ0 * (a 3 * σ3)) * K.ci)
    rw [hP]
    linear_combination (m0 * r ^ 4 * (2 * a 0 * b 0 * K.q * K.cr - 2 * a 0 * b 0 * K.p * K.ci)) * s0 + (m0 * r ^ 4 * b 0 * σ0 * S * K.ci) * A0
  have e2 : 2 * m0 * b 0 * (σ0 * r * K.q) * a 2 * σ2 * r ^ 3 * K.y2 ^ 3 = m0 * r ^ 4 * (a 0 * b 0) * (K.BMx (a 0 * σ0 * (a 2 * σ2)) (a 0 * σ0 * (a 3 * σ3))).2.1 := by
    show _ = m0 * r ^ 4 * (a 0 * b 0) * (2 * K.q * (a 0 * σ0 * (a 2 * σ2)) * K.y2 ^ 3)
    linear_combination -(2 * m0 * r ^ 4 * b 0 * σ0 * K.q * a 2 * σ2 * K.y2 ^ 3) * A0
  have e3 : 2 * m0 * b 0 * (σ0 * r * K.q) * a 3 * σ3 * r ^ 3 * K.y3 ^ 3 = m0 * r ^ 4 * (a 0 * b 0) * (K.BMx (a 0 * σ0 * (a 2 * σ2)) (a 0 * σ0 * (a 3 * σ3))).2.2 := by
    show _ = m0 * r ^ 4 * (a 0 * b 0) * (2 * K.q * (a 0 * σ0 * (a 3 * σ3)) * K.y3 ^ 3)
    linear_combination -(2 * m0 * r ^ 4 * b 0 * σ0 * K.q * a 3 * σ3 * K.y3 ^ 3) * A0
  -- numbers of `C`
  have tC : 2 * σ0 * (0 * K.p - 0 * K.q) + m0 * r * (2 * a 0 * σ0 * K.p + S) * b 2 * σ2 * (K.m * K.y2) + m0 * r * (2 * a 0 * σ0 * K.p + S) * b 3 * σ3 * (K.n * K.y3) = 0 := by
    linear_combination (m0 * r * (2 * a 0 * σ0 * K.p + S)) * hrel'
  have f0 : σ0 * r ^ 3 * (0 * K.cr - 0 * K.ci) = m0 * r ^ 4 * (a 0 * σ0 * (b 2 * σ2)) * (K.CMx (a 0 * σ0 * (a 2 * σ2)) (a 0 * σ0 * (a 3 * σ3))).1 := by
    show _ = m0 * r ^ 4 * (a 0 * σ0 * (b 2 * σ2)) * 0; ring
  have f2 : m0 * r * (2 * a 0 * σ0 * K.p + S) * b 2 * σ2 * r ^ 3 * K.y2 ^ 3 =
      m0 * r ^ 4 * (a 0 * σ0 * (b 2 * σ2)) * (K.CMx (a 0 * σ0 * (a 2 * σ2)) (a 0 * σ0 * (a 3 * σ3))).2.1 := by
    show _ = m0 * r ^ 4 * (a 0 * σ0 * (b 2 * σ2)) * (K.PreMx (a 0 * σ0 * (a 2 * σ2)) (a 0 * σ0 * (a 3 * σ3)) * K.y2 ^ 3)
    rw [hP]
    linear_combination -(m0 * r ^ 4 * b 2 * σ2 * K.y2 ^ 3 * S) * (σ0 * σ0 * A0 + s0)
  have f3 : m0 * r * (2 * a 0 * σ0 * K.p + S) * b 3 * σ3 * r ^ 3 * K.y3 ^ 3 =
      m0 * r ^ 4 * (a 0 * σ0 * (b 2 * σ2)) * (K.CMx (a 0 * σ0 * (a 2 * σ2)) (a 0 * σ0 * (a 3 * σ3))).2.2 := by
    show _ = m0 * r ^ 4 * (a 0 * σ0 * (b 2 * σ2)) * -(K.PreMx (a 0 * σ0 * (a 2 * σ2)) (a 0 * σ0 * (a 3 * σ3)) * K.y3 ^ 3)
    rw [hP]
    linear_combination (m0 * r ^ 4 * (2 * a 0 * σ0 * K.p + S) * K.y3 ^ 3) * hbs + (m0 * r ^ 4 * b 2 * σ2 * K.y3 ^ 3 * S) * (σ0 * σ0 * A0 + s0)
  have vB := val_HH h hD hrc hR sB sB tB z1 w1 e0 e2 e3 e0 e2 e3
  have vC := val_HH h hD hrc hR sC sC tC z2 w2 f0 f2 f3 f0 f2 f3
  have vBC := val_HH h hD hrc hR sC sB tB z2 w2 f0 f2 f3 e0 e2 e3
  have hmr : m0 * r ^ 4 ≠ 0 := by positivity
  have hk : m0 * r ^ 4 * (a 0 * b 0) ≠ 0 := mul_ne_zero hmr (mul_ne_zero (pm_ne ha0) (pm_ne hb0))
  have hk' : m0 * r ^ 4 * (a 0 * σ0 * (b 2 * σ2)) ≠ 0 := mul_ne_zero hmr (mul_ne_zero (mul_ne_zero (pm_ne ha0) (pm_ne hR.h0s)) (mul_ne_zero (pm_ne hb2) (pm_ne hR.h2s)))
  have hkk : m0 * r ^ 4 * (a 0 * b 0) * (m0 * r ^ 4 * (a 0 * b 0)) = m0 * r ^ 4 * (a 0 * σ0 * (b 2 * σ2)) * (m0 * r ^ 4 * (a 0 * σ0 * (b 2 * σ2))) := by
    linear_combination ((m0 * r ^ 4) ^ 2) * (a 0 * a 0) * (B0 - b 2 * b 2 * (σ2 * σ2) * s0 - σ2 * σ2 * B2 - t2)
  obtain ⟨u1, u2⟩ := two_eq h hD hk hk' hkk vB vC vBC e e'
  exact ⟨u1, by rw [HH_symm]; exact u2⟩

/-! ### class OO -/

theorem oo_frame (h : Frame K.toKD m0 c c' s Z W P) (hD : K.toKD.D3 ≠ 0) (hr0 : 0 < r) (hrc : r ^ 2 * c = 1) (hR : Roots K r σ0 σ2 σ3 y)
    (ha : ∀ i, a i = 1 ∨ a i = -1) (hb : ∀ i, b i = 1 ∨ b i = -1) (h01 : a 0 = -a 1) (g01 : b 0 = -b 1)
    (h2 : a 0 * b 0 * a 2 * b 2 = 1) (h3 : a 0 * b 0 * a 3 * b 3 = -1) (hOO : K.OO)
    (hH : K42HData (mvF K m0) Z W P (k42BpOO (mvF K m0) Z y a b) (k42CpOO (mvF K m0) Z y a b)) :
    K.HH (K.BOO (a 0 * σ0 * (a 2 * σ2)) (a 0 * σ0 * (a 3 * σ3))) (K.BOO (a 0 * σ0 * (a 2 * σ2)) (a 0 * σ0 * (a 3 * σ3))) =
      K.HH (K.COO (a 0 * σ0 * (a 2 * σ2)) (a 0 * σ0 * (a 3 * σ3))) (K.COO (a 0 * σ0 * (a 2 * σ2)) (a 0 * σ0 * (a 3 * σ3))) ∧
    K.HH (K.BOO (a 0 * σ0 * (a 2 * σ2)) (a 0 * σ0 * (a 3 * σ3))) (K.COO (a 0 * σ0 * (a 2 * σ2)) (a 0 * σ0 * (a 3 * σ3))) = 0 := by
  have s0 := sgn_sq hR.h0s
  have t2 := sgn_sq hR.h2s
  have t3 := sgn_sq hR.h3s
  have A0 := sgn_sq (ha 0)
  have A2 := sgn_sq (ha 2)
  have A3 := sgn_sq (ha 3)
  have B0 := sgn_sq (hb 0)
  have hm0 := h.hm0
  have hb2 : b 2 = a 0 * b 0 * a 2 := by
    linear_combination (a 0 * b 0 * a 2) * h2 - (b 2 * (b 0 * b 0) * (a 2 * a 2)) * A0 - (b 2 * (a 2 * a 2)) * B0 - b 2 * A2
  have hb3 : b 3 = -(a 0 * b 0 * a 3) := by
    linear_combination (a 0 * b 0 * a 3) * h3 - (b 3 * (b 0 * b 0) * (a 3 * a 3)) * A0 - (b 3 * (a 3 * a 3)) * B0 - b 3 * A3
  obtain ⟨dzB, dwB, dzC, dwC, -, -, z1, w1, z2, w2, e, e'⟩ := hH
  change ∀ i, K4LinRowZ (mvF K m0) Z W P dzB dwB i = 0 at z1
  change ∀ i, K4LinRowW (mvF K m0) Z W P dzB dwB i = _ at w1
  change ∀ i, K4LinRowZ (mvF K m0) Z W P dzC dwC i = 0 at z2
  change ∀ i, K4LinRowW (mvF K m0) Z W P dzC dwC i = _ at w2
  have sB := sgn_BO (K := K) (m0 := m0) (Z := Z) (y := y) (b := b) h01
  have sC := sgn_CO (K := K) (m0 := m0) (Z := Z) (y := y) (a := a) g01
  rw [Qim_val hR, Sa_val hR, hb2, hb3] at sB
  rw [Qim_val hR, Sa_val hR] at sC
  set S := a 2 * σ2 * (K.m * K.y2) + a 3 * σ3 * (K.n * K.y3) with hSd
  have hP : K.SaOO (a 0 * σ0 * (a 2 * σ2)) (a 0 * σ0 * (a 3 * σ3)) = a 0 * σ0 * S := by unfold KT.SaOO; rw [hSd]; ring
  unfold KT.OO at hOO
  -- numbers of `B`
  have tB : 2 * σ0 * (0 * K.p - -(2 * m0 * b 0 * (σ0 * r * K.q) * a 0) * K.q) + m0 * r * S * (a 0 * b 0 * a 2) * σ2 * (K.m * K.y2) +
      m0 * r * S * -(a 0 * b 0 * a 3) * σ3 * (K.n * K.y3) = 0 := by
    rw [hSd]
    linear_combination (m0 * r * (a 0 * b 0)) * hOO + (m0 * r * (a 0 * b 0)) * (4 * K.q ^ 2 * s0 + (K.m * K.y2) ^ 2 * (σ2 * σ2 * A2 + t2) - (K.n * K.y3) ^ 2 * (σ3 * σ3 * A3 + t3))
  have e0 : σ0 * r ^ 3 * (0 * K.cr - -(2 * m0 * b 0 * (σ0 * r * K.q) * a 0) * K.ci) =
      m0 * r ^ 4 * (a 0 * b 0) * (K.BOO (a 0 * σ0 * (a 2 * σ2)) (a 0 * σ0 * (a 3 * σ3))).1 := by
    show _ = m0 * r ^ 4 * (a 0 * b 0) * (2 * K.q * K.ci)
    linear_combination (2 * m0 * r ^ 4 * a 0 * b 0 * K.q * K.ci) * s0
  have e2 : m0 * r * S * (a 0 * b 0 * a 2) * σ2 * r ^ 3 * K.y2 ^ 3 = m0 * r ^ 4 * (a 0 * b 0) * (K.BOO (a 0 * σ0 * (a 2 * σ2)) (a 0 * σ0 * (a 3 * σ3))).2.1 := by
    show _ = m0 * r ^ 4 * (a 0 * b 0) * (K.SaOO (a 0 * σ0 * (a 2 * σ2)) (a 0 * σ0 * (a 3 * σ3)) * (a 0 * σ0 * (a 2 * σ2)) * K.y2 ^ 3)
    rw [hP]
    linear_combination -(m0 * r ^ 4 * (a 0 * b 0) * S * a 2 * σ2 * K.y2 ^ 3) * (σ0 * σ0 * A0 + s0)
  have e3 : m0 * r * S * -(a 0 * b 0 * a 3) * σ3 * r ^ 3 * K.y3 ^ 3 = m0 * r ^ 4 * (a 0 * b 0) * (K.BOO (a 0 * σ0 * (a 2 * σ2)) (a 0 * σ0 * (a 3 * σ3))).2.2 := by
    show _ = m0 * r ^ 4 * (a 0 * b 0) * -(K.SaOO (a 0 * σ0 * (a 2 * σ2)) (a 0 * σ0 * (a 3 * σ3)) * (a 0 * σ0 * (a 3 * σ3)) * K.y3 ^ 3)
    rw [hP]
    linear_combination (m0 * r ^ 4 * (a 0 * b 0) * S * a 3 * σ3 * K.y3 ^ 3) * (σ0 * σ0 * A0 + s0)
  -- numbers of `C`
  have tC : 2 * σ0 * (0 * K.p - -(m0 * r * S * b 0) * K.q) + -(2 * m0 * b 0 * (σ0 * r * K.q) * a 2) * σ2 * (K.m * K.y2) +
      -(2 * m0 * b 0 * (σ0 * r * K.q) * a 3) * σ3 * (K.n * K.y3) = 0 := by rw [hSd]; ring
  have f0 : σ0 * r ^ 3 * (0 * K.cr - -(m0 * r * S * b 0) * K.ci) = m0 * r ^ 4 * (a 0 * b 0) * (K.COO (a 0 * σ0 * (a 2 * σ2)) (a 0 * σ0 * (a 3 * σ3))).1 := by
    show _ = m0 * r ^ 4 * (a 0 * b 0) * (K.SaOO (a 0 * σ0 * (a 2 * σ2)) (a 0 * σ0 * (a 3 * σ3)) * K.ci)
    rw [hP]
    linear_combination -(m0 * r ^ 4 * b 0 * σ0 * S * K.ci) * A0
  have f2 : -(2 * m0 * b 0 * (σ0 * r * K.q) * a 2) * σ2 * r ^ 3 * K.y2 ^ 3 = m0 * r ^ 4 * (a 0 * b 0) * (K.COO (a 0 * σ0 * (a 2 * σ2)) (a 0 * σ0 * (a 3 * σ3))).2.1 := by
    show _ = m0 * r ^ 4 * (a 0 * b 0) * -(2 * K.q * (a 0 * σ0 * (a 2 * σ2)) * K.y2 ^ 3)
    linear_combination (2 * m0 * r ^ 4 * b 0 * σ0 * K.q * a 2 * σ2 * K.y2 ^ 3) * A0
  have f3 : -(2 * m0 * b 0 * (σ0 * r * K.q) * a 3) * σ3 * r ^ 3 * K.y3 ^ 3 = m0 * r ^ 4 * (a 0 * b 0) * (K.COO (a 0 * σ0 * (a 2 * σ2)) (a 0 * σ0 * (a 3 * σ3))).2.2 := by
    show _ = m0 * r ^ 4 * (a 0 * b 0) * -(2 * K.q * (a 0 * σ0 * (a 3 * σ3)) * K.y3 ^ 3)
    linear_combination (2 * m0 * r ^ 4 * b 0 * σ0 * K.q * a 3 * σ3 * K.y3 ^ 3) * A0
  have vB := val_HH h hD hrc hR sB sB tB z1 w1 e0 e2 e3 e0 e2 e3
  have vC := val_HH h hD hrc hR sC sC tC z2 w2 f0 f2 f3 f0 f2 f3
  have vBC := val_HH h hD hrc hR sC sB tB z2 w2 f0 f2 f3 e0 e2 e3
  have hk : m0 * r ^ 4 * (a 0 * b 0) ≠ 0 := mul_ne_zero (by positivity) (mul_ne_zero (pm_ne (ha 0)) (pm_ne (hb 0)))
  obtain ⟨u1, u2⟩ := two_eq h hD hk hk rfl vB vC vBC e e'
  exact ⟨u1, by rw [HH_symm]; exact u2⟩

end KSB

#print axioms KSB.ee_frame
#print axioms KSB.anti_frame
#print axioms KSB.mx_frame
#print axioms KSB.oo_frame
