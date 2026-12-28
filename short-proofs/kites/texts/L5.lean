import L4

set_option autoImplicit false

/-!
# L5.lean: injectivity and the value of the form, on a framed core

* `lin_inj`: `D3 /= 0` and homogeneous rows give `dz = t Z`, `dw = -t W`.
* `form_value`: `(sum b'_k dz_k) D3 = cst k m0 c c' * H (f, f')`, `f_j = M beta_j - sum m_l beta_l`, `cst > 0`.
-/

namespace KSB

open KS KSM

variable {k : KD} {m0 c c' s : ℝ} {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ}

theorem z2_eq (k : KD) : k.z2 = (2 + k.m + k.n) * k.x2 + k.z0 := by unfold KD.z2 KD.z0; ring
theorem z3_eq (k : KD) : k.z3 = (2 + k.m + k.n) * k.x3 + k.z0 := by unfold KD.z3 KD.z0; ring
theorem w2_eq (k : KD) : k.w2 = (2 + k.m + k.n) * k.W2 + k.w0 := by unfold KD.w2 KD.w0; ring
theorem w3_eq (k : KD) : k.w3 = (2 + k.m + k.n) * k.W3 + k.w0 := by unfold KD.w3 KD.w0; ring

/-- conjugate symmetric homogeneous solutions -/
theorem homog_sym (h : Frame k m0 c c' s Z W P) (hD : k.D3 ≠ 0) {dz dw : Fin 4 → ℂ}
    (sz : dz 1 = starRingEnd ℂ (dz 0) ∧ (dz 2).im = 0 ∧ (dz 3).im = 0) (sw : dw 1 = starRingEnd ℂ (dw 0) ∧ (dw 2).im = 0 ∧ (dw 3).im = 0)
    (hZ : ∀ i, K4LinRowZ ![m0, m0, m0 * k.m, m0 * k.n] Z W P dz dw i = 0) (hW : ∀ i, K4LinRowW ![m0, m0, m0 * k.m, m0 * k.n] Z W P dz dw i = 0) :
    ∃ t : ℝ, ∀ i, dz i = (t : ℂ) * Z i ∧ dw i = -(t : ℂ) * W i := by
  have hM := M_pos k
  have hcM : c * (2 + k.m + k.n) ≠ 0 := mul_ne_zero h.hc.ne' hM.ne'
  have hcM' : c' * (2 + k.m + k.n) ≠ 0 := mul_ne_zero h.hc'.ne hM.ne'
  obtain ⟨d0, q, d2, d3, hdz⟩ := exists_halfD hcM sz.1 sz.2.1 sz.2.2
  obtain ⟨d0', q', d2', d3', hdw⟩ := exists_halfD hcM' sw.1 sw.2.1 sw.2.2
  have hB3 := k.Bne_of_D3 hD
  have hx := isX_XV hB3 (d0 - d2) (d0 - d3) q (d0' - d2') (d0' - d3') q'
  obtain ⟨hS, hS', hr⟩ := rows_of_main h hdz hdw hx hZ (br := 0) (bi := 0) (b2 := 0) (b3 := 0) (by rw [hW]; simp) (by rw [hW]; simp) (by rw [hW]; simp)
  simp only [mul_zero, add_zero, sub_zero, zero_div] at hS' hr
  obtain ⟨e1, e2, e3, e4, e5⟩ := KD.homog hD hx hr
  have hz0 : k.z0 = -(k.m * k.x2 + k.n * k.x3) := rfl
  have hw0 : k.w0 = -(k.m * k.W2 + k.n * k.W3) := rfl
  have eM : (k.M : ℂ) = 2 + k.m + k.n := by unfold KD.M; push_cast; ring
  have f0 : (2 + k.m + k.n) * d0 = k.z0 * q := by rw [hz0]; linear_combination hS + k.m * e2 + k.n * e3
  have f2 : (2 + k.m + k.n) * d2 = k.z2 * q := by rw [z2_eq]; linear_combination f0 - (2 + k.m + k.n) * e2
  have f3 : (2 + k.m + k.n) * d3 = k.z3 * q := by rw [z3_eq]; linear_combination f0 - (2 + k.m + k.n) * e3
  have g0 : (2 + k.m + k.n) * d0' = -k.w0 * q := by rw [hw0]; linear_combination hS' + k.m * e4 + k.n * e5
  have g2 : (2 + k.m + k.n) * d2' = -k.w2 * q := by rw [w2_eq]; linear_combination g0 - (2 + k.m + k.n) * e4
  have g3 : (2 + k.m + k.n) * d3' = -k.w3 * q := by rw [w3_eq]; linear_combination g0 - (2 + k.m + k.n) * e5
  have f0C : (2 + k.m + k.n : ℂ) * d0 = k.z0 * q := by exact_mod_cast f0
  have f2C : (2 + k.m + k.n : ℂ) * d2 = k.z2 * q := by exact_mod_cast f2
  have f3C : (2 + k.m + k.n : ℂ) * d3 = k.z3 * q := by exact_mod_cast f3
  have g0C : (2 + k.m + k.n : ℂ) * d0' = -k.w0 * q := by exact_mod_cast g0
  have g2C : (2 + k.m + k.n : ℂ) * d2' = -k.w2 * q := by exact_mod_cast g2
  have g3C : (2 + k.m + k.n : ℂ) * d3' = -k.w3 * q := by exact_mod_cast g3
  have e1C : (q' : ℂ) = -(q : ℂ) := by rw [e1]; push_cast; ring
  refine ⟨q, ?_⟩
  apply four
  · rw [hdz.h0, h.hZ0, hdw.h0, h.hW0, eM, e1C]; push_cast
    exact ⟨by linear_combination (c : ℂ) * f0C, by linear_combination (c' : ℂ) * g0C⟩
  · rw [hdz.h1, h.hZ1, hdw.h1, h.hW1, eM, e1C]; push_cast
    exact ⟨by linear_combination (c : ℂ) * f0C, by linear_combination (c' : ℂ) * g0C⟩
  · rw [hdz.h2, h.hZ2, hdw.h2, h.hW2]; push_cast
    exact ⟨by linear_combination (c : ℂ) * f2C, by linear_combination (c' : ℂ) * g2C⟩
  · rw [hdz.h3, h.hZ3, hdw.h3, h.hW3]; push_cast
    exact ⟨by linear_combination (c : ℂ) * f3C, by linear_combination (c' : ℂ) * g3C⟩

/-- **injectivity up to the scaling** -/
theorem lin_inj (h : Frame k m0 c c' s Z W P) (hD : k.D3 ≠ 0) {dz dw : Fin 4 → ℂ}
    (hZ : ∀ i, K4LinRowZ ![m0, m0, m0 * k.m, m0 * k.n] Z W P dz dw i = 0) (hW : ∀ i, K4LinRowW ![m0, m0, m0 * k.m, m0 * k.n] Z W P dz dw i = 0) :
    ∃ t : ℂ, ∀ i, dz i = t * Z i ∧ dw i = -t * W i := by
  obtain ⟨dz1, dw1, dz2, dw2, e, e', s1, s2, s3, s4, r1, r2, r3, r4⟩ := split h (b := fun _ => 0) (by intro i; simp) hZ hW
  obtain ⟨t1, h1⟩ := homog_sym h hD s1 s2 r1 r2
  obtain ⟨t2, h2⟩ := homog_sym h hD s3 s4 r3 r4
  refine ⟨t1 + Complex.I * t2, fun i => ⟨?_, ?_⟩⟩
  · rw [e, (h1 i).1, (h2 i).1]; ring
  · rw [e', (h1 i).2, (h2 i).2]; ring

/-- a conjugate symmetric forcing `b_k = m_k beta_k`, `beta = (br + i bi, br - i bi, b2, b3)` -/
structure SV (k : KD) (m0 br bi b2 b3 : ℝ) (b : Fin 4 → ℂ) : Prop where
  h0 : b 0 = (m0 : ℂ) * ((br : ℂ) + (bi : ℂ) * Complex.I)
  h1 : b 1 = (m0 : ℂ) * ((br : ℂ) - (bi : ℂ) * Complex.I)
  h2 : b 2 = ((m0 * k.m * b2 : ℝ) : ℂ)
  h3 : b 3 = ((m0 * k.n * b3 : ℝ) : ℂ)

/-- the constant of the form: positive -/
noncomputable def cst (k : KD) (m0 c c' : ℝ) : ℝ := -(m0 * c) / (6 * k.M * c' * ((k.x2 - k.W2) / k.B2) ^ 2)

theorem cst_pos (h : Frame k m0 c c' s Z W P) (hD : k.D3 ≠ 0) : 0 < cst k m0 c c' := by
  have hM : 0 < k.M := M_pos k
  have hB2 : k.B2 ≠ 0 := fun h2 => k.Bne_of_D3 hD (k.B3_of_B2 h2)
  have hk : 0 < ((k.x2 - k.W2) / k.B2) ^ 2 := by
    have := div_ne_zero k.d2_ne hB2
    positivity
  unfold cst
  apply div_pos_of_neg_of_neg
  · have := mul_pos h.hm0 h.hc; linarith
  · have h1 : 6 * k.M * c' < 0 := mul_neg_of_pos_of_neg (by linarith) h.hc'
    exact mul_neg_of_neg_of_pos h1 hk

theorem form_real (hD : k.D3 ≠ 0) (hc' : c' ≠ 0) {x : KD.Vec} {d0 q d2 d3 a' b' q' F2 F3 F0 : ℝ} (hx : k.IsX x (d0 - d2) (d0 - d3) q a' b' q')
    (hr : k.Rows x (F2 / (c' * k.M)) (F3 / (c' * k.M)) F0) (hS : 2 * d0 + k.m * d2 + k.n * d3 = 0) {gr gi g2 g3 : ℝ}
    (tor : 2 * (gr * k.z0 - gi * k.M) + k.m * (g2 * k.z2) + k.n * (g3 * k.z3) = 0) :
    m0 * c * k.M * (2 * (gr * d0 - gi * q) + k.m * g2 * d2 + k.n * g3 * d3) * k.D3 =
      cst k m0 c c' * k.H F2 F3 (k.M * g2 - (2 * gr + k.m * g2 + k.n * g3)) (k.M * g3 - (2 * gr + k.m * g2 + k.n * g3)) := by
  have hM : k.M ≠ 0 := (M_pos k).ne'
  have hB3 := k.Bne_of_D3 hD
  have hB2 : k.B2 ≠ 0 := fun h2 => hB3 (k.B3_of_B2 h2)
  have hd2 := k.d2_ne
  have hd3 := k.d3_ne
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = 2 * gr + k.m * g2 + k.n * g3 := ⟨_, rfl⟩
  obtain ⟨G2, hG2⟩ : ∃ G, G = k.M * g2 - σ := ⟨_, rfl⟩
  obtain ⟨G3, hG3⟩ : ∃ G, G = k.M * g3 - σ := ⟨_, rfl⟩
  have eM : k.M = 2 + k.m + k.n := rfl
  have hz0 : k.z0 = -(k.m * k.x2 + k.n * k.x3) := rfl
  have e1 : k.M * (2 * (gr * d0 - gi * q) + k.m * g2 * d2 + k.n * g3 * d3) = -(k.m * G2 * (d0 - d2 + k.x2 * q) + k.n * G3 * (d0 - d3 + k.x3 * q)) := by
    rw [z2_eq, z3_eq, hz0, eM] at tor
    rw [hG2, hG3, hσ, eM]
    linear_combination (2 * gr + k.m * g2 + k.n * g3) * hS + q * tor
  have mi := KD.main_identity hB3 hx hr (G2 / (k.x2 - k.W2)) (G3 / (k.x3 - k.W3))
  -- one ratio for the two bodies
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (k.x2 - k.W2) / k.B2 := ⟨_, rfl⟩
  have hκ0 : κ ≠ 0 := by rw [hκ]; exact div_ne_zero hd2 hB2
  have hx2 : k.x2 - k.W2 = κ * k.B2 := by rw [hκ]; field_simp
  have hx3 : k.x3 - k.W3 = κ * k.B3 := by
    have e2 : (k.x2 - k.W2) * k.B3 = (k.x3 - k.W3) * k.B2 := by
      have h1 := k.XB
      have h2 := k.YB
      unfold KD.X2 KD.X3 at h1
      unfold KD.Y2 KD.Y3 at h2
      linear_combination h1 - h2
    rw [hκ]; field_simp; linear_combination -e2
  have e3 : k.D3 * (k.m * G2 * (d0 - d2 + k.x2 * q) + k.n * G3 * (d0 - d3 + k.x3 * q)) = 1 / (6 * c' * k.M * κ ^ 2) * k.H F2 F3 G2 G3 := by
    have e4 : k.m * (k.x2 - k.W2) * (G2 / (k.x2 - k.W2)) = k.m * G2 := by field_simp
    have e5 : k.n * (k.x3 - k.W3) * (G3 / (k.x3 - k.W3)) = k.n * G3 := by field_simp
    rw [e4, e5, hx2, hx3] at mi
    have e6 : k.D3 * (k.m * G2 * (d0 - d2 + k.x2 * q) + k.n * G3 * (d0 - d3 + k.x3 * q)) =
        1 / 3 * (k.D3 * (3 * (k.m * G2 * (d0 - d2 + k.x2 * q) + k.n * G3 * (d0 - d3 + k.x3 * q)))) := by ring
    rw [e6, mi]
    unfold KD.H
    field_simp
    ring
  rw [← hσ, ← hG2, ← hG3]
  unfold cst
  rw [← hκ]
  have e7 : -(m0 * c) / (6 * k.M * c' * κ ^ 2) = -(m0 * c) * (1 / (6 * c' * k.M * κ ^ 2)) := by ring
  rw [e7, mul_assoc (-(m0 * c)), ← e3]
  linear_combination (m0 * c * k.D3) * e1

/-- **the value of the form of the forcings** -/
theorem form_value (h : Frame k m0 c c' s Z W P) (hD : k.D3 ≠ 0) {dz dw b b' : Fin 4 → ℂ} {br bi b2 b3 gr gi g2 g3 : ℝ}
    (hb : SV k m0 br bi b2 b3 b) (hb' : SV k m0 gr gi g2 g3 b') (tor : b' 0 * Z 0 + b' 1 * Z 1 + b' 2 * Z 2 + b' 3 * Z 3 = 0)
    (hZ : ∀ i, K4LinRowZ ![m0, m0, m0 * k.m, m0 * k.n] Z W P dz dw i = 0) (hW : ∀ i, K4LinRowW ![m0, m0, m0 * k.m, m0 * k.n] Z W P dz dw i = b i) :
    (b' 0 * dz 0 + b' 1 * dz 1 + b' 2 * dz 2 + b' 3 * dz 3) * (k.D3 : ℂ) =
      ((cst k m0 c c' * k.H (k.M * b2 - (2 * br + k.m * b2 + k.n * b3)) (k.M * b3 - (2 * br + k.m * b2 + k.n * b3))
        (k.M * g2 - (2 * gr + k.m * g2 + k.n * g3)) (k.M * g3 - (2 * gr + k.m * g2 + k.n * g3)) : ℝ) : ℂ) := by
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hbs : ∀ i, starRingEnd ℂ (b (Equiv.swap 0 1 i)) = b i := by
    apply four
    · rw [s01_0, hb.h1, hb.h0]; simp only [map_mul, map_sub, Complex.conj_ofReal, Complex.conj_I]; ring
    · rw [s01_1, hb.h1, hb.h0]; simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I]; ring
    · rw [s01_2, hb.h2, Complex.conj_ofReal]
    · rw [s01_3, hb.h3, Complex.conj_ofReal]
  obtain ⟨dz1, dw1, dz2, dw2, e, -, s1, s2, s3, s4, r1, r2, r3, r4⟩ := split h hbs hZ hW
  obtain ⟨t, ht⟩ := homog_sym h hD s3 s4 r3 r4
  have hM := M_pos k
  have hcM : c * (2 + k.m + k.n) ≠ 0 := mul_ne_zero h.hc.ne' hM.ne'
  have hcM' : c' * (2 + k.m + k.n) ≠ 0 := mul_ne_zero h.hc'.ne hM.ne'
  obtain ⟨d0, q, d2, d3, hdz⟩ := exists_halfD hcM s1.1 s1.2.1 s1.2.2
  obtain ⟨d0', q', d2', d3', hdw⟩ := exists_halfD hcM' s2.1 s2.2.1 s2.2.2
  have hB3 := k.Bne_of_D3 hD
  have hx := isX_XV hB3 (d0 - d2) (d0 - d3) q (d0' - d2') (d0' - d3') q'
  obtain ⟨hS, -, hr⟩ := rows_of_main h hdz hdw hx r1 (br := br) (bi := bi) (b2 := b2) (b3 := b3) (by rw [r2, hb.h0]) (by rw [r2, hb.h2]) (by rw [r2, hb.h3])
  have eM : (k.M : ℂ) = 2 + k.m + k.n := by unfold KD.M; push_cast; ring
  have torR : 2 * (gr * k.z0 - gi * k.M) + k.m * (g2 * k.z2) + k.n * (g3 * k.z3) = 0 := by
    rw [hb'.h0, hb'.h1, hb'.h2, hb'.h3, h.hZ0, h.hZ1, h.hZ2, h.hZ3] at tor
    have h1 : ((m0 * c * (2 * (gr * k.z0 - gi * k.M) + k.m * (g2 * k.z2) + k.n * (g3 * k.z3)) : ℝ) : ℂ) = 0 := by
      push_cast at tor ⊢
      linear_combination tor - 2 * (m0 : ℂ) * c * gi * k.M * hI2
    have h2 := Complex.ofReal_eq_zero.mp h1
    exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero h.hm0.ne' h.hc.ne')
  have key := form_real (m0 := m0) (c := c) hD h.hc'.ne hx hr hS torR
  rw [← key, e, e, e, e, (ht 0).1, (ht 1).1, (ht 2).1, (ht 3).1]
  have h3 : b' 0 * dz1 0 + b' 1 * dz1 1 + b' 2 * dz1 2 + b' 3 * dz1 3 = ((m0 * c * k.M * (2 * (gr * d0 - gi * q) + k.m * g2 * d2 + k.n * g3 * d3) : ℝ) : ℂ) := by
    rw [hdz.h0, hdz.h1, hdz.h2, hdz.h3, hb'.h0, hb'.h1, hb'.h2, hb'.h3]
    push_cast
    rw [eM]
    linear_combination 2 * (m0 : ℂ) * c * (2 + k.m + k.n) * gi * q * hI2
  rw [Complex.ofReal_mul, ← h3]
  linear_combination (Complex.I * t * k.D3) * tor

end KSB

#print axioms KSB.lin_inj
#print axioms KSB.form_value
