import B1

set_option autoImplicit false

/-!
# B1c.lean: the sign of `Im Z0`

`kd_of_core'`: the same as `kd_of_core` without `0 < Im Z0`. If `Im Z0 < 0` the frame belongs to the core with the bodies 0 and 1 exchanged
(`s = Equiv.swap 0 1`: `Z o s`, `W o s`, `P (s i) (s j)`), otherwise `s = 1`. All hypotheses and the linear rows move with `s` (`core_perm`, `linZ_perm`, `linW_perm`).
-/

namespace KSB

open KS KSM

theorem core_perm {m : Fin 4 → ℝ} {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ} (s : Equiv.Perm (Fin 4)) (hm : ∀ i, m (s i) = m i)
    (hc : Complex4BodyCore m Z W P) : Complex4BodyCore m (fun i => Z (s i)) (fun i => W (s i)) (fun i j => P (s i) (s j)) where
  hm_pos := hc.hm_pos
  hp_sym i j := hc.hp_sym _ _
  hdist i j hij := hc.hdist _ _ (fun h => hij (s.injective h))
  hfz i := by
    have h := hc.hfz (s i)
    rw [← Equiv.sum_comp s] at h
    simpa only [hm, s.injective.eq_iff] using h
  hfw i := by
    have h := hc.hfw (s i)
    rw [← Equiv.sum_comp s] at h
    simpa only [hm, s.injective.eq_iff] using h

theorem linZ_perm {m : Fin 4 → ℝ} (Z W : Fin 4 → ℂ) (P : Fin 4 → Fin 4 → ℂ) (dz dw : Fin 4 → ℂ) (s : Equiv.Perm (Fin 4)) (hm : ∀ i, m (s i) = m i) (i : Fin 4) :
    K4LinRowZ m (fun i => Z (s i)) (fun i => W (s i)) (fun i j => P (s i) (s j)) (fun i => dz (s i)) (fun i => dw (s i)) i = K4LinRowZ m Z W P dz dw (s i) := by
  unfold K4LinRowZ
  rw [← Equiv.sum_comp s (fun j => if j = s i then (0 : ℂ) else _)]
  simp only [hm, s.injective.eq_iff]

theorem linW_perm {m : Fin 4 → ℝ} (Z W : Fin 4 → ℂ) (P : Fin 4 → Fin 4 → ℂ) (dz dw : Fin 4 → ℂ) (s : Equiv.Perm (Fin 4)) (hm : ∀ i, m (s i) = m i) (i : Fin 4) :
    K4LinRowW m (fun i => Z (s i)) (fun i => W (s i)) (fun i j => P (s i) (s j)) (fun i => dz (s i)) (fun i => dw (s i)) i = K4LinRowW m Z W P dz dw (s i) := by
  unfold K4LinRowW
  rw [← Equiv.sum_comp s (fun j => if j = s i then (0 : ℂ) else _)]
  simp only [hm, s.injective.eq_iff]

theorem s01_0 : (Equiv.swap (0 : Fin 4) 1) 0 = 1 := by decide
theorem s01_1 : (Equiv.swap (0 : Fin 4) 1) 1 = 0 := by decide
theorem s01_2 : (Equiv.swap (0 : Fin 4) 1) 2 = 2 := by decide
theorem s01_3 : (Equiv.swap (0 : Fin 4) 1) 3 = 3 := by decide

theorem mass_s01 (m0 m2 m3 : ℝ) (i : Fin 4) : (![m0, m0, m2, m3] : Fin 4 → ℝ) (Equiv.swap 0 1 i) = (![m0, m0, m2, m3] : Fin 4 → ℝ) i := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
  rcases hi with rfl | rfl | rfl | rfl
  · rw [s01_0]; rfl
  · rw [s01_1]; rfl
  · rw [s01_2]
  · rw [s01_3]

theorem swap_sym {m0 m2 m3 : ℝ} {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ} (hk : ComplexKiteSym m0 m2 m3 Z W P) :
    ComplexKiteSym m0 m2 m3 (fun i => Z (Equiv.swap 0 1 i)) (fun i => W (Equiv.swap 0 1 i)) (fun i j => P (Equiv.swap 0 1 i) (Equiv.swap 0 1 j)) where
  hm0 := hk.hm0
  hm2 := hk.hm2
  hm3 := hk.hm3
  hcore := core_perm _ (mass_s01 m0 m2 m3) hk.hcore
  hZ1 := by simp only [s01_0, s01_1]; rw [hk.hZ1, Complex.conj_conj]
  hZ0im := by simp only [s01_0]; rw [hk.hZ1, Complex.conj_im]; exact neg_ne_zero.mpr hk.hZ0im
  hZ2im := by simp only [s01_2]; exact hk.hZ2im
  hZ3im := by simp only [s01_3]; exact hk.hZ3im
  hW1 := by simp only [s01_0, s01_1]; rw [hk.hW1, Complex.conj_conj]
  hW2im := by simp only [s01_2]; exact hk.hW2im
  hW3im := by simp only [s01_3]; exact hk.hW3im
  hP12 := by simp only [s01_0, s01_1, s01_2]; rw [hk.hP12, Complex.conj_conj]
  hP13 := by simp only [s01_0, s01_1, s01_3]; rw [hk.hP13, Complex.conj_conj]

theorem swap_hold {m0 m2 m3 : ℝ} {P : Fin 4 → Fin 4 → ℂ} (hs : ∀ i j, P i j = P j i) (hH : HoldC ![m0, m0, m2, m3] P) :
    HoldC ![m0, m0, m2, m3] (fun i j => P (Equiv.swap 0 1 i) (Equiv.swap 0 1 j)) := by
  have h : k4CoreEnergy ![m0, m0, m2, m3] (fun i j => P (Equiv.swap 0 1 i) (Equiv.swap 0 1 j)) = k4CoreEnergy ![m0, m0, m2, m3] P := by
    unfold k4CoreEnergy
    simp only [s01_0, s01_1, s01_2, s01_3]
    change ((m0 * m0 : ℝ) : ℂ) * P 1 0 + ((m0 * m2 : ℝ) : ℂ) * P 1 2 + ((m0 * m3 : ℝ) : ℂ) * P 1 3 + ((m0 * m2 : ℝ) : ℂ) * P 0 2 + ((m0 * m3 : ℝ) : ℂ) * P 0 3 + ((m2 * m3 : ℝ) : ℂ) * P 2 3 =
      ((m0 * m0 : ℝ) : ℂ) * P 0 1 + ((m0 * m2 : ℝ) : ℂ) * P 0 2 + ((m0 * m3 : ℝ) : ℂ) * P 0 3 + ((m0 * m2 : ℝ) : ℂ) * P 1 2 + ((m0 * m3 : ℝ) : ℂ) * P 1 3 + ((m2 * m3 : ℝ) : ℂ) * P 2 3
    rw [hs 1 0]; ring
  unfold HoldC at hH ⊢
  rw [h]; exact hH

theorem swap_nonreal {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ} (hs : ∀ i j, P i j = P j i) (hN : NonRealKite Z W P) :
    NonRealKite (fun i => Z (Equiv.swap 0 1 i)) (fun i => W (Equiv.swap 0 1 i)) (fun i j => P (Equiv.swap 0 1 i) (Equiv.swap 0 1 j)) := by
  rintro ⟨⟨h01, h02, h03, h12, h13, h23⟩, c, hc⟩
  simp only [s01_0, s01_1, s01_2, s01_3] at h01 h02 h03 h12 h13 h23
  apply hN
  refine ⟨⟨by rw [hs]; exact h01, h12, h13, h02, h03, h23⟩, c, fun i => ?_⟩
  have h := hc (Equiv.swap 0 1 i)
  simp only [Equiv.swap_apply_self] at h
  exact h

/-- **B1 without the sign of `Im Z0`**: `s = 1` if `Im Z0 > 0`, `s = Equiv.swap 0 1` if `Im Z0 < 0`; the frame belongs to the core moved by `s`. -/
theorem kd_of_core' {m0 m2 m3 : ℝ} {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ}
    (hk : ComplexKiteSym m0 m2 m3 Z W P) (hH : HoldC ![m0, m0, m2, m3] P) (hN : NonRealKite Z W P)
    (h2 : 0 < (Z 2).re) (h3 : 0 < (Z 3).re) :
    ∃ (s : Equiv.Perm (Fin 4)) (k : KD) (c c' q : ℝ), ((0 < (Z 0).im ∧ s = 1) ∨ ((Z 0).im < 0 ∧ s = Equiv.swap 0 1)) ∧
      k.m = m2 / m0 ∧ k.n = m3 / m0 ∧ Frame k m0 c c' q (fun i => Z (s i)) (fun i => W (s i)) (fun i j => P (s i) (s j)) := by
  rcases lt_or_gt_of_ne hk.hZ0im with h0 | h0
  · have h0' : 0 < (Z (Equiv.swap 0 1 0)).im := by
      rw [s01_0, hk.hZ1, Complex.conj_im]; linarith
    obtain ⟨k, c, c', q, h⟩ := kd_of_core (swap_sym hk) (swap_hold hk.hcore.hp_sym hH) (swap_nonreal hk.hcore.hp_sym hN)
      (by simp only [s01_2]; exact h2) (by simp only [s01_3]; exact h3) h0'
    exact ⟨Equiv.swap 0 1, k, c, c', q, Or.inr ⟨h0, rfl⟩, h⟩
  · obtain ⟨k, c, c', q, h⟩ := kd_of_core hk hH hN h2 h3 h0
    exact ⟨1, k, c, c', q, Or.inl ⟨h0, rfl⟩, h⟩

end KSB

#print axioms KSB.kd_of_core'
