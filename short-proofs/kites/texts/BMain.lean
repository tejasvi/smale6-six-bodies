import B4c

set_option autoImplicit false

/-!
# BMain.lean: from the full proof's hypotheses to `KT`, one theorem for each class

* `mx_main` (input 37, `NormMx`), `oo_main` (input 38, `NormOO`), `anti_main` (input 39, the hypotheses of `PK4A3NPCX` with `HSol`), `ee_main` (input 36, `ResEE`, both signs of `Im Z0`).
Each gives a kite `K : KT` with the full proof's masses, the signs `s2, s3`, the T1 relation of the class, and (if `D3 /= 0`) the equations of the form `HH`.
Input 34: `degKiteCoreN_of` in BF.lean.
-/

namespace KSB

open KS KSM

theorem sgn_mul' {x y : ℝ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) : x * y = 1 ∨ x * y = -1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num

/-- the kite of a core with `Im Z0 > 0` -/
theorem link {mv : Fin 4 → ℝ} {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ} (hK : KiteCore mv Z) (hH : HoldC mv P) (hN : NonRealKite Z W P)
    (hk : ComplexKiteSym (mv 0) (mv 2) (mv 3) Z W P) (h0 : 0 < (Z 0).im) :
    ∃ (K : KT) (c c' q : ℝ), K.m = mv 2 / mv 0 ∧ K.n = mv 3 / mv 0 ∧ mv = mvF K (mv 0) ∧ Frame K.toKD (mv 0) c c' q Z W P := by
  have hmv := mv_eq hK.1
  have hH' := hH
  rw [hmv] at hH'
  obtain ⟨k, c, c', q, km, kn, hF⟩ := kd_of_core hk hH' hN hK.2.2.2.1 hK.2.2.2.2.2.1 h0
  obtain ⟨K, rfl⟩ := kt_of_kd k
  exact ⟨K, c, c', q, km, kn, hmv.trans (mass_eq hk.hm0.ne' km kn), hF⟩

/-- **input 37** -/
theorem mx_main {mv : Fin 4 → ℝ} {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ} {y : Fin 4 → ℂ} {al be : Fin 4 → ℝ} {mu : ℝ} (h : NormMx mv Z W P y al be mu) :
    ∃ (K : KT) (s2 s3 : ℝ), K.m = mv 2 ∧ K.n = mv 3 ∧ K.n < K.m ∧ (s2 = 1 ∨ s2 = -1) ∧ (s3 = 1 ∨ s3 = -1) ∧ K.Mx ∧
      (K.toKD.D3 ≠ 0 → K.HH (K.BMx s2 s3) (K.BMx s2 s3) = K.HH (K.CMx s2 s3) (K.CMx s2 s3) ∧ K.HH (K.BMx s2 s3) (K.CMx s2 s3) = 0) := by
  obtain ⟨-, m0, -, -, hmn, h0, hK, hH, hN, hk, hT, hB, -, hD⟩ := h
  rw [← m0] at hk
  obtain ⟨K, c, c', q, km, kn, hmv, hF⟩ := link hK hH hN hk h0
  obtain ⟨hy, hy1, hy2, hy3, hal, hbe, -⟩ := hT
  obtain ⟨r, σ0, σ2, σ3, hr0, hrc, hR⟩ := roots hF hy hy1
  have km' : K.m = mv 2 := by rw [km, m0, div_one]
  have kn' : K.n = mv 3 := by rw [kn, m0, div_one]
  have e2 : mv 2 = mv 0 * K.m := by rw [km', m0, one_mul]
  have e3 : mv 3 = mv 0 * K.n := by rw [kn', m0, one_mul]
  obtain ⟨⟨h01, g01, hrel⟩, hcurve⟩ := hB
  rw [e2, e3] at hrel hcurve
  have hMx : K.Mx := mx_rel hF hcurve
  refine ⟨K, al 0 * σ0 * (al 2 * σ2), al 0 * σ0 * (al 3 * σ3), km', kn', by rw [km', kn']; exact hmn, sgn_mul' (sgn_mul' (hal 0) hR.h0s) (sgn_mul' (hal 2) hR.h2s),
    sgn_mul' (sgn_mul' (hal 0) hR.h0s) (sgn_mul' (hal 3) hR.h3s), hMx, fun hD3 => ?_⟩
  have hD' : K42HData (mvF K (mv 0)) Z W P (k42BpB1 (mvF K (mv 0)) Z y al be) (k42CpB1 (mvF K (mv 0)) Z y al be) := by rw [← hmv]; exact hD
  exact mx_frame hF hD3 hr0 hrc hR (hal 0) (hbe 0) (hbe 2) h01 g01 hrel hMx hD'

/-- **input 38** -/
theorem oo_main {mv : Fin 4 → ℝ} {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ} {y : Fin 4 → ℂ} {al be : Fin 4 → ℝ} {mu : ℝ} (h : NormOO mv Z W P y al be mu) :
    ∃ (K : KT) (s2 s3 : ℝ), K.m = mv 2 ∧ K.n = mv 3 ∧ (s2 = 1 ∨ s2 = -1) ∧ (s3 = 1 ∨ s3 = -1) ∧ K.OO ∧
      (K.toKD.D3 ≠ 0 → K.HH (K.BOO s2 s3) (K.BOO s2 s3) = K.HH (K.COO s2 s3) (K.COO s2 s3) ∧ K.HH (K.BOO s2 s3) (K.COO s2 s3) = 0) := by
  obtain ⟨-, m0, -, -, h0, hK, hH, hN, hk, hT, hB, ⟨g2, g3⟩, hD⟩ := h
  rw [← m0] at hk
  obtain ⟨K, c, c', q, km, kn, hmv, hF⟩ := link hK hH hN hk h0
  obtain ⟨hy, hy1, hy2, hy3, hal, hbe, -⟩ := hT
  obtain ⟨r, σ0, σ2, σ3, hr0, hrc, hR⟩ := roots hF hy hy1
  have km' : K.m = mv 2 := by rw [km, m0, div_one]
  have kn' : K.n = mv 3 := by rw [kn, m0, div_one]
  have e2 : mv 2 = mv 0 * K.m := by rw [km', m0, one_mul]
  have e3 : mv 3 = mv 0 * K.n := by rw [kn', m0, one_mul]
  obtain ⟨h01, g01, hrel, -⟩ := hB
  rw [e2, e3] at hrel
  have hOO : K.OO := oo_rel hF.hm0 hr0 hR hal hbe hrel g2 g3
  refine ⟨K, al 0 * σ0 * (al 2 * σ2), al 0 * σ0 * (al 3 * σ3), km', kn', sgn_mul' (sgn_mul' (hal 0) hR.h0s) (sgn_mul' (hal 2) hR.h2s),
    sgn_mul' (sgn_mul' (hal 0) hR.h0s) (sgn_mul' (hal 3) hR.h3s), hOO, fun hD3 => ?_⟩
  have hD' : K42HData (mvF K (mv 0)) Z W P (k42BpOO (mvF K (mv 0)) Z y al be) (k42CpOO (mvF K (mv 0)) Z y al be) := by rw [← hmv]; exact hD
  exact oo_frame hF hD3 hr0 hrc hR hal hbe h01 g01 g2 g3 hOO hD'

/-- **input 39**: the hypotheses of the full proof's `PK4A3NPCX` (`mu = 1`, `HSol`). `s2 = be0 s0 al2 s2'`, with `y0.re, y2, y3 > 0`, `al0 = be0 = 1` these are `al 2`, `al 3`. -/
theorem anti_main {mv : Fin 4 → ℝ} {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ} {y : Fin 4 → ℂ} {al be : Fin 4 → ℝ} (h0 : 0 < (Z 0).im)
    (hK : KiteCore mv Z) (hH : HoldC mv P) (hN : NonRealKite Z W P) (hk : ComplexKiteSym (mv 0) (mv 2) (mv 3) Z W P)
    (hT : KiteT1Core mv Z y al be 1) (hB : ResOO mv Z y al be) (hy2p : 0 < (y 2).re) (hy3p : 0 < (y 3).re) (hy0p : 0 < (y 0).re) (hb0 : be 0 = 1)
    (hS : HSol mv Z W P y al be) :
    ∃ K : KT, K.m = mv 2 / mv 0 ∧ K.n = mv 3 / mv 0 ∧ (al 2 = 1 ∨ al 2 = -1) ∧ (al 3 = 1 ∨ al 3 = -1) ∧ K.Anti (al 2) (al 3) ∧
      (K.toKD.D3 ≠ 0 → K.HH (K.bAnti (al 2) (al 3)) (K.bAnti (al 2) (al 3)) = 0) := by
  obtain ⟨K, c, c', q, km, kn, hmv, hF⟩ := link hK hH hN hk h0
  obtain ⟨hy, hy1, hy2, hy3, hal, hbe, hPs⟩ := hT
  obtain ⟨r, σ0, σ2, σ3, hr0, hrc, hR⟩ := roots hF hy hy1
  obtain ⟨h01, g01, -, -⟩ := hB
  obtain ⟨y0r, -, y2r, y3r⟩ := re_im_y hR
  have pos : ∀ {σ x : ℝ}, (σ = 1 ∨ σ = -1) → 0 < x → 0 < σ * r * x → σ = 1 := by
    intro σ x hσ hx h1
    rcases hσ with h2 | h2
    · exact h2
    · rw [h2] at h1; have := mul_pos hr0 hx; linarith
  have t0 : σ0 = 1 := pos hR.h0s K.hp (by rw [← y0r]; exact hy0p)
  have t2 : σ2 = 1 := pos hR.h2s K.hy2 (by rw [← y2r]; exact hy2p)
  have t3 : σ3 = 1 := pos hR.h3s K.hy3 (by rw [← y3r]; exact hy3p)
  have hAn := anti_rel hF.hm0 hr0 hR (hbe 0) h01 g01 (by rw [hmv] at hPs; exact hPs)
  have e2 : be 0 * σ0 * (al 2 * σ2) = al 2 := by rw [hb0, t0, t2]; ring
  have e3 : be 0 * σ0 * (al 3 * σ3) = al 3 := by rw [hb0, t0, t3]; ring
  refine ⟨K, km, kn, hal 2, hal 3, by rw [e2, e3] at hAn; exact hAn, fun hD3 => ?_⟩
  obtain ⟨dz, dw, -, hZ, hW, hs⟩ := hS
  rw [← mv_eq hK.1, hmv] at hZ hW
  rw [hmv] at hs
  have h1 := anti_frame hF hD3 hr0 hrc hR (hal 0) h01 hAn hZ hW hs
  rw [e2, e3] at h1
  exact h1

/-! ### class EE, both signs of `Im Z0` -/

/-- **input 36**, the kite of a core of the class EE. `rows = 0`, `rows W = b0E`, `sum b0E dz = 0` is the solution in the full proof's `ExtraEq`. -/
theorem ee_main {mv : Fin 4 → ℝ} {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ} {y : Fin 4 → ℂ} {al be : Fin 4 → ℝ} {mu : ℝ}
    (hK : KiteCore mv Z) (hH : HoldC mv P) (hN : NonRealKite Z W P) (hk : ComplexKiteSym (mv 0) (mv 2) (mv 3) Z W P)
    (hT : KiteT1Core mv Z y al be mu) (hB : ResEE mv Z y al be) :
    ∃ (K : KT) (s2 s3 : ℝ), K.m = mv 2 / mv 0 ∧ K.n = mv 3 / mv 0 ∧ (s2 = 1 ∨ s2 = -1) ∧ (s3 = 1 ∨ s3 = -1) ∧ K.EE s2 s3 ∧
      (Pat K s2 s3 → 0 ≤ K.Abr s2 s3 → EEReg1 mv Z W y al) ∧
      (K.toKD.D3 ≠ 0 → ∀ dz dw : Fin 4 → ℂ, (∀ i, K4LinRowZ ![mv 0, mv 0, mv 2, mv 3] Z W P dz dw i = 0) →
        (∀ i, K4LinRowW ![mv 0, mv 0, mv 2, mv 3] Z W P dz dw i = b0E mv Z y al i) →
        b0E mv Z y al 0 * dz 0 + b0E mv Z y al 1 * dz 1 + b0E mv Z y al 2 * dz 2 + b0E mv Z y al 3 * dz 3 = 0 → K.HH (K.bEE s2 s3) (K.bEE s2 s3) = 0) := by
  have hmv := mv_eq hK.1
  have hH' := hH
  rw [hmv] at hH'
  obtain ⟨σ, k, c, c', q, hs, km, kn, hF⟩ := kd_of_core' hk hH' hN hK.2.2.2.1 hK.2.2.2.2.2.1
  obtain ⟨K, rfl⟩ := kt_of_kd k
  have hme : mv = mvF K (mv 0) := hmv.trans (mass_eq hk.hm0.ne' km kn)
  have hms : ∀ i, mvF K (mv 0) (σ i) = mvF K (mv 0) i := by
    rcases hs with ⟨-, h1⟩ | ⟨-, h1⟩
    · intro i; rw [h1]; rfl
    · intro i; rw [h1]; exact mass_s01 _ _ _ i
  obtain ⟨hy, hy1, hy2, hy3, hal, hbe, -⟩ := hT
  obtain ⟨h01, -, hP, -, -, -⟩ := hB
  -- `al o s = al`
  have has : ∀ i, al (σ i) = al i := by
    rcases hs with ⟨-, h1⟩ | ⟨-, h1⟩
    · intro i; rw [h1]; rfl
    · rw [h1]; apply four
      · rw [s01_0]; exact h01.symm
      · rw [s01_1]; exact h01
      · rw [s01_2]
      · rw [s01_3]
  have hys : y (σ 1) = starRingEnd ℂ (y (σ 0)) := by
    rcases hs with ⟨-, h1⟩ | ⟨-, h1⟩
    · rw [h1]; exact hy1
    · rw [h1, s01_0, s01_1, hy1, Complex.conj_conj]
  obtain ⟨r, σ0, σ2, σ3, hr0, hrc, hR⟩ := roots hF (fun i => hy (σ i)) hys
  have hPs : PsumK (mvF K (mv 0)) al (fun i => y (σ i)) = 0 := by
    rw [hme] at hP
    rcases hs with ⟨-, h1⟩ | ⟨-, h1⟩
    · rw [h1]; exact hP
    · have h2 : PsumK (mvF K (mv 0)) al (fun i => y (σ i)) = PsumK (mvF K (mv 0)) al y := by
        rw [h1]
        show ((mv 0 * al 0 : ℝ) : ℂ) * y (Equiv.swap 0 1 0) + ((mv 0 * al 1 : ℝ) : ℂ) * y (Equiv.swap 0 1 1) + ((mv 0 * K.m * al 2 : ℝ) : ℂ) * y (Equiv.swap 0 1 2) +
            ((mv 0 * K.n * al 3 : ℝ) : ℂ) * y (Equiv.swap 0 1 3) =
          ((mv 0 * al 0 : ℝ) : ℂ) * y 0 + ((mv 0 * al 1 : ℝ) : ℂ) * y 1 + ((mv 0 * K.m * al 2 : ℝ) : ℂ) * y 2 + ((mv 0 * K.n * al 3 : ℝ) : ℂ) * y 3
        rw [s01_0, s01_1, s01_2, s01_3, h01]; ring
      rw [h2]; exact hP
  have hEE := ee_rel hF.hm0 hr0 hR (hal 0) h01 hPs
  refine ⟨K, al 0 * σ0 * (al 2 * σ2), al 0 * σ0 * (al 3 * σ3), km, kn, sgn_mul' (sgn_mul' (hal 0) hR.h0s) (sgn_mul' (hal 2) hR.h2s),
    sgn_mul' (sgn_mul' (hal 0) hR.h0s) (sgn_mul' (hal 3) hR.h3s), hEE, ?_, ?_⟩
  · intro hPat hA
    have h2 := reg_frame hF hr0 hrc hR (hal 0) hA (Cbr_neg K hEE hPat)
    change EEReg1 (mvF K (mv 0)) _ _ _ _ at h2
    rw [← hme] at h2
    rcases hs with ⟨-, h1⟩ | ⟨-, h1⟩
    · rw [h1] at h2; exact h2
    · rw [h1] at h2
      unfold EEReg1 at h2 ⊢
      simp only [s01_0, s01_2, s01_3] at h2
      have e1 : (W 1 * y 1).re = (W 0 * y 0).re := by
        rw [hk.hW1, hy1, ← map_mul, Complex.conj_re]
      have e2 : (y 1 / Z 1).re = (y 0 / Z 0).re := by
        rw [hk.hZ1, hy1, ← map_div₀, Complex.conj_re]
      rw [e1, e2] at h2
      exact h2
  · intro hD3 dz dw hZ hW hS
    rw [← hmv, hme] at hZ hW
    rw [hme] at hS
    have hZ' : ∀ i, K4LinRowZ (mvF K (mv 0)) (fun i => Z (σ i)) (fun i => W (σ i)) (fun i j => P (σ i) (σ j)) (fun i => dz (σ i)) (fun i => dw (σ i)) i = 0 := by
      intro i; rw [linZ_perm Z W P dz dw σ hms]; exact hZ _
    have hb : ∀ i, b0E (mvF K (mv 0)) Z y al (σ i) = b0E (mvF K (mv 0)) (fun i => Z (σ i)) (fun i => y (σ i)) al i := by
      intro i
      show ((mvF K (mv 0) (σ i) * al (σ i) : ℝ) : ℂ) * (y (σ i) / Z (σ i)) = ((mvF K (mv 0) i * al i : ℝ) : ℂ) * (y (σ i) / Z (σ i))
      rw [hms, has]
    have hW' : ∀ i, K4LinRowW (mvF K (mv 0)) (fun i => Z (σ i)) (fun i => W (σ i)) (fun i j => P (σ i) (σ j)) (fun i => dz (σ i)) (fun i => dw (σ i)) i =
        b0E (mvF K (mv 0)) (fun i => Z (σ i)) (fun i => y (σ i)) al i := by
      intro i; rw [linW_perm Z W P dz dw σ hms, hW, hb]
    refine ee_frame hF hD3 hr0 hrc hR (hal 0) h01 hEE hZ' hW' ?_
    rw [← hb, ← hb, ← hb, ← hb]
    rcases hs with ⟨-, h1⟩ | ⟨-, h1⟩
    · rw [h1]; exact hS
    · rw [h1]; simp only [s01_0, s01_1, s01_2, s01_3]; linear_combination hS

end KSB

#print axioms KSB.mx_main
#print axioms KSB.oo_main
#print axioms KSB.anti_main
#print axioms KSB.ee_main
