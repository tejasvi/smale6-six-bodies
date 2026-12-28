import L5

set_option autoImplicit false

/-!
# B4a.lean: input 34, `D3 /= 0` makes the linear rows of the full proof injective

* `inj_of_D3`: for the full proof's core `(mv, Z, W, P)` there is the `KD` of B1 with: `D3 /= 0`, `dz j0 = 0` and homogeneous rows give `dz = 0`, `dw = 0` (every gauge `j0`, both signs of `Im Z0`).
-/

namespace KSB

open KS KSM

theorem mv_eq {mv : Fin 4 → ℝ} (h : mv 0 = mv 1) : mv = ![mv 0, mv 0, mv 2, mv 3] := by
  funext i
  exact four (fun i => mv i = (![mv 0, mv 0, mv 2, mv 3] : Fin 4 → ℝ) i) rfl h.symm rfl rfl i

theorem mass_eq {k : KD} {m0 m2 m3 : ℝ} (hm0 : m0 ≠ 0) (km : k.m = m2 / m0) (kn : k.n = m3 / m0) :
    (![m0, m0, m2, m3] : Fin 4 → ℝ) = ![m0, m0, m0 * k.m, m0 * k.n] := by
  rw [km, kn, mul_div_cancel₀ m2 hm0, mul_div_cancel₀ m3 hm0]

theorem Z_ne {k : KD} {m0 c c' s : ℝ} {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ} (h : Frame k m0 c c' s Z W P) : ∀ j, Z j ≠ 0 := by
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.hc.ne'
  have hMn : k.M ≠ 0 := (M_pos k).ne'
  have e2 : k.z2 ≠ 0 := by have := k.kz2; unfold KD.z2; exact this.ne'
  have e3 : k.z3 ≠ 0 := by have := k.kz3; unfold KD.z3; exact this.ne'
  apply four
  · rw [h.hZ0]; apply mul_ne_zero hcC
    intro h1; have h2 := congrArg Complex.im h1; simp at h2; exact hMn h2
  · rw [h.hZ1]; apply mul_ne_zero hcC
    intro h1; have h2 := congrArg Complex.im h1; simp at h2; exact hMn h2
  · rw [h.hZ2]; exact mul_ne_zero hcC (Complex.ofReal_ne_zero.mpr e2)
  · rw [h.hZ3]; exact mul_ne_zero hcC (Complex.ofReal_ne_zero.mpr e3)

/-- the scaling is excluded by any gauge -/
theorem inj_frame {k : KD} {m0 c c' s : ℝ} {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ} (h : Frame k m0 c c' s Z W P) (hD : k.D3 ≠ 0)
    {dz dw : Fin 4 → ℂ} {j0 : Fin 4} (hj : dz j0 = 0)
    (hZ : ∀ i, K4LinRowZ ![m0, m0, m0 * k.m, m0 * k.n] Z W P dz dw i = 0) (hW : ∀ i, K4LinRowW ![m0, m0, m0 * k.m, m0 * k.n] Z W P dz dw i = 0) :
    ∀ i, dz i = 0 ∧ dw i = 0 := by
  obtain ⟨t, ht⟩ := lin_inj h hD hZ hW
  have ht0 : t = 0 := by
    have h1 := (ht j0).1
    rw [hj] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_right (Z_ne h j0)
  intro i
  rw [(ht i).1, (ht i).2, ht0]; simp

/-- **B4a** on the full proof's core -/
theorem inj_of_D3 {mv : Fin 4 → ℝ} {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ} (hK : KiteCore mv Z) (hH : HoldC mv P) (hN : NonRealKite Z W P)
    (hk : ComplexKiteSym (mv 0) (mv 2) (mv 3) Z W P) :
    ∃ k : KD, k.m = mv 2 / mv 0 ∧ k.n = mv 3 / mv 0 ∧ (k.D3 ≠ 0 → ∀ (dz dw : Fin 4 → ℂ) (j0 : Fin 4), dz j0 = 0 →
      (∀ i, K4LinRowZ mv Z W P dz dw i = 0) → (∀ i, K4LinRowW mv Z W P dz dw i = 0) → ∀ i, dz i = 0 ∧ dw i = 0) := by
  have hmv := mv_eq hK.1
  rw [hmv] at hH
  obtain ⟨σ, k, c, c', q, hs, km, kn, hF⟩ := kd_of_core' hk hH hN hK.2.2.2.1 hK.2.2.2.2.2.1
  refine ⟨k, km, kn, ?_⟩
  intro hD dz dw j0 hj hZ hW
  have hme := mass_eq hk.hm0.ne' km kn
  rw [hmv, hme] at hZ hW
  have hms : ∀ i, (![mv 0, mv 0, mv 0 * k.m, mv 0 * k.n] : Fin 4 → ℝ) (σ i) = (![mv 0, mv 0, mv 0 * k.m, mv 0 * k.n] : Fin 4 → ℝ) i := by
    rcases hs with ⟨-, h1⟩ | ⟨-, h1⟩
    · intro i; rw [h1]; rfl
    · intro i; rw [h1]; exact mass_s01 _ _ _ i
  have h1 := inj_frame hF hD (dz := fun i => dz (σ i)) (dw := fun i => dw (σ i)) (j0 := σ.symm j0) (by simp only [Equiv.apply_symm_apply]; exact hj)
    (fun i => by rw [linZ_perm Z W P dz dw σ hms]; exact hZ _) (fun i => by rw [linW_perm Z W P dz dw σ hms]; exact hW _)
  intro i
  have h2 := h1 (σ.symm i)
  simp only [Equiv.apply_symm_apply] at h2
  exact h2

end KSB

#print axioms KSB.inj_of_D3
