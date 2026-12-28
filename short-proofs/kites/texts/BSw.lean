import BMain
import Sw

set_option autoImplicit false

/-!
# BSw.lean: the same theorems with `x3 < x2`

If `x2 < x3`, the kite is replaced by `KT.swap` (bodies 2 and 3 exchanged, signs exchanged). So the boxes need only kites with `x3 < x2`.
* input 36: `ee_main_lt`; input 39: `anti_main_lt`; in the class Mx `x3 < x2` holds by itself (`mx_lt`). Input 34: BF.lean.
-/

namespace KSB

open KS KSM

theorem x_lt_or (k : KD) : k.x3 < k.x2 ∨ k.x2 < k.x3 := by
  rcases lt_trichotomy k.x3 k.x2 with h | h | h
  · exact Or.inl h
  · exact absurd h.symm k.x_ne
  · exact Or.inr h

/-- `z2 - z3 = M (x2 - x3)` -/
theorem z23 (k : KD) : k.z2 - k.z3 = (2 + k.m + k.n) * (k.x2 - k.x3) := by unfold KD.z2 KD.z3; ring

theorem z_le_of_x {k : KD} (h : k.x3 < k.x2) : k.z3 ≤ k.z2 := by
  have h1 := z23 k
  have h2 : 0 < (2 + k.m + k.n) * (k.x2 - k.x3) := mul_pos (M_pos k) (by linarith)
  linarith

/-- class Mx with `n < m`: `x3 < x2` -/
theorem mx_lt {K : KT} (hM : K.Mx) (hn : K.n < K.m) : K.x3 < K.x2 := by
  unfold KT.Mx at hM
  have h2 := K.hy2
  have h3 := K.hy3
  have h1 : K.y2 < K.y3 := by
    by_contra h
    have h4 : K.n * K.y3 ≤ K.n * K.y2 := mul_le_mul_of_nonneg_left (not_lt.mp h) K.hn.le
    have h5 : K.n * K.y2 < K.m * K.y2 := mul_lt_mul_of_pos_right hn h2
    linarith
  have h6 : K.y2 ^ 2 < K.y3 ^ 2 := pow_lt_pow_left₀ h1 h2.le two_ne_zero
  have h7 : K.toKD.z3 < K.toKD.z2 := by
    by_contra h
    have h8 : K.y2 ^ 2 * K.toKD.z2 ≤ K.y2 ^ 2 * K.toKD.z3 := mul_le_mul_of_nonneg_left (not_lt.mp h) (sq_nonneg _)
    have h9 : K.y2 ^ 2 * K.toKD.z3 < K.y3 ^ 2 * K.toKD.z3 := mul_lt_mul_of_pos_right h6 K.kz3
    rw [K.hy2s] at h8
    rw [K.hy3s] at h9
    linarith
  have h10 := z23 K.toKD
  have h11 : 0 < (2 + K.m + K.n) * (K.x2 - K.x3) := by linarith
  have h12 := (mul_pos_iff_of_pos_left (M_pos K.toKD)).mp h11
  linarith

/-- **input 36**, kites with `x3 < x2`. The masses `(K.m, K.n)` are the full proof's `(m2, m3) / m0` or exchanged. -/
theorem ee_main_lt {mv : Fin 4 → ℝ} {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ} {y : Fin 4 → ℂ} {al be : Fin 4 → ℝ} {mu : ℝ}
    (hK : KiteCore mv Z) (hH : HoldC mv P) (hN : NonRealKite Z W P) (hk : ComplexKiteSym (mv 0) (mv 2) (mv 3) Z W P)
    (hT : KiteT1Core mv Z y al be mu) (hB : ResEE mv Z y al be) :
    ∃ (K : KT) (s2 s3 : ℝ), K.x3 < K.x2 ∧ ((K.m = mv 2 / mv 0 ∧ K.n = mv 3 / mv 0) ∨ (K.m = mv 3 / mv 0 ∧ K.n = mv 2 / mv 0)) ∧
      (s2 = 1 ∨ s2 = -1) ∧ (s3 = 1 ∨ s3 = -1) ∧ K.EE s2 s3 ∧ (s3 = -1 → 0 ≤ K.Abr s2 s3 → EEReg1 mv Z W y al) ∧
      (K.toKD.D3 ≠ 0 → ∀ dz dw : Fin 4 → ℂ, (∀ i, K4LinRowZ ![mv 0, mv 0, mv 2, mv 3] Z W P dz dw i = 0) →
        (∀ i, K4LinRowW ![mv 0, mv 0, mv 2, mv 3] Z W P dz dw i = b0E mv Z y al i) →
        b0E mv Z y al 0 * dz 0 + b0E mv Z y al 1 * dz 1 + b0E mv Z y al 2 * dz 2 + b0E mv Z y al 3 * dz 3 = 0 → K.HH (K.bEE s2 s3) (K.bEE s2 s3) = 0) := by
  obtain ⟨K, s2, s3, km, kn, h2, h3, hE, hreg, hH0⟩ := ee_main hK hH hN hk hT hB
  rcases x_lt_or K.toKD with h | h
  · refine ⟨K, s2, s3, h, Or.inl ⟨km, kn⟩, h2, h3, hE, fun e hA => hreg ?_ hA, hH0⟩
    rcases h2 with e2 | e2
    · exact Or.inr (Or.inl ⟨e2, e, z_le_of_x h⟩)
    · exact Or.inl ⟨e2, e⟩
  · refine ⟨K.swap, s3, s2, h, Or.inr ⟨kn, km⟩, h3, h2, (K.swap_EE s2 s3).mpr hE, fun e hA => hreg ?_ (by rw [← K.swap_Abr]; exact hA), ?_⟩
    · rcases h3 with e3 | e3
      · exact Or.inr (Or.inr ⟨e, e3, z_le_of_x (k := K.toKD.swap) h |> fun h5 => by
          have h6 := z23 K.toKD
          have h7 : 0 < (2 + K.m + K.n) * (K.x3 - K.x2) := mul_pos (M_pos K.toKD) (by linarith)
          linarith⟩)
      · exact Or.inl ⟨e, e3⟩
    · intro hD dz dw a1 a2 a3
      rw [K.swap_D3] at hD
      have h4 := hH0 hD dz dw a1 a2 a3
      rw [K.swap_bEE, K.swap_HH]; exact h4

/-- **input 39**, kites with `x3 < x2`. -/
theorem anti_main_lt {mv : Fin 4 → ℝ} {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ} {y : Fin 4 → ℂ} {al be : Fin 4 → ℝ} (h0 : 0 < (Z 0).im)
    (hK : KiteCore mv Z) (hH : HoldC mv P) (hN : NonRealKite Z W P) (hk : ComplexKiteSym (mv 0) (mv 2) (mv 3) Z W P)
    (hT : KiteT1Core mv Z y al be 1) (hB : ResOO mv Z y al be) (hy2p : 0 < (y 2).re) (hy3p : 0 < (y 3).re) (hy0p : 0 < (y 0).re) (hb0 : be 0 = 1)
    (hS : HSol mv Z W P y al be) :
    ∃ (K : KT) (s2 s3 : ℝ), K.x3 < K.x2 ∧ ((K.m = mv 2 / mv 0 ∧ K.n = mv 3 / mv 0 ∧ s2 = al 2 ∧ s3 = al 3) ∨ (K.m = mv 3 / mv 0 ∧ K.n = mv 2 / mv 0 ∧ s2 = al 3 ∧ s3 = al 2)) ∧
      (s2 = 1 ∨ s2 = -1) ∧ (s3 = 1 ∨ s3 = -1) ∧ K.Anti s2 s3 ∧ (K.toKD.D3 ≠ 0 → K.HH (K.bAnti s2 s3) (K.bAnti s2 s3) = 0) := by
  obtain ⟨K, km, kn, h2, h3, hA, hH0⟩ := anti_main h0 hK hH hN hk hT hB hy2p hy3p hy0p hb0 hS
  rcases x_lt_or K.toKD with h | h
  · exact ⟨K, al 2, al 3, h, Or.inl ⟨km, kn, rfl, rfl⟩, h2, h3, hA, hH0⟩
  · refine ⟨K.swap, al 3, al 2, h, Or.inr ⟨kn, km, rfl, rfl⟩, h3, h2, (K.swap_Anti _ _).mpr hA, fun hD => ?_⟩
    rw [K.swap_D3] at hD
    rw [K.swap_bAnti, K.swap_HH]; exact hH0 hD

end KSB

#print axioms KSB.ee_main_lt
#print axioms KSB.anti_main_lt
#print axioms KSB.mx_lt
