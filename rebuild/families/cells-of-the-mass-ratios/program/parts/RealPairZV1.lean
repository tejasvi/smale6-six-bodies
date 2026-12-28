import C31R.RealPairV1
import C31RF.RealZV1
import FWSG.PairK

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-! # C31RF.RealPairZV1 (c31Lead2, 2026-12-24; input 33b, region A1): A PAIR BOX WITH TWO REAL ZEROS NEEDS NO KILL, usual charts `Z0` to `Z3` of famsWrapB1

The box holds the zeros `m ± δ h`, `h_J = 1`, `δ ^ 2 = D`, and `(m, h, D)` is unique over every mass.  If its centre is real (test `C31R.symF T (fun _ => false)`), `(m, h, D)` is its own mirror image;
if besides `D ≥ 0` over the whole box (test `C31R.dsgB T false`), both zeros are real: `C31R.RealQ` at both.  Same argument as `C31R.RealPairV1`.  Standard axioms only. -/

namespace C31RF.Zc

open ComplexConjugate MixHoTM.V0 MixHoTM.Sem PK2 PK2.RG NKTube NKTube.DC10 UTRS0M FWSG C31R

noncomputable section

/-- no signs: all unknowns of the chart are real at a real zero -/
def f0 : ℕ → Bool := fun _ => false

theorem cj0 (y : ℕ → ℂ) (j : ℕ) : cj f0 y j = conj (y j) := by unfold cj f0; rw [sn_f, one_mul]

theorem rowZN_cj (M : Fin 4 → ℂ) (hM : ∀ i, conj (M i) = M i) (D : ℂ) (m h : ℕ → ℂ) : ∀ i < 10,
    (FWSG.K.rowZN (conj D) M (FWSG.K.qx (fun j => conj (m j)) (fun j => conj (h j))) i).e = conj ((FWSG.K.rowZN D M (FWSG.K.qx m h) i).e) ∧
    (FWSG.K.rowZN (conj D) M (FWSG.K.qx (fun j => conj (m j)) (fun j => conj (h j))) i).o = conj ((FWSG.K.rowZN D M (FWSG.K.qx m h) i).o) := by
  have h0 := hM 0; have h1 := hM 1; have h2 := hM 2; have h3 := hM 3
  intro i hi
  interval_cases i <;> constructor <;>
    simp only [FWSG.K.rowZN, FWSG.K.AcN, FWSG.K.cub, FWSG.K.N2.ad, FWSG.K.N2.sb, FWSG.K.N2.ml, FWSG.K.N2.sc, FWSG.K.N2.ct, FWSG.K.qx, map_add, map_sub, map_mul, map_one, map_zero, h0, h1, h2, h3]

theorem mOf_cj0 (y : ℕ → ℂ) : FWSG.K.mOf (cj f0 y) = fun j => conj (FWSG.K.mOf y j) := by
  funext j; unfold FWSG.K.mOf
  by_cases hj : j < 10
  · simp only [hj, ite_true, cj0]
  · simp only [hj, ite_false, map_zero]

theorem hOf_cj0 (J : ℕ) (y : ℕ → ℂ) : FWSG.K.hOf J (cj f0 y) = fun j => conj (FWSG.K.hOf J y j) := by
  funext j; unfold FWSG.K.hOf
  by_cases hj : j < 10
  · simp only [hj, ite_true]
    by_cases h1 : j < J
    · simp only [h1, ite_true, cj0]
    · by_cases h2 : j = J
      · simp only [h1, h2, ite_true, ite_false, lt_irrefl, map_one]
      · simp only [h1, h2, ite_false, cj0]
  · simp only [hj, ite_false, map_zero]

variable {C : FWSG.Z.CD} {T : PTube1} {c h : ℤ × ℤ × ℤ}

theorem zero_cj0 {J : ℕ} (hc : FWSG.K.BoxK2 (FWSG.K.k2Z C.σ) J C T) {ρ : Fin 3 → ℝ} (hM : MOK ρ) {y : ℕ → ℂ} (hp : ∀ j, 20 ≤ j → y j = 0) (hz : T.zero (C.psi ρ, y)) :
    T.zero (C.psi ρ, cj f0 y) := by
  have hzr := (hc.zr_iff hM hp).mp hz
  refine (hc.zr_iff hM (fun j hj => ?_)).mpr ⟨fun j hj => ?_, fun i hi => ?_⟩
  · rw [cj0, hp j hj, map_zero]
  · rw [cj0, hp j hj, map_zero]
  · have k := rowZN_cj (fun i => FWSG.Z.mU ρ ((FWSG.K.kZ C.σ).σ i)) (fun i => conj_mU ρ _) (y 19) (FWSG.K.mOf y) (FWSG.K.hOf J y) i hi
    have z : (FWSG.K.rowZN (y 19) (fun i => FWSG.Z.mU ρ ((FWSG.K.kZ C.σ).σ i)) (FWSG.K.qx (FWSG.K.mOf y) (FWSG.K.hOf J y)) i).e = 0 ∧
        (FWSG.K.rowZN (y 19) (fun i => FWSG.Z.mU ρ ((FWSG.K.kZ C.σ).σ i)) (FWSG.K.qx (FWSG.K.mOf y) (FWSG.K.hOf J y)) i).o = 0 := hzr.2 i hi
    rw [z.1, z.2, map_zero] at k
    have e1 := mOf_cj0 y
    have e2 := hOf_cj0 J y
    have e3 := cj0 y 19
    rw [e1, e2, e3]
    exact k

/-- **both zeros of the pair box are real** -/
theorem kr_realZ2 {J : ℕ} (hoc : OKC T c h) (hc : FWSG.K.BoxK2 (FWSG.K.k2Z C.σ) J C T) (hs : symF T f0 = true) (hd : dsgB T false = true) :
    ∀ (ρ : Fin 3 → ℝ) (u : Fin 10 → ℂ) (x : ℕ → ℂ), (ρ, x) ∈ FWSG.K.Z2 J (FWSG.K.ZK C T) → (FWSG.K.kZ C.σ).Rel x u → Z10 ρ u → KR (ρ, u) := by
  intro ρ u x hT hu _
  obtain ⟨y, δ, ⟨hM, hTc, hz⟩, hδ, hx⟩ := hT
  have hx : x = fun j => FWSG.K.mOf y j + δ * FWSG.K.hOf J y j := hx
  have hTc : (C.psi ρ, y) ∈ T.Tc := hTc
  have hy0 : ∀ j, 20 ≤ j → y j = 0 := hc.pad hTc
  have hz' := zero_cj0 hc hM.1 hy0 hz
  have hfix := hc.hu _ hTc _ (tc_cj hoc hs hTc) rfl hz hz'
  have hy : y = cj f0 y := congrArg Prod.snd hfix
  have hD : conj (y 19) = y 19 := by
    have := congrFun hy 19
    rw [cj0] at this; exact this.symm
  have hr : conj δ = δ := by
    have := root_cj hδ hD false (dsg_sound hoc hc.hN hd hTc)
    rwa [sn_f, one_mul] at this
  have m1 : ∀ j, conj (FWSG.K.mOf y j) = FWSG.K.mOf y j := fun j => by
    have := congrFun (mOf_cj0 y) j
    rw [← hy] at this; exact this.symm
  have h1 : ∀ j, conj (FWSG.K.hOf J y j) = FWSG.K.hOf J y j := fun j => by
    have := congrFun (hOf_cj0 J y) j
    rw [← hy] at this; exact this.symm
  refine Or.inr (realQ_of_x (fun j => ?_) hu)
  rw [hx]
  change conj (FWSG.K.mOf y j + δ * FWSG.K.hOf J y j) = FWSG.K.mOf y j + δ * FWSG.K.hOf J y j
  rw [map_add, map_mul, m1, h1, hr]

end

end C31RF.Zc

#print axioms C31RF.Zc.kr_realZ2
