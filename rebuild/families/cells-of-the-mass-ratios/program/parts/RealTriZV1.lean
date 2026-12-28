import C31R.RealTriV1
import C31RF.RealZV1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! # C31RF.RealTriZV1 (lbHcS1K1, 2026-12-24; input 33b, region A1): A BOX WITH THREE REAL ZEROS NEEDS NO KILL, usual charts `Z0` to `Z3` of famsWrapB1 (boxes `FWT3.BoxK3 (k3Z σ)`)

The same argument as `C31R.RealTriV1` (unknowns `P`), without signs: all unknowns of the chart `Z` are real at a real zero.  Tests `C31R.symF T (fun _ => false)`, `C31R.disc3 T false`;
the end is c31Lead2's `C31RF.Zc.realQ_of_x`.  Standard axioms only. -/

namespace C31RF.Zc

open ComplexConjugate MixHoTM.V0 MixHoTM.Sem PK2 PK2.RG NKTube NKTube.DC10 UTRS0M FWSG FWSG.K C31R
open FWT3 (cOf vOf wOf N3 qx3 rowZ3 AcN3 cub3 BoxK3 k3Z Z3)

noncomputable section

theorem rowZ3_cj (M : Fin 4 → ℂ) (hM : ∀ i, conj (M i) = M i) (P Q : ℂ) (x : ℕ → N3) : ∀ i < 10,
    rowZ3 (conj P) (1 * conj Q) M (fun j => Cj 1 (x j)) i = Cj 1 (rowZ3 P Q M x i) := by
  intro i hi
  interval_cases i <;> simp only [rowZ3, AcN3, cub3, Cj_ad, Cj_sb, Cj_ml (Or.inl rfl), Cj_sc 1 (hM _), Cj_ct1]

theorem nb3_f (J : ℕ) : nb3 false J = fun _ => false := by
  funext a; unfold nb3 nb; simp

theorem cj_f (y : ℕ → ℂ) (j : ℕ) : cj (fun _ => false) y j = conj (y j) := by unfold cj; rw [sn_f, one_mul]
theorem cOf_f (y : ℕ → ℂ) (j : ℕ) : cOf (cj (fun _ => false) y) j = conj (cOf y j) := by
  have := cOf_cj3 false 0 y j
  rw [nb3_f] at this; rw [this]; simp [nb, sn]
theorem vOf_f {J : ℕ} (hJ : J < 10) (y : ℕ → ℂ) (j : ℕ) : vOf J (cj (fun _ => false) y) j = conj (vOf J y j) := by
  have := vOf_cj3 false hJ y j
  rw [nb3_f] at this; rw [this]; simp [nb, sn]
theorem wOf_f {J : ℕ} (hJ : J < 10) (y : ℕ → ℂ) (j : ℕ) : wOf J (cj (fun _ => false) y) j = conj (wOf J y j) := by
  have := wOf_cj3 false hJ y j
  rw [nb3_f] at this; rw [this]; simp [nb, sn]

variable {C : FWSG.Z.CD} {T : PTube1} {c h : ℤ × ℤ × ℤ}

theorem zero_cjZ3 {J : ℕ} (hJ : J < 10) (hc : BoxK3 (k3Z C.σ) J C T) {ρ : Fin 3 → ℝ} (hM : MOK ρ) {y : ℕ → ℂ} (hz : T.zero (C.psi ρ, y)) : T.zero (C.psi ρ, cj (fun _ => false) y) := by
  have hzr := (zr3_iff hc hM).mp hz
  refine (zr3_iff hc hM).mpr fun i hi => ?_
  have e1 : (fun j => Cj 1 (qx3 (cOf y) (vOf J y) (wOf J y) j)) = qx3 (cOf (cj (fun _ => false) y)) (vOf J (cj (fun _ => false) y)) (wOf J (cj (fun _ => false) y)) := by
    funext j
    ext
    · exact (cOf_f y j).symm
    · show 1 * conj (vOf J y j) = vOf J (cj (fun _ => false) y) j
      rw [vOf_f hJ y j, one_mul]
    · exact (wOf_f hJ y j).symm
  have k := rowZ3_cj (fun i => FWSG.Z.mU ρ ((kZ C.σ).σ i)) (fun i => conj_mU ρ _) (y 28) (y 29) (qx3 (cOf y) (vOf J y) (wOf J y)) i hi
  rw [e1, one_mul, ← cj_f y 28, ← cj_f y 29] at k
  have z : (rowZ3 (y 28) (y 29) (fun i => FWSG.Z.mU ρ ((kZ C.σ).σ i)) (qx3 (cOf y) (vOf J y) (wOf J y)) i).a = 0 ∧ (rowZ3 (y 28) (y 29) (fun i => FWSG.Z.mU ρ ((kZ C.σ).σ i)) (qx3 (cOf y) (vOf J y) (wOf J y)) i).b = 0 ∧
      (rowZ3 (y 28) (y 29) (fun i => FWSG.Z.mU ρ ((kZ C.σ).σ i)) (qx3 (cOf y) (vOf J y) (wOf J y)) i).d = 0 := hzr i hi
  show (rowZ3 (cj (fun _ => false) y 28) (cj (fun _ => false) y 29) (fun i => FWSG.Z.mU ρ ((kZ C.σ).σ i)) (qx3 (cOf (cj (fun _ => false) y)) (vOf J (cj (fun _ => false) y)) (wOf J (cj (fun _ => false) y))) i).a = 0 ∧
    (rowZ3 (cj (fun _ => false) y 28) (cj (fun _ => false) y 29) (fun i => FWSG.Z.mU ρ ((kZ C.σ).σ i)) (qx3 (cOf (cj (fun _ => false) y)) (vOf J (cj (fun _ => false) y)) (wOf J (cj (fun _ => false) y))) i).b = 0 ∧
    (rowZ3 (cj (fun _ => false) y 28) (cj (fun _ => false) y 29) (fun i => FWSG.Z.mU ρ ((kZ C.σ).σ i)) (qx3 (cOf (cj (fun _ => false) y)) (vOf J (cj (fun _ => false) y)) (wOf J (cj (fun _ => false) y))) i).d = 0
  rw [k]
  simp only [Cj, z.1, z.2.1, z.2.2, map_zero, mul_zero, and_self]

/-- **all three zeros of the box are real** -/
theorem kr_realZ3 {J : ℕ} (hJ : J < 10) (hoc : OKC T c h) (hc : BoxK3 (k3Z C.σ) J C T) (hs : symF T (fun _ => false) = true) (hd : disc3 T false = true) :
    ∀ (ρ : Fin 3 → ℝ) (u : Fin 10 → ℂ) (x : ℕ → ℂ), (ρ, x) ∈ Z3 J (ZK C T) → (kZ C.σ).Rel x u → Z10 ρ u → KR (ρ, u) := by
  intro ρ u x hT hu _
  obtain ⟨y, g, ⟨hM, hTc, hz⟩, hg, hx⟩ := hT
  have hx : x = fun j => cOf y j + g * vOf J y j + g ^ 2 * wOf J y j := hx
  have hTc : (C.psi ρ, y) ∈ T.Tc := hTc
  have hz' := zero_cjZ3 hJ hc hM.1 hz
  have hfix := hc.hu _ hTc _ (tc_cj hoc hs hTc) rfl hz hz'
  have hy : y = cj (fun _ => false) y := congrArg Prod.snd hfix
  have hP : conj (y 28) = y 28 := by
    have := congrFun hy 28
    rw [cj_f] at this; exact this.symm
  have hQ : sn false * conj (y 29) = y 29 := by
    have := congrFun hy 29
    rw [cj_f] at this; rw [sn_f, one_mul]; exact this.symm
  have hr : conj g = g := by
    have := root_cj3 hg false hP hQ (disc3_ok hoc hc.hN hd hTc)
    rwa [sn_f, one_mul] at this
  have m1 : ∀ j, conj (cOf y j) = cOf y j := fun j => by have := cOf_f y j; rw [← hy] at this; exact this.symm
  have v1 : ∀ j, conj (vOf J y j) = vOf J y j := fun j => by have := vOf_f hJ y j; rw [← hy] at this; exact this.symm
  have w1 : ∀ j, conj (wOf J y j) = wOf J y j := fun j => by have := wOf_f hJ y j; rw [← hy] at this; exact this.symm
  refine Or.inr (realQ_of_x (fun j => ?_) hu)
  rw [hx]
  change conj (cOf y j + g * vOf J y j + g ^ 2 * wOf J y j) = cOf y j + g * vOf J y j + g ^ 2 * wOf J y j
  rw [map_add, map_add, map_mul, map_mul, map_pow, m1, v1, w1, hr]

end

end C31RF.Zc

#print axioms C31RF.Zc.kr_realZ3
