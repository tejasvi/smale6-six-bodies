import C31R.RealKillV1
import FWSG.XPart

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! # C31RF.RealZV1 (c31Lead2, 2026-12-24; input 33b, region A1): A REAL ZERO NEEDS NO KILL ON ITS BOXES, usual charts `Z0` to `Z3` of famsWrapB1

The rows of the chart `Z` are polynomials with real coefficients in the ten unknowns `(d0 d3, d1 d3, d2 d3, s, r01, r02, r12, R03, R13, R23)`, `s ^ 3 = d3 ^ 2`, `Rab = s ^ 2 rab`.
If the imaginary part of the centre of a box is zero (test `C31R.symB T false`), the tube is its own mirror image; the box holds one zero per mass, so the zero is real and so are its six `R_ij`:
`C31R.RealQ`.  Same argument as `C31R.RealBoxV1` (unknowns `P`).  Standard axioms only. -/

namespace C31RF.Zc

open ComplexConjugate MixHoTM.V0 MixHoTM.Sem PK2 PK2.RG NKTube NKTube.DC10 UTRS0M FWSG C31R

noncomputable section

theorem conj_mU (ρ : Fin 3 → ℝ) (i : Fin 4) : conj (FWSG.Z.mU ρ i) = FWSG.Z.mU ρ i := by
  fin_cases i <;> simp [FWSG.Z.mU]

/-- the rows are symmetric under conjugation -/
theorem rowZ_conj (M : Fin 4 → ℂ) (hM : ∀ i, conj (M i) = M i) (x : ℕ → ℂ) : ∀ i < 10, FWSG.Z.rowZ M (fun j => conj (x j)) i = conj (FWSG.Z.rowZ M x i) := by
  have h0 := hM 0; have h1 := hM 1; have h2 := hM 2; have h3 := hM 3
  intro i hi
  interval_cases i <;> simp only [FWSG.Z.rowZ, FWSG.Z.Ac, map_add, map_sub, map_mul, map_pow, map_one, h0, h1, h2, h3]

theorem tau_f (x : ℕ → ℂ) : tau false x = fun j => conj (x j) := by
  funext j; unfold tau; rw [sg_ge (by simp), one_mul]

variable {C : FWSG.Z.CD} {T : PTube1} {c h : ℤ × ℤ × ℤ}

/-- **the unknowns of the zero of the box are real** -/
theorem x_real (hoc : OKC T c h) (hc : FWSG.K.BoxK (FWSG.K.kZ C.σ) C T) (hs : symB T false = true) {ρ : Fin 3 → ℝ} {x : ℕ → ℂ} (hT : (ρ, x) ∈ FWSG.K.ZK C T) : ∀ j, conj (x j) = x j := by
  have hN := hc.hN
  obtain ⟨hM, hTc, hz⟩ := hT
  have hx0 : ∀ j, 10 ≤ j → x j = 0 := hc.pad hTc
  have h3 : T.pcs.length = 3 := (shape_facts hoc.ok.shape).1
  have hTc' : (C.psi ρ, tau false x) ∈ T.Tc := by
    obtain ⟨⟨q, y⟩, ⟨hq, hg, hbox⟩, e⟩ := hTc
    refine ⟨(q, tau false y), ⟨hq, hg, box_tau hoc hN hs hbox⟩, ?_⟩
    have e1 : (T.cpt (q, y)).1 = C.psi ρ := congrArg Prod.fst e
    have e2 : (T.cpt (q, y)).2 = x := congrArg Prod.snd e
    refine Prod.ext ?_ (funext fun j => ?_)
    · change (T.cpt (q, tau false y)).1 = C.psi ρ
      rw [← e1, T.cpt_fst h3, T.cpt_fst h3]
    · change (T.cpt (q, tau false y)).2 j = tau false x j
      by_cases hj : j < 10
      · have hj' : j < T.N := by omega
        have a := T.cpt_snd_lt (q, tau false y) j hj'
        have b := T.cpt_snd_lt (q, y) j hj'
        rw [T.xv1_eq h3 hoc.ok.hpar q _ j hj', FWSG.Z.bF0 (hoc.hB j hj'), zero_add] at a b
        rw [a]
        have : x j = y j := by rw [← e2]; exact b
        unfold tau; rw [this]
      · rw [T.cpt_snd_ge _ j (by omega)]
        unfold tau; rw [hx0 j (by omega)]; simp
  have hzr := (hc.zr_iff hM.1 hx0).mp hz
  have hz' : T.zero (C.psi ρ, tau false x) := by
    refine (hc.zr_iff hM.1 (fun j hj => ?_)).mpr ⟨fun j hj => ?_, fun i hi => ?_⟩
    · unfold tau; rw [hx0 j hj]; simp
    · unfold tau; rw [hx0 j hj]; simp
    · rw [tau_f]
      have := rowZ_conj (fun i => FWSG.Z.mU ρ ((FWSG.K.kZ C.σ).σ i)) (fun i => conj_mU ρ _) x i hi
      change FWSG.Z.rowZ (fun i => FWSG.Z.mU ρ ((FWSG.K.kZ C.σ).σ i)) (fun j => conj (x j)) i = 0
      rw [this]
      have z : FWSG.Z.rowZ (fun i => FWSG.Z.mU ρ ((FWSG.K.kZ C.σ).σ i)) x i = 0 := hzr.2 i hi
      rw [z]; simp
  have hfix := hc.hu _ hTc _ hTc' rfl hz hz'
  have hx : x = tau false x := congrArg Prod.snd hfix
  rw [tau_f] at hx
  intro j
  exact (congrFun hx j).symm

/-- real unknowns of the chart give six real distances -/
theorem realQ_of_x {σ : Equiv.Perm (Fin 4)} {ρ : Fin 3 → ℝ} {u : Fin 10 → ℂ} {x : ℕ → ℂ} (hx : ∀ j, conj (x j) = x j) (hr : (FWSG.K.kZ σ).Rel x u) : RealQ (ρ, u) := by
  have hr : FWSG.Z.Rl x ((FWSG.K.cd0 σ).d u) ((FWSG.K.cd0 σ).R u) := hr
  have sy : ∀ i j, (FWSG.K.cd0 σ).R u i j = (FWSG.K.cd0 σ).R u j i := fun i j => FWSG.Z.RU_symm u _ _
  have r01 : conj ((FWSG.K.cd0 σ).R u 0 1) = (FWSG.K.cd0 σ).R u 0 1 := by rw [hr.r01, map_mul, map_pow, hx, hx]
  have r02 : conj ((FWSG.K.cd0 σ).R u 0 2) = (FWSG.K.cd0 σ).R u 0 2 := by rw [hr.r02, map_mul, map_pow, hx, hx]
  have r12 : conj ((FWSG.K.cd0 σ).R u 1 2) = (FWSG.K.cd0 σ).R u 1 2 := by rw [hr.r12, map_mul, map_pow, hx, hx]
  have r03 : conj ((FWSG.K.cd0 σ).R u 0 3) = (FWSG.K.cd0 σ).R u 0 3 := by rw [hr.q0, hx]
  have r13 : conj ((FWSG.K.cd0 σ).R u 1 3) = (FWSG.K.cd0 σ).R u 1 3 := by rw [hr.q1, hx]
  have r23 : conj ((FWSG.K.cd0 σ).R u 2 3) = (FWSG.K.cd0 σ).R u 2 3 := by rw [hr.q2, hx]
  have hR : ∀ i j : Fin 4, i ≠ j → conj ((FWSG.K.cd0 σ).R u i j) = (FWSG.K.cd0 σ).R u i j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption | (show conj ((FWSG.K.cd0 σ).R u _ _) = (FWSG.K.cd0 σ).R u _ _; rwa [sy])
  have hU : ∀ a b : Fin 4, a ≠ b → conj (FWSG.Z.RU u a b) = FWSG.Z.RU u a b := by
    intro a b hab
    have k := hR (σ.symm a) (σ.symm b) (fun e => hab (σ.symm.injective e))
    have e : (FWSG.K.cd0 σ).R u (σ.symm a) (σ.symm b) = FWSG.Z.RU u a b := by
      show FWSG.Z.RU u (σ (σ.symm a)) (σ (σ.symm b)) = FWSG.Z.RU u a b
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [e] at k; exact k
  have u4 : conj (u 4) = u 4 := hU 0 1 (by decide)
  have u5 : conj (u 5) = u 5 := hU 0 2 (by decide)
  have u6 : conj (u 6) = u 6 := hU 0 3 (by decide)
  have u7 : conj (u 7) = u 7 := hU 1 2 (by decide)
  have u8 : conj (u 8) = u 8 := hU 1 3 (by decide)
  have u9 : conj (u 9) = u 9 := hU 2 3 (by decide)
  refine ⟨1, one_pow 3, fun j hj => ⟨(u j).re, ?_⟩⟩
  rw [one_mul]
  change u j = _
  have e : conj (u j) = u j := by
    fin_cases j <;> first | (exfalso; revert hj; decide) | assumption
  exact (Complex.conj_eq_iff_re.mp e).symm

/-- **the kill of a box of the chart with one real zero** -/
theorem kr_realZ (hoc : OKC T c h) (hc : FWSG.K.BoxK (FWSG.K.kZ C.σ) C T) (hs : symB T false = true) :
    ∀ (ρ : Fin 3 → ℝ) (u : Fin 10 → ℂ) (x : ℕ → ℂ), (ρ, x) ∈ FWSG.K.ZK C T → (FWSG.K.kZ C.σ).Rel x u → Z10 ρ u → KR (ρ, u) :=
  fun _ _ _ a b _ => Or.inr (realQ_of_x (x_real hoc hc hs a) b)

end

end C31RF.Zc

#print axioms C31RF.Zc.kr_realZ
