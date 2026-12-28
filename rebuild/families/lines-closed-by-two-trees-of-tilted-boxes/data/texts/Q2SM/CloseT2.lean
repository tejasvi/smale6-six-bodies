import Q2SM.NuT1

set_option autoImplicit false
set_option exponentiation.threshold 5000
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-!
# Q2SM.CloseT2 (pmQ2cells1, 2026-12-24; INPUT 3, hD, chart sml from sigma = 0, `d25 / sigma` small): **THE FINER SET `GSetT` CLOSED BY TWO TREES THAT ALSO USE THE EXACT MASS RATIO `NN / DD`**

As `Q2SM.CloseT1`; leaves `RU = RJ | direction (no real mass, by NN conj DD) | size rule with nu = NN / DD`, contractions also by formula number 5.  `raU`, **`raU_ok`**, `naU`, **`side_U`**, **`inKW_U`**.  Standard axioms only. -/

namespace Q2SM

open U0AN U0AN.G C14HD PHCR KGP1.PB RKOMX HA1.GK HA1.GK.TM2 L8B.F1.Iv RK1.F3 RT0A.P384 WDL1 C143L1 GBQ1E1C VCHD DHFL WT1L GPH1 WKL1 F2HD RCLOC.EdgeW WCC1 F2NG GPH1.D35Bridge Q2AF

noncomputable section

/-- the leaves: those of `Q2SM.CloseT1`, no real mass by `NN conj DD`, size rule with `nu = NN / DD` -/
abbrev RU (κ : Type) := RJ κ ⊕ ((Int × Int) ⊕ Unit)
def raU {κ : Type} (ar : κ → AriS BRec3) (pt : PFl → Prg) (cl sg : Bool) (cls : Fin 3) : Bx → (Nat → PM) → RU κ → Bool := sumT (raT ar pt (smlG cl) sg cls) (sumT (zdU cl sg) (fun B e _ => szU cl sg B e))

theorem raU_ok {κ : Type} (ar : κ → AriS BRec3) (pt : PFl → Prg) {cl : Bool} {p : MPos} (hp : (smtC cl).cls = clsP p) (sg : Bool) : BoxTestN (smtC cl) 4 sg (fun _ => True) (raU ar pt cl sg (clsP p)) (GoodN p) := by
  intro B h q x env envP h2 Q he henv hs R ok
  rcases R with y | y | y
  · exact raT_ok ar pt hp sg B h q x env envP h2 Q he henv hs y ok
  · exact good_unreal _ (zdU_ok hs Q henv y ok)
  · refine Or.inr (Or.inl ?_)
    have := szU_ok hs Q henv ok
    exact_mod_cast this

/-- one side of a line: the Bool of its tree -/
def naU {κ : Type} (ar : κ → AriS BRec3) (pt : PFl → Prg) (cl : Bool) (p : MPos) (L : Ln) (sg sw : Bool) (t : AT (RU κ) (Fl × Nat)) : Bool :=
  atB (DofT cl L) 4 (raU ar pt cl sg (clsP p)) (zmVU cl sg) zmK (rLo (DofT cl L)) (rHi (DofT cl L)) t (idA sw) (prL sw (rLo (DofT cl L))) (prL sw (rHi (DofT cl L)))

/-- **an accepted tree holds at every block of the finer set** -/
theorem side_U {κ : Type} (ar : κ → AriS BRec3) (pt : PFl → Prg) {cl : Bool} {p : MPos} (hp : cond cl 2 1 = clsP p) {L : Ln} (hL : okL L = true) {sg sw : Bool} {t0 : AT (RU κ) (Fl × Nat)} (h : naU ar pt cl p L sg sw t0 = true) :
    ∀ b ∈ GSetT (clsP p) L, GoodN p (sgB sg b) := by
  rintro b ⟨σ, ρ2, ρ3, τ, q, a2, Pv, e, s, d12, d13, d23, t, hσ, h2, h3, hq, ⟨p0, p1, p2⟩, hM, hl, ⟨na, ne, ns⟩, ht3, ⟨n0, n1, n2, n3, n4, n5⟩, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = xOf σ (ρ2 - ρ3) (ρ2 * (1 - τ)) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = zOfT σ a2 e s d12 d13 d23 t := ⟨_, rfl⟩
  have hxq : ∀ t < 3, 2 ^ 64 * x t = (ppr L t : ℝ) + (hpr L t : ℝ) * q t := by
    intro t ht; rw [hx]; interval_cases t
    · exact p0
    · exact p1
    · exact p2
  have H := okL_h hL
  have hb : (LBof L).mem 3 x := by
    refine box_mem.mpr (fun t ht => ?_)
    have p : (0 : ℝ) < (hpr L t : ℝ) := by exact_mod_cast (H t ht).1
    rw [hxq t ht, add_sub_cancel_left, abs_mul, abs_of_pos p]
    exact mul_le_of_le_one_right p.le (hq t)
  have hzT : ∀ j < 6, (DofT cl L).toKDataA.inX (devqK (DofT cl L) x) j (z j) := by
    intro j hj
    refine tube_of_near cl hL hq hxq hj ?_
    rw [hz]; interval_cases j
    · exact n0
    · exact n1
    · exact n2
    · exact n3
    · exact n4
    · exact n5
  have e0 : ∀ t < 3, (DofT cl L).toKDataA.envR (devqK (DofT cl L) x) z t = (xOf σ (ρ2 - ρ3) (ρ2 * (1 - τ)) t : ℂ) := by
    intro t ht
    show (if t < 3 then ((((DofT cl L).pc t : ℤ) : ℝ) / ((SC : Int) : ℝ) + devqK (DofT cl L) x t : ℝ) else _ : ℂ) = _
    rw [if_pos ht, ← hx]; congr 1; unfold devqK; ring
  have e1 : ∀ j < 6, (DofT cl L).toKDataA.envR (devqK (DofT cl L) x) z (3 + j) = zOfT σ a2 e s d12 d13 d23 t j := by
    intro j hj
    show (if 3 + j < 3 then _ else if 3 + j < 3 + 6 then z (3 + j - 3) else 0 : ℂ) = _
    rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, hz]
  rw [← hp] at hl
  obtain ⟨hd, hF, hB⟩ := point_okT cl hσ h2 h3 hM hl na ne ns ht3 e0 e1
  rw [← hx] at hd hB
  rw [hB]
  exact side_af (C := smtC cl) (BL := blkGP (smtC cl)) (eU := 4) (D := DofT cl L) (L := LBof L) (by norm_num) sig4 rfl rfl (raU_ok ar pt hp sg) (zmU_sound cl sg _) good_unreal (sol_T cl hL sg (GoodN p))
    (fun y hy => inBx_rec (D := DofT cl L) rfl (by
      unfold boxInK
      rw [List.all_eq_true]; intro t ht
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      constructor
      · show ppr L t * 65536 - hpr L t * 65536 ≤ (ppr L t - hpr L t) * 65536; exact le_of_eq (by ring)
      · show (ppr L t + hpr L t) * 65536 ≤ ppr L t * 65536 + hpr L t * 65536; exact le_of_eq (by ring)) hy) (fun _ _ => trivial) h x z hd hb hzT hF

/-- **both sides close the finer set** -/
theorem inKW_U {κ κ' : Type} {ar : κ → AriS BRec3} {ar' : κ' → AriS BRec3} {pt pt' : PFl → Prg} (hEq : GBRest.EdgeClosed GBRest.EqCubesReg) {cl : Bool} {p : MPos} (hp : cond cl 2 1 = clsP p) {L : Ln} (hL : okL L = true) {wS wN : Bool} {tS : AT (RU κ) (Fl × Nat)} {tN : AT (RU κ') (Fl × Nat)}
    (hS : naU ar pt cl p L true wS tS = true) (hN : naU ar' pt' cl p L false wN tN = true) : RTHD1.InKW p (GSetT (clsP p) L) := by
  refine ⟨fun b hb => goodN_KW hEq (side_U ar pt hp hL hS b hb), fun b hb => ?_⟩
  have h := goodN_KW hEq (side_U ar' pt' hp hL hN _ (show K03HG.Cover.negBK b ∈ GSetT (clsP p) L from hb))
  rw [show sgB false (K03HG.Cover.negBK b) = b from negBK_negBK b] at h
  exact h

end

end Q2SM

#print axioms Q2SM.raU_ok
#print axioms Q2SM.side_U
#print axioms Q2SM.inKW_U
