import Q2SM.NuW1
import Q2SM.IncV1

set_option autoImplicit false
set_option exponentiation.threshold 5000
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-!
# Q2SM.CloseW1 (pmQ2cells1, 2026-12-24; INPUT 3, hD, chart sml from sigma = 0, `d35 / d25` small): **THE SET OF A LINE CLOSED BY TWO TREES IN THE LETTERS WITH THE CUBE ROOT OF `d35 / d25`**

The trees contract in the six letters of `Q2SM.smwC`; at the leaves the letters of `Q2SM.smlC` (`trPV`) and the end tests of `Q2SM.CloseV3`, or (copy S) the exact mass ratio and the size number without cancellation of `Q2SM.NuW1`.
* `DofV cl L`, `sol_V`, `raV`, `RW`, `raW`, **`raW_ok`**, `naW`, **`side_W`**, **`inKW_W`**: both sides close `GSetV`;
* **`inKW_ofV`**: with `Q2SM.IncV1` they close the set `GSet` of the old line, the one that the rows use.
Standard axioms only. -/

namespace Q2SM

open U0AN U0AN.G C14HD PHCR KGP1.PB RKOMX HA1.GK HA1.GK.TM2 L8B.F1.Iv RK1.F3 RT0A.P384 WDL1 C143L1 GBQ1E1C VCHD DHFL WT1L GPH1 WKL1 F2HD RCLOC.EdgeW WCC1 F2NG GPH1.D35Bridge Q2AF

noncomputable section

/-- the record of a line in the letters with the cube root of `d35 / d25` -/
def DofV (cl : Bool) (L : Ln) : KDataT := { Dof cl L with F := fV cl }

theorem sol_V (cl : Bool) {L : Ln} (hL : okL L = true) (sg : Bool) (Good : RG.BK → Prop) : SolH (smwC cl) (blkGP (smwC cl)) (DofV cl L) (LBof L) sg Good := by
  intro x z hd hm hz h0
  have hb := box_mem.mp hm
  have e0 : ∀ t < 3, (DofV cl L).toKDataA.envR (devqK (DofV cl L) x) z t = (x t : ℂ) := by
    intro t ht
    show (if t < 3 then ((((DofV cl L).pc t : ℤ) : ℝ) / ((SC : Int) : ℝ) + devqK (DofV cl L) x t : ℝ) else _ : ℂ) = _
    rw [if_pos ht]; congr 1; unfold devqK; ring
  have e1 : ∀ j < 6, (DofV cl L).toKDataA.envR (devqK (DofV cl L) x) z (3 + j) = z j := by
    intro j hj
    show (if 3 + j < 3 then _ else if 3 + j < 3 + 6 then z (3 + j - 3) else 0 : ℂ) = _
    rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  have nA := ne_of_tube cl hL hb (j := 0) (by norm_num) (hz 0 (by norm_num))
  have nZ := ne_of_tube cl hL hb (j := 1) (by norm_num) (hz 1 (by norm_num))
  have nu := ne_of_tube cl hL hb (j := 2) (by norm_num) (hz 2 (by norm_num))
  obtain ⟨E, hE⟩ : ∃ E, E = (DofV cl L).toKDataA.envR (devqK (DofV cl L) x) z := ⟨_, rfl⟩
  have E3 : E 3 ≠ 0 := by rw [hE, e1 0 (by norm_num)]; exact nA
  have E4 : E 4 ≠ 0 := by rw [hE, e1 1 (by norm_num)]; exact nZ
  have E5 : E 5 ≠ 0 := by rw [hE, e1 2 (by norm_num)]; exact nu
  rw [← hE] at e0 h0 ⊢
  refine Or.inr ⟨⟨hd, e0, h0, ?_, ?_, ?_, ?_⟩, rfl⟩
  · exact conj_pos (mul_ne_zero E3 E4)
  · exact conj_pos E3
  · exact conj_pos E4
  · exact conj_pos E5

/-- the end tests at the old letters -/
def raV {κ : Type} (ar : κ → AriS BRec3) (pt : PFl → Prg) (c : ChG) (sg : Bool) (cls : Fin 3) (B : Bx) (e : Nat → PM) (R : RJ κ) : Bool := raJ ar pt c sg cls B (trPV B e) R

/-- the leaves: those of `Q2SM.CloseV3`, no real mass by `NN conj DD`, size rule with exact `nu` and `X1` -/
abbrev RW (κ : Type) := RJ κ ⊕ ((Int × Int) ⊕ Unit)
def raW {κ : Type} (ar : κ → AriS BRec3) (pt : PFl → Prg) (cl sg : Bool) (cls : Fin 3) : Bx → (Nat → PM) → RW κ → Bool := sumT (raV ar pt (smlG cl) sg cls) (sumT (zdW cl sg) (fun B e _ => szW cl sg B e))

theorem raW_ok {κ : Type} (ar : κ → AriS BRec3) (pt : PFl → Prg) {cl : Bool} {p : MPos} (hp : (smwC cl).cls = clsP p) (sg : Bool) : BoxTestN (smwC cl) 4 sg (fun _ => True) (raW ar pt cl sg (clsP p)) (GoodN p) := by
  intro B h q x env envP h2 Q he henv hs R ok
  rcases R with y | y | y
  · exact raJ_ok ar pt (cl := cl) hp sg B h q x (trV env) (trPV B envP) h2 Q he (hold_trV Q henv) (sol_trV hs) y ok
  · exact good_unreal _ (zdW_ok hs Q henv y ok)
  · refine Or.inr (Or.inl ?_)
    have := szW_ok hs Q henv ok
    exact_mod_cast this

/-- one side of a line: the Bool of its tree -/
def naW {κ : Type} (ar : κ → AriS BRec3) (pt : PFl → Prg) (cl : Bool) (p : MPos) (L : Ln) (sg sw : Bool) (t : AT (RW κ) (Fl × Nat)) : Bool :=
  atB (DofV cl L) 4 (raW ar pt cl sg (clsP p)) (zmVW cl sg) zmK (rLo (DofV cl L)) (rHi (DofV cl L)) t (idA sw) (prL sw (rLo (DofV cl L))) (prL sw (rHi (DofV cl L)))

/-- **an accepted tree holds at every block of the finer set** -/
theorem side_W {κ : Type} (ar : κ → AriS BRec3) (pt : PFl → Prg) {cl : Bool} {p : MPos} (hp : cond cl 2 1 = clsP p) {L : Ln} (hL : okL L = true) {sg sw : Bool} {t0 : AT (RW κ) (Fl × Nat)} (h : naW ar pt cl p L sg sw t0 = true) :
    ∀ b ∈ GSetV (clsP p) L, GoodN p (sgB sg b) := by
  rintro b ⟨σ, ρ2, ρ3, τ, q, a2, Pv, e, s, d12, d13, d23, t, hσ, h2, h3, hq, ⟨p0, p1, p2⟩, hM, hl, ⟨na, ne, ns⟩, ht3, ⟨n0, n1, n2, n3, n4, n5⟩, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = xOf σ (ρ2 - ρ3) (ρ2 * (1 - τ)) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = zOfV σ a2 e s d12 d13 d23 t := ⟨_, rfl⟩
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
  have hzT : ∀ j < 6, (DofV cl L).toKDataA.inX (devqK (DofV cl L) x) j (z j) := by
    intro j hj
    refine tube_of_near cl hL hq hxq hj ?_
    rw [hz]; interval_cases j
    · exact n0
    · exact n1
    · exact n2
    · exact n3
    · exact n4
    · exact n5
  have e0 : ∀ t < 3, (DofV cl L).toKDataA.envR (devqK (DofV cl L) x) z t = (xOf σ (ρ2 - ρ3) (ρ2 * (1 - τ)) t : ℂ) := by
    intro t ht
    show (if t < 3 then ((((DofV cl L).pc t : ℤ) : ℝ) / ((SC : Int) : ℝ) + devqK (DofV cl L) x t : ℝ) else _ : ℂ) = _
    rw [if_pos ht, ← hx]; congr 1; unfold devqK; ring
  have e1 : ∀ j < 6, (DofV cl L).toKDataA.envR (devqK (DofV cl L) x) z (3 + j) = zOfV σ a2 e s d12 d13 d23 t j := by
    intro j hj
    show (if 3 + j < 3 then _ else if 3 + j < 3 + 6 then z (3 + j - 3) else 0 : ℂ) = _
    rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, hz]
  rw [← hp] at hl
  obtain ⟨hd, hF, hB⟩ := point_okV cl hσ h2 h3 hM hl na ne ns ht3 e0 e1
  rw [← hx] at hd hB
  rw [hB]
  exact side_af (C := smwC cl) (BL := blkGP (smwC cl)) (eU := 4) (D := DofV cl L) (L := LBof L) (by norm_num) sig4 rfl rfl (raW_ok ar pt hp sg) (zmW_sound cl sg _) good_unreal (sol_V cl hL sg (GoodN p))
    (fun y hy => inBx_rec (D := DofV cl L) rfl (by
      unfold boxInK
      rw [List.all_eq_true]; intro t ht
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      constructor
      · show ppr L t * 65536 - hpr L t * 65536 ≤ (ppr L t - hpr L t) * 65536; exact le_of_eq (by ring)
      · show (ppr L t + hpr L t) * 65536 ≤ ppr L t * 65536 + hpr L t * 65536; exact le_of_eq (by ring)) hy) (fun _ _ => trivial) h x z hd hb hzT hF

/-- **both sides close the finer set** -/
theorem inKW_W {κ κ' : Type} {ar : κ → AriS BRec3} {ar' : κ' → AriS BRec3} {pt pt' : PFl → Prg} (hEq : GBRest.EdgeClosed GBRest.EqCubesReg) {cl : Bool} {p : MPos} (hp : cond cl 2 1 = clsP p) {L : Ln} (hL : okL L = true) {wS wN : Bool} {tS : AT (RW κ) (Fl × Nat)} {tN : AT (RW κ') (Fl × Nat)}
    (hS : naW ar pt cl p L true wS tS = true) (hN : naW ar' pt' cl p L false wN tN = true) : RTHD1.InKW p (GSetV (clsP p) L) := by
  refine ⟨fun b hb => goodN_KW hEq (side_W ar pt hp hL hS b hb), fun b hb => ?_⟩
  have h := goodN_KW hEq (side_W ar' pt' hp hL hN _ (show K03HG.Cover.negBK b ∈ GSetV (clsP p) L from hb))
  rw [show sgB false (K03HG.Cover.negBK b) = b from negBK_negBK b] at h
  exact h

/-- **the set of the old line is closed** -/
theorem inKW_ofV {p : MPos} {cls : Fin 3} {L : Ln} {U Q K : Lt} {d0 d1 d3 : ℕ} {w : HV} (h : incV L (newV L U Q K d0 d1 d3) w = true) (H : RTHD1.InKW p (GSetV cls (newV L U Q K d0 d1 d3))) : RTHD1.InKW p (GSet cls L) :=
  ⟨fun _ hb => H.1 (gset_subV h hb), fun _ hb => H.2 (gset_subV h hb)⟩

end

end Q2SM

#print axioms Q2SM.raW_ok
#print axioms Q2SM.side_W
#print axioms Q2SM.inKW_W
#print axioms Q2SM.inKW_ofV
