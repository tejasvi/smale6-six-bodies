import Q2SM.SizeDV1

set_option autoImplicit false
set_option exponentiation.threshold 5000
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-!
# Q2SM.CloseV3 (pmQ2cells1, 2026-12-24; INPUT 3, hD, chart sml from sigma = 0): **TWO TREES WHOSE LEAVES MAY ALSO USE THE SIZE RULE WITH `rho2'` DIVIDED OUT** (`Q2SM.sizD`)

As `Q2SM.CloseV2` with the leaves `RJ = Q2AF.RK | Fl`: **`size_chartD`**, `szJ`, `raJ`, **`raJ_ok`**, `naJ`, **`side_J`**, **`inKW_J`**.  Standard axioms only. -/

namespace Q2SM

open U0AN U0AN.G C14HD PHCR KGP1.PB RKOMX HA1.GK HA1.GK.TM2 L8B.F1.Iv RK1.F3 RT0A.P384 WDL1 C143L1 GBQ1E1C VCHD DHFL WT1L GPH1 WKL1 F2HD RCLOC.EdgeW WCC1 F2NG GPH1.D35Bridge Q2AF

noncomputable section

/-- **the size facts of the block of a solution of chart sml, from the divided test** -/
theorem size_chartD {cl : Bool} {x : Nat → ℝ} {env : Nat → ℂ} (hs : SolGP (smlC cl) x env) {B : Bx} {h : Nat → Int} {q : Nat → ℝ} (Q : Pt B h q (smlP.sigx x) 1) {envP : Nat → PM} (henv : ∀ i, Hold q (envP i) (env i)) (sg : Bool) (F : Fl) (cc : Int) {κ : ℚ}
    (hκ : (κ : ℝ) ≤ 1) (hc : ((cc : Int) : ℝ) / ((SC : Int) : ℝ) * (1 - (κ : ℝ)) ≤ (κ : ℝ)) (ok : sizD B (inpGW B envP (smlG cl) sg) ⟨envP 1, 0, 0⟩ F cc = true) : SizeOKb (κ : ℝ) (sgB sg (blkGP (smlC cl) x env)) := by
  intro hR hIm hr5
  obtain ⟨K, hin⟩ := blk_facts (smlL cl) hs sg
  have hx3 : (blkGP (smlC cl) x env).x3 ≠ 0 := by cases sg <;> exact hR.2.2.2.2.2.2.1
  have H0 := chD_of_sol (smlC cl) hs hx3
  have H : F2HD.ChD (sgB sg (blkGP (smlC cl) x env)) (smlP.rho2p x) (smlP.rho3p x) ((smlC cl).a2p x env) ((smlC cl).Pp x env) ((smlC cl).ep x env) ((smlC cl).sp x env) (pick sg (-(smlC cl).d12p x env) ((smlC cl).d12p x env)) (pick sg (-(smlC cl).d13p x env) ((smlC cl).d13p x env))
      (pick sg (-(smlC cl).d23p x env) ((smlC cl).d23p x env)) := by
    cases sg with
    | true => exact H0
    | false => exact chD_neg (b := K03HG.Cover.negBK (blkGP (smlC cl) x env)) (by rw [K03HG.Cover.negBK_negBK]; exact H0)
  have h1 : WH (smlP.sigx x) 1 q ⟨envP 1, 0, 0⟩ (((x 1 : ℝ)) : ℂ) := by
    have h3 := wh_of (σ := smlP.sigx x) (r := 1) (henv 1)
    rwa [hs.2.1 1 (by norm_num)] at h3
  refine size_blkD H Q (i := inpGW B envP (smlG cl) sg) (a3 := -((smlC cl).Pp x env / ((smlP.rho3p x : ℝ) : ℂ))) (fun hRr => ?_) h1 rfl F cc hκ hc ok hR hIm hr5
  refine ⟨Complex.ofReal_ne_zero.mpr K.h2p.ne', Complex.ofReal_ne_zero.mpr K.h3p.ne', bm2_rel hRr, bm3_rel hRr K.com, K.g2, K.g3, fun p hp => ?_⟩
  have hi := inpGW_rel Q henv (smlG cl) sg
  rwa [hin p hp] at hi

/-- the leaves: all rules with relation K, or the size rule with `rho2'` divided out -/
abbrev RJ (κ : Type) := RK κ ⊕ Fl
/-- the size rule with `rho2'` divided out: body 5 has at most the share .2528 of the size -/
def szJ (c : ChG) (sg : Bool) (B : Bx) (e : Nat → PM) (F : Fl) : Bool := sizD B (inpGW B e c sg) ⟨e 1, 0, 0⟩ F 408979604775629049803099
def raJ {κ : Type} (ar : κ → AriS BRec3) (pt : PFl → Prg) (c : ChG) (sg : Bool) (cls : Fin 3) : Bx → (Nat → PM) → RJ κ → Bool := sumT (raK ar pt c sg cls) (szJ c sg)

theorem raJ_ok {κ : Type} (ar : κ → AriS BRec3) (pt : PFl → Prg) {cl : Bool} {p : MPos} (hp : (smlC cl).cls = clsP p) (sg : Bool) : BoxTestN (smlC cl) 4 sg (fun _ => True) (raJ ar pt (smlG cl) sg (clsP p)) (GoodN p) := by
  intro B h q x env envP h2 Q he henv hs R ok
  rcases R with y | y
  · exact raK_ok ar pt (smlL cl) hp sg B h q x env envP h2 Q he henv hs y ok
  · refine Or.inr (Or.inl ?_)
    have := size_chartD hs Q henv sg y 408979604775629049803099 (κ := 2528 / 10000) (by norm_num) (by rw [eSC]; norm_num) ok
    exact_mod_cast this

/-- one side of a line: the Bool of its tree -/
def naJ {κ : Type} (ar : κ → AriS BRec3) (pt : PFl → Prg) (cl : Bool) (p : MPos) (L : Ln) (sg sw : Bool) (t : AT (RJ κ) (Fl × Nat)) : Bool :=
  atB (Dof cl L) 4 (raJ ar pt (smlG cl) sg (clsP p)) (zmV (smlG cl) sg) zmK (rLo (Dof cl L)) (rHi (Dof cl L)) t (idA sw) (prL sw (rLo (Dof cl L))) (prL sw (rHi (Dof cl L)))

/-- **an accepted tree holds at every block of the finer set** -/
theorem side_J {κ : Type} (ar : κ → AriS BRec3) (pt : PFl → Prg) {cl : Bool} {p : MPos} (hp : cond cl 2 1 = clsP p) {L : Ln} (hL : okL L = true) {sg sw : Bool} {t : AT (RJ κ) (Fl × Nat)} (h : naJ ar pt cl p L sg sw t = true) :
    ∀ b ∈ GSet (clsP p) L, GoodN p (sgB sg b) := by
  rintro b ⟨σ, ρ2, ρ3, τ, q, a2, Pv, e, s, d12, d13, d23, hσ, h2, h3, hq, ⟨p0, p1, p2⟩, hM, hl, ⟨na, ne, ns⟩, ⟨n0, n1, n2, n3, n4, n5⟩, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = xOf σ (ρ2 - ρ3) (ρ2 * (1 - τ)) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = zOf σ a2 e s d12 d13 d23 := ⟨_, rfl⟩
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
  have hzT : ∀ j < 6, (Dof cl L).toKDataA.inX (devqK (Dof cl L) x) j (z j) := by
    intro j hj
    refine tube_of_near cl hL hq hxq hj ?_
    rw [hz]; interval_cases j
    · exact n0
    · exact n1
    · exact n2
    · exact n3
    · exact n4
    · exact n5
  have e0 : ∀ t < 3, (Dof cl L).toKDataA.envR (devqK (Dof cl L) x) z t = (xOf σ (ρ2 - ρ3) (ρ2 * (1 - τ)) t : ℂ) := by
    intro t ht
    show (if t < 3 then ((((Dof cl L).pc t : ℤ) : ℝ) / ((SC : Int) : ℝ) + devqK (Dof cl L) x t : ℝ) else _ : ℂ) = _
    rw [if_pos ht, ← hx]; congr 1; unfold devqK; ring
  have e1 : ∀ j < 6, (Dof cl L).toKDataA.envR (devqK (Dof cl L) x) z (3 + j) = zOf σ a2 e s d12 d13 d23 j := by
    intro j hj
    show (if 3 + j < 3 then _ else if 3 + j < 3 + 6 then z (3 + j - 3) else 0 : ℂ) = _
    rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, hz]
  rw [← hp] at hl
  obtain ⟨hd, hF, hB⟩ := point_ok cl hσ h2 h3 hM hl na ne ns e0 e1
  rw [← hx] at hd hB
  rw [hB]
  exact side_af (C := smlC cl) (BL := blkGP (smlC cl)) (eU := 4) (D := Dof cl L) (L := LBof L) (by norm_num) sig4 rfl rfl (raJ_ok ar pt hp sg) (zm_sound (smlL cl) sg _) good_unreal (sol_G cl hL sg (GoodN p))
    (fun y hy => inBx_rec (D := Dof cl L) rfl (by
      unfold boxInK
      rw [List.all_eq_true]; intro t ht
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      constructor
      · show ppr L t * 65536 - hpr L t * 65536 ≤ (ppr L t - hpr L t) * 65536; exact le_of_eq (by ring)
      · show (ppr L t + hpr L t) * 65536 ≤ ppr L t * 65536 + hpr L t * 65536; exact le_of_eq (by ring)) hy) (fun _ _ => trivial) h x z hd hb hzT hF

/-- **both sides close the finer set** -/
theorem inKW_J {κ κ' : Type} {ar : κ → AriS BRec3} {ar' : κ' → AriS BRec3} {pt pt' : PFl → Prg} (hEq : GBRest.EdgeClosed GBRest.EqCubesReg) {cl : Bool} {p : MPos} (hp : cond cl 2 1 = clsP p) {L : Ln} (hL : okL L = true) {wS wN : Bool} {tS : AT (RJ κ) (Fl × Nat)} {tN : AT (RJ κ') (Fl × Nat)}
    (hS : naJ ar pt cl p L true wS tS = true) (hN : naJ ar' pt' cl p L false wN tN = true) : RTHD1.InKW p (GSet (clsP p) L) := by
  refine ⟨fun b hb => goodN_KW hEq (side_J ar pt hp hL hS b hb), fun b hb => ?_⟩
  have h := goodN_KW hEq (side_J ar' pt' hp hL hN _ (show K03HG.Cover.negBK b ∈ GSet (clsP p) L from hb))
  rw [show sgB false (K03HG.Cover.negBK b) = b from negBK_negBK b] at h
  exact h

end

end Q2SM

#print axioms Q2SM.raJ_ok
#print axioms Q2SM.side_J
#print axioms Q2SM.inKW_J
