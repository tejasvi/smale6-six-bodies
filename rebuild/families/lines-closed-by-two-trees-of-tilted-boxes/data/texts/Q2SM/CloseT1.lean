import Q2SM.ChartT1

set_option autoImplicit false
set_option exponentiation.threshold 5000
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-!
# Q2SM.CloseT1 (pmQ2cells1, 2026-12-24; INPUT 3, hD, chart sml from sigma = 0, `d25 / sigma` small): **THE FINER SET `GSetT` CLOSED BY TWO TREES OF TILTED BOXES**

The trees contract in the six letters of `Q2SM.smtC`; at the leaves the letters of `Q2SM.smlC` are computed (`trP`, with one reciprocal `1 / t`) and the end tests of `Q2SM.CloseV3` are used as they are.
* `DofT cl L` (the start tube of a line, six equations `fT`), `trP`, `hold_tr`, `raT`, **`raT_ok`**, `zmVT`, `zmT_sound`, `naT`, **`side_T`**, **`inKW_T`**, **`inKW_negT`**.
Standard axioms only. -/

namespace Q2SM

open U0AN U0AN.G C14HD PHCR KGP1.PB RKOMX HA1.GK HA1.GK.TM2 L8B.F1.Iv RK1.F3 RT0A.P384 WDL1 C143L1 GBQ1E1C VCHD DHFL WT1L GPH1 WKL1 F2HD RCLOC.EdgeW WCC1 F2NG GPH1.D35Bridge Q2AF

noncomputable section

/-- the record of a line in the letters with the cube root -/
def DofT (cl : Bool) (L : Ln) : KDataT := { Dof cl L with F := fT cl }

/-- the packed letters with `1 / t` as number 9 -/
def exP (B : Bx) (e : Nat → PM) : Nat → PM := fun i => cond (Nat.beq i 9) (rcpM B.w B.hq (e 4)) (e i)
def tW3 : CE := .mul (.mul (.var 9) (.var 9)) (.var 9)
/-- the packed letters of `Q2SM.smlC` -/
def trP (B : Bx) (e : Nat → PM) : Nat → PM := fun i => cond (Nat.beq i 4) (evG B.w B.hq (exP B e) T.t3) (cond (Nat.beq i 5) (evG B.w B.hq (exP B e) (.mul T.B tW3)) (cond (Nat.beq i 6) (evG B.w B.hq (exP B e) (.mul T.k (.var 9)))
  (cond (Nat.beq i 8) (evG B.w B.hq (exP B e) (.mul T.r (.mul T.B tW3))) (e i))))

theorem beqF {i j : ℕ} (h : i ≠ j) : Nat.beq i j = false := by
  cases hh : Nat.beq i j with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true hh) h

theorem hold_tr {B : Bx} {h : Nat → Int} {q : Nat → ℝ} {σ r : ℝ} (Q : Pt B h q σ r) {envP : Nat → PM} {env : Nat → ℂ} (H : ∀ i, Hold q (envP i) (env i)) : ∀ i, Hold q (trP B envP i) (trE env i) := by
  obtain ⟨ex, hex⟩ : ∃ ex : ℕ → ℂ, ex = fun i => if i = 9 then (env 4)⁻¹ else env i := ⟨_, rfl⟩
  have hE : ∀ i, Hold q (exP B envP i) (ex i) := by
    intro i
    rw [hex]; beta_reduce
    unfold exP
    by_cases h9 : i = 9
    · subst h9; exact hold_rcp Q.fr (H 4)
    · rw [if_neg h9, show Nat.beq i 9 = false from beqF h9]; exact H i
  have x4 : ex 4 = env 4 := by rw [hex]; rfl
  have x5 : ex 5 = env 5 := by rw [hex]; rfl
  have x6 : ex 6 = env 6 := by rw [hex]; rfl
  have x8 : ex 8 = env 8 := by rw [hex]; rfl
  have x9 : ex 9 = (env 4)⁻¹ := by rw [hex]; rfl
  intro i
  match i with
  | 0 => exact H 0
  | 1 => exact H 1
  | 2 => exact H 2
  | 3 => exact H 3
  | 4 => have k := hold_ev Q.fr (exP B envP) ex hE T.t3
         have e : T.t3.eval ex = trE env 4 := by show ex 4 * ex 4 * ex 4 = _; rw [x4]; rfl
         rw [e] at k; exact k
  | 5 => have k := hold_ev Q.fr (exP B envP) ex hE (.mul T.B tW3)
         have e : (CE.mul T.B tW3).eval ex = trE env 5 := by show ex 5 * (ex 9 * ex 9 * ex 9) = _; rw [x5, x9]; rfl
         rw [e] at k; exact k
  | 6 => have k := hold_ev Q.fr (exP B envP) ex hE (.mul T.k (.var 9))
         have e : (CE.mul T.k (.var 9)).eval ex = trE env 6 := by show ex 6 * ex 9 = _; rw [x6, x9]; rfl
         rw [e] at k; exact k
  | 7 => exact H 7
  | 8 => have k := hold_ev Q.fr (exP B envP) ex hE (.mul T.r (.mul T.B tW3))
         have e : (CE.mul T.r (.mul T.B tW3)).eval ex = trE env 8 := by show ex 8 * (ex 5 * (ex 9 * ex 9 * ex 9)) = _; rw [x5, x8, x9]; rfl
         rw [e] at k; exact k
  | n + 9 => have e1 : trP B envP (n + 9) = envP (n + 9) := by
               unfold trP
               rw [beqF (show n + 9 ≠ 4 by omega), beqF (show n + 9 ≠ 5 by omega), beqF (show n + 9 ≠ 6 by omega), beqF (show n + 9 ≠ 8 by omega)]; rfl
             rw [e1]; exact H (n + 9)

/-- the end tests at the old letters -/
def raT {κ : Type} (ar : κ → AriS BRec3) (pt : PFl → Prg) (c : ChG) (sg : Bool) (cls : Fin 3) (B : Bx) (e : Nat → PM) (R : RJ κ) : Bool := raJ ar pt c sg cls B (trP B e) R
def zmVT (c : ChG) (sg : Bool) (B : Bx) (e : Nat → PM) (R : Fl × Nat) : PM := zmV c sg B (trP B e) R

theorem raT_ok {κ : Type} (ar : κ → AriS BRec3) (pt : PFl → Prg) {cl : Bool} {p : MPos} (hp : (smtC cl).cls = clsP p) (sg : Bool) : BoxTestN (smtC cl) 4 sg (fun _ => True) (raT ar pt (smlG cl) sg (clsP p)) (GoodN p) := by
  intro B h q x env envP h2 Q he henv hs R ok
  exact raJ_ok ar pt (cl := cl) hp sg B h q x (trE env) (trP B envP) h2 Q he (hold_tr Q henv) (sol_tr hs) R ok

theorem zmT_sound (cl : Bool) (sg : Bool) (Cond : (Nat → ℝ) → Prop) : ZSound (smtC cl) 4 sg Cond (zmVT (smlG cl) sg) zmK := by
  intro B h q x env envP h2 Q he henv hs R ok
  exact zm_sound (smlL cl) sg Cond B h q x (trE env) (trP B envP) h2 Q he (hold_tr Q henv) (sol_tr hs) R ok

theorem sol_T (cl : Bool) {L : Ln} (hL : okL L = true) (sg : Bool) (Good : RG.BK → Prop) : SolH (smtC cl) (blkGP (smtC cl)) (DofT cl L) (LBof L) sg Good := by
  intro x z hd hm hz h0
  have hb := box_mem.mp hm
  have e0 : ∀ t < 3, (DofT cl L).toKDataA.envR (devqK (DofT cl L) x) z t = (x t : ℂ) := by
    intro t ht
    show (if t < 3 then ((((DofT cl L).pc t : ℤ) : ℝ) / ((SC : Int) : ℝ) + devqK (DofT cl L) x t : ℝ) else _ : ℂ) = _
    rw [if_pos ht]; congr 1; unfold devqK; ring
  have e1 : ∀ j < 6, (DofT cl L).toKDataA.envR (devqK (DofT cl L) x) z (3 + j) = z j := by
    intro j hj
    show (if 3 + j < 3 then _ else if 3 + j < 3 + 6 then z (3 + j - 3) else 0 : ℂ) = _
    rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  have nA := ne_of_tube cl hL hb (j := 0) (by norm_num) (hz 0 (by norm_num))
  have nt := ne_of_tube cl hL hb (j := 1) (by norm_num) (hz 1 (by norm_num))
  have nB := ne_of_tube cl hL hb (j := 2) (by norm_num) (hz 2 (by norm_num))
  obtain ⟨E, hE⟩ : ∃ E, E = (DofT cl L).toKDataA.envR (devqK (DofT cl L) x) z := ⟨_, rfl⟩
  have E3 : E 3 ≠ 0 := by rw [hE, e1 0 (by norm_num)]; exact nA
  have E4 : E 4 ≠ 0 := by rw [hE, e1 1 (by norm_num)]; exact nt
  have E5 : E 5 ≠ 0 := by rw [hE, e1 2 (by norm_num)]; exact nB
  rw [← hE] at e0 h0 ⊢
  refine Or.inr ⟨⟨hd, e0, h0, ?_, ?_, ?_, ?_⟩, rfl⟩
  · exact conj_pos (mul_ne_zero E3 (mul_ne_zero (mul_ne_zero E4 E4) E4))
  · exact conj_pos E3
  · exact conj_pos (mul_ne_zero (mul_ne_zero E4 E4) E4)
  · exact conj_pos (mul_ne_zero E5 E4)

/-- one side of a line: the Bool of its tree -/
def naT {κ : Type} (ar : κ → AriS BRec3) (pt : PFl → Prg) (cl : Bool) (p : MPos) (L : Ln) (sg sw : Bool) (t : AT (RJ κ) (Fl × Nat)) : Bool :=
  atB (DofT cl L) 4 (raT ar pt (smlG cl) sg (clsP p)) (zmVT (smlG cl) sg) zmK (rLo (DofT cl L)) (rHi (DofT cl L)) t (idA sw) (prL sw (rLo (DofT cl L))) (prL sw (rHi (DofT cl L)))

/-- **an accepted tree holds at every block of the finer set** -/
theorem side_T {κ : Type} (ar : κ → AriS BRec3) (pt : PFl → Prg) {cl : Bool} {p : MPos} (hp : cond cl 2 1 = clsP p) {L : Ln} (hL : okL L = true) {sg sw : Bool} {t0 : AT (RJ κ) (Fl × Nat)} (h : naT ar pt cl p L sg sw t0 = true) :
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
  exact side_af (C := smtC cl) (BL := blkGP (smtC cl)) (eU := 4) (D := DofT cl L) (L := LBof L) (by norm_num) sig4 rfl rfl (raT_ok ar pt hp sg) (zmT_sound cl sg _) good_unreal (sol_T cl hL sg (GoodN p))
    (fun y hy => inBx_rec (D := DofT cl L) rfl (by
      unfold boxInK
      rw [List.all_eq_true]; intro t ht
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      constructor
      · show ppr L t * 65536 - hpr L t * 65536 ≤ (ppr L t - hpr L t) * 65536; exact le_of_eq (by ring)
      · show (ppr L t + hpr L t) * 65536 ≤ ppr L t * 65536 + hpr L t * 65536; exact le_of_eq (by ring)) hy) (fun _ _ => trivial) h x z hd hb hzT hF

/-- **both sides close the finer set** -/
theorem inKW_T {κ κ' : Type} {ar : κ → AriS BRec3} {ar' : κ' → AriS BRec3} {pt pt' : PFl → Prg} (hEq : GBRest.EdgeClosed GBRest.EqCubesReg) {cl : Bool} {p : MPos} (hp : cond cl 2 1 = clsP p) {L : Ln} (hL : okL L = true) {wS wN : Bool} {tS : AT (RJ κ) (Fl × Nat)} {tN : AT (RJ κ') (Fl × Nat)}
    (hS : naT ar pt cl p L true wS tS = true) (hN : naT ar' pt' cl p L false wN tN = true) : RTHD1.InKW p (GSetT (clsP p) L) := by
  refine ⟨fun b hb => goodN_KW hEq (side_T ar pt hp hL hS b hb), fun b hb => ?_⟩
  have h := goodN_KW hEq (side_T ar' pt' hp hL hN _ (show K03HG.Cover.negBK b ∈ GSetT (clsP p) L from hb))
  rw [show sgB false (K03HG.Cover.negBK b) = b from negBK_negBK b] at h
  exact h

/-- the same for the sign partner -/
theorem inKW_negT {p : MPos} {cls : Fin 3} {L : Ln} (h : RTHD1.InKW p (GSetT cls L)) : RTHD1.InKW p (GSetT cls (negLn L)) := by
  have e : K03HG.Cover.negSet (GSetT cls (negLn L)) = GSetT cls L := by rw [negSet_GSetT, negLn_negLn]
  exact ⟨by rw [← negSet_GSetT]; exact h.2, by rw [e]; exact h.1⟩

end

end Q2SM

#print axioms Q2SM.raT_ok
#print axioms Q2SM.side_T
#print axioms Q2SM.inKW_T
#print axioms Q2SM.inKW_negT
