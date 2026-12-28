import FZLT.BoxV4
import FWT3.TriG

set_option autoImplicit false
set_option linter.all false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

/-! # FZT3.BoxT1 (zc13h1b, 2026-12-24; input 33b, region A1): A BOX WITH THREE ZEROS FROM ONE BOOL

firstZG2's fast certificate (`FZLT.Dt.certX_ok`, exact dot products, any number of unknowns) and fast kill test (`FZLT.posF`) with the thirty unknowns of esc3Chart1's `FWT3.ChartG3`:
* `boxQ3`: small facts, side facts, certificate with `N = 30`;  * **`factsQ3`**: conclusion of `FWT3.box_facts3`;
* `boxT3`: the same with the kill test (33 registers);  * **`factsT3`**: conclusion of `FWT3.tri_facts` word for word (end of the proof = its text).
Namespace `FZT3.E`: the same with the certificate `certE` (one factor above `2 ^ 28`).  Standard axioms only. -/

noncomputable section

namespace FZT3

open Set Filter Topology MixHoTM.V0 MixHoTM.Sem PK2 PK2.RG NKTube NKTube.DC10 UTRS0M FWSG FWSG.Z FWSG.K C143CORNR.NK.ZeroPart
open GBC127A1.TP hiding mU
open NKTube.DC hiding rowZ
open MixHoTM.Eval MixHoTM.ChkE MixHoTM.KG MixHoTM.Chk MixHoTM.Kill MixTM5 MixTMKitsW192 FoldC1P.XGPos
open MixTMS hiding pk
open FWT3 FWT3.N3

section defs
variable (KM KM2 : PK) (tsYY : List (ℕ × ℕ × ℕ)) (nrm : Bool) (kz : ℕ) (pcs : List (List ((ℕ × ℕ × ℕ) × ℤ))) (parSt lamSt cenSt : List (List (ℕ × ℕ))) (ySt : List (List (List (ℕ × ℕ)))) (radN rinN : List ℕ)
  (cc hh : ℤ × ℤ × ℤ) (xs : List (List (ℕ × ℕ))) (body : List Ins) (outB : List ℕ) (prog2 : List Ins) (out2 : List ℕ) (nzB : List Ins) (nzO : List ℕ) (n : ℕ) (cs : List (ℤ × ℤ))

/-- the check of a box with three zeros, without the kill -/
def boxQ3 : Bool :=
  Bool.and (FZLT.smN pcs parSt cenSt cc hh 30) (Bool.and (PKL.sideL K10 pcs parSt lamSt cenSt 30 body outB) (FZLT.Dt.certX K10 KM nrm kz 10 6 96 FWSG.Ch.ts FWSG.Ch.tsY tsYY pcs parSt lamSt cenSt ySt radN rinN 30 prog2 out2))

/-- the small facts for the kill: `xs` = scale, number `mu` and radius -/
def smX3 : Bool := decide (lamSt.length = 0) && (decide (xs.length = 3) && (xs.all (fun l => decide (l.length = 1)) && xs.all (fun l => Nat.beq (l.getD 0 (0, 0)).2 0)))

/-- **the check of a box with three zeros and the kill** -/
def boxT3 : Bool :=
  Bool.and (boxQ3 KM tsYY nrm kz pcs parSt lamSt cenSt ySt radN rinN cc hh body outB prog2 out2) (Bool.and (smX3 lamSt xs)
    (FZLT.posF K10 KM2 6 96 FWSG.Ch.ts FWSG.Ch.tsY pcs (parSt ++ List.replicate 3 []) lamSt (cenSt ++ xs) (FWSG.K.radx 30 3 radN) 33 (PKL.buildProg1 33 nzB) ((List.range n).map (PKL.rowR1 33 nzO)) cs))
end defs

section facts
variable {KM KM2 : PK} {tsYY : List (ℕ × ℕ × ℕ)} {pcs : List (List ((ℕ × ℕ × ℕ) × ℤ))} {parSt lamSt cenSt : List (List (ℕ × ℕ))} {ySt : List (List (List (ℕ × ℕ)))} {radN rinN : List ℕ}
  {cc hh : ℤ × ℤ × ℤ} {xs : List (List (ℕ × ℕ))} {cs : List (ℤ × ℤ)}

structure Small3 (pcs : List (List ((ℕ × ℕ × ℕ) × ℤ))) (parSt cenSt : List (List (ℕ × ℕ))) (cc hh : ℤ × ℤ × ℤ) : Prop where
  shape : shapeOK 0 pcs = true
  par : parSt.length = 30
  pc : pcs = pcsOf cc hh
  pos : 0 < hh.1 ∧ 0 < hh.2.1 ∧ 0 < hh.2.2
  B : ∀ j < 30, parSt.getD j [] = []
  cl : cenSt.length = 30
  c1 : ∀ l < 30, (cenSt.getD l []).length = 1

theorem small3_of (h : FZLT.smN pcs parSt cenSt cc hh 30 = true) : Small3 pcs parSt cenSt cc hh := by
  unfold FZLT.smN at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h
  refine ⟨a1, a2, a3, a4, fun j hj => ?_, a6, fun l hl => ?_⟩
  · have hjl : j < parSt.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl, Option.getD_some]
    exact List.isEmpty_iff.mp (List.all_eq_true.mp a5 _ (List.getElem_mem hjl))
  · have hll : l < cenSt.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hll, Option.getD_some]
    exact of_decide_eq_true (List.all_eq_true.mp a7 _ (List.getElem_mem hll))

/-- **a box with three zeros** (conclusion of `FWT3.box_facts3`) -/
theorem factsQ3 {K : KD} {k2 : K2 K} {k : K3 K k2} {J : ℕ} {C : CD} {body : List Ins} {outB : List ℕ} {prog2 : List Ins} {out2 : List ℕ} {mp : ℕ}
    (ch : ChartK3 k J C body outB prog2 out2 mp) (k1 : FZLT.KitY KM tsYY) (nrm : Bool) (kz : ℕ) (h : boxQ3 KM tsYY nrm kz pcs parSt lamSt cenSt ySt radN rinN cc hh body outB prog2 out2 = true) :
    OKC (TOf3 body outB pcs parSt lamSt cenSt radN) cc hh ∧ LocP (TOf3 body outB pcs parSt lamSt cenSt radN) rinN ∧ BoxK3 k J C (TOf3 body outB pcs parSt lamSt cenSt radN) := by
  unfold boxQ3 at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨b1, h1, b3⟩ := h
  have s := small3_of b1
  obtain ⟨p1, p2, p3, p4, p5⟩ := PKL.side_facts h1
  have tl := fun q => FZLT.Dt.certX_ok K10_lok k1.ok.lok PKL.Fast.kitF_K10 k1.ok.kf k1.ok.w k1.ok.S k1.tK k1.tM k1.sz k1.nd (FZLT.room 30 (by norm_num)) ch.cse ch.wf ch.out h1 b3 q
  have ho : (TOf3 body outB pcs parSt lamSt cenSt radN).OK :=
    { shape := s.shape
      hpar := s.par
      hk := p4
      hwf := ch.wf
      tube := fun q => by
        obtain ⟨y, a1, a2, a3, a4⟩ := (tl q).1
        exact ⟨y, a1, a2, a3, a4⟩ }
  have hsg : ∀ l < 30, sgdSt K10 96 FWSG.Ch.ts (cenSt.getD l []) = true := hsgd_of_cenL1 (TOf3 body outB pcs parSt lamSt cenSt radN) hMF (FZLT.cenL1_true cenSt)
  have hoc : OKC (TOf3 body outB pcs parSt lamSt cenSt radN) cc hh :=
    { ok := ho
      hpcs := s.pc
      hpos := s.pos
      hB := s.B
      hcen1 := s.c1
      hsgd := hsg }
  have hloc : LocP (TOf3 body outB pcs parSt lamSt cenSt radN) rinN := fun q y hb hz => (tl q).2 y hb hz
  exact ⟨hoc, hloc, ⟨ch.ok, ch.hσ, hoc.ok, rfl, ch.row, fun a ha b hb' e za zb => PTube1.fiber_unique_okc _ hoc a b ha hb' e za zb⟩⟩

/-- the signs of the kill over the tube, fast evaluator in a small kit (`FWSG.K.pos_of` with `posF`) -/
theorem pos_of3 (k2 : FZLT.KitOK KM2) {body : List Ins} {outB : List ℕ} (h3 : pcs.length = 3) (hin : ∀ i < pcs.length, inMF K10 (pcs.getD i []) = true)
    (hpar : parSt.length = 30) (hB : ∀ j < 30, parSt.getD j [] = []) (hlam : lamSt.length = 0) (hcl : cenSt.length = 30) (hxs : xs.length = 3) (hcen1 : ∀ l < 33, ((cenSt ++ xs).getD l []).length = 1)
    (hsgd : ∀ l < 33, sgdSt K10 96 FWSG.Ch.ts ((cenSt ++ xs).getD l []) = true) (hp0 : ∀ i < 3, ∀ e ∈ decFields 96 FWSG.Ch.ts ((xs.getD i []).getD 0 (0, 0)).2, e.2 = 0)
    {nzB : List Ins} {nzO : List ℕ} {n : ℕ} (hwf : wfB (33 + 3) nzB = true) (hout : ∀ i < n, nzO.getD i 0 < 33 + 3 + nzB.length) (hpr : ProgOK (PK2.buildProg1 33 nzB))
    (ht : FZLT.posF K10 KM2 6 96 FWSG.Ch.ts FWSG.Ch.tsY pcs (parSt ++ List.replicate 3 []) lamSt (cenSt ++ xs) (FWSG.K.radx 30 3 radN) 33 (PKL.buildProg1 33 nzB) ((List.range n).map (PKL.rowR1 33 nzO)) cs = true) :
    ∀ c ∈ (TOf3 body outB pcs parSt lamSt cenSt radN).Tc, ∃ x' : ℕ → ℂ, (∀ j < 30, x' j = c.2 j) ∧ (∀ i < 3, ∃ r : ℝ, x' (30 + i) = ((r : ℝ) : ℂ)) ∧ ∀ i < n, 0 < (chartRow 33 nzB nzO x' c.1 i).re := by
  have hN0 : (TOf3 body outB pcs parSt lamSt cenSt radN).N = 30 := rfl
  have hN : (FWSG.K.TX (TOf3 body outB pcs parSt lamSt cenSt radN) xs).N = 30 + xs.length := rfl
  have hN2 : (FWSG.K.TX (TOf3 body outB pcs parSt lamSt cenSt radN) xs).N = 33 := by rw [hN, hxs]
  have hq : ∀ (q : ℕ → ℝ) (y : ℕ → ℂ), (FWSG.K.TX (TOf3 body outB pcs parSt lamSt cenSt radN) xs).box q y → ∀ i < n,
      0 < (chartRow (FWSG.K.TX (TOf3 body outB pcs parSt lamSt cenSt radN) xs).N nzB nzO (Xv1 (FWSG.K.TX (TOf3 body outB pcs parSt lamSt cenSt radN) xs).N ((FWSG.K.TX (TOf3 body outB pcs parSt lamSt cenSt radN) xs).env q y))
        ((FWSG.K.TX (TOf3 body outB pcs parSt lamSt cenSt radN) xs).env q y) i).re := by
    intro q y hy i hi
    rw [PKL.buildProg1_eq] at ht
    have r := FZLT.tube_pos1F K10 KM2 K10_lok k2.lok k2.kf k2.w k2.S rfl 6 96 FWSG.Ch.ts FWSG.Ch.tsY pcs (parSt ++ List.replicate 3 []) lamSt (cenSt ++ xs) (FWSG.K.radx 30 3 radN) 33 body outB nzB nzO hin
      (by rw [h3, List.length_append, hpar, hlam, List.length_replicate]) n hwf hout hpr cs ht q
    revert y
    show ∀ y, (FWSG.K.TX (TOf3 body outB pcs parSt lamSt cenSt radN) xs).box q y → _
    unfold FWSG.K.TX
    simp only [hN0]
    rw [hxs]
    intro y hy
    exact r y hy i hi
  have hre := (FWSG.K.TX (TOf3 body outB pcs parSt lamSt cenSt radN) xs).re_on_Tc nzB nzO (by rw [hN2]; exact hwf) n hq
  intro c hc
  obtain ⟨c', hc', c1, c2, q, c10⟩ := FWSG.K.pointx (T := TOf3 body outB pcs parSt lamSt cenSt radN) (xs := xs) h3 hpar hB hcl hc
  refine ⟨c'.2, c2, fun i hi => ⟨((FWSG.K.TX (TOf3 body outB pcs parSt lamSt cenSt radN) xs).cen q ((TOf3 body outB pcs parSt lamSt cenSt radN).N + i)).re, ?_⟩, fun i hi => ?_⟩
  · have hi' : i < xs.length := by rw [hxs]; exact hi
    have e0 : c'.2 (30 + i) = (FWSG.K.TX (TOf3 body outB pcs parSt lamSt cenSt radN) xs).cen q ((TOf3 body outB pcs parSt lamSt cenSt radN).N + i) := c10 i hi'
    rw [e0]
    have him := FWSG.K.datx_real (T := TOf3 body outB pcs parSt lamSt cenSt radN) (xs := xs) hcl (by rw [hN0, hxs]; exact hcen1) (by rw [hN0, hxs]; exact hsgd) (by rw [hxs]; exact hp0) q hi'
    apply Complex.ext <;> simp [him]
  · have k := hre c' hc' i hi
    rw [hN2, c1] at k
    exact k

/-- **a box with three zeros and its kill** (conclusion of `FWT3.tri_facts`) -/
theorem factsT3 {K : KD} {k2 : K2 K} {k : K3 K k2} {J : ℕ} {C : CD} {O : KO K} {Fk : KF O} {F3 : KF3 Fk} {body : List Ins} {outB : List ℕ} {prog2 : List Ins} {out2 : List ℕ} {mp : ℕ} {nzB : List Ins} {nzO : List ℕ}
    (ch : ChartG3 k J F3 C body outB prog2 out2 mp nzB nzO) (k1 : FZLT.KitY KM tsYY) (kk : FZLT.KitOK KM2) (nrm : Bool) (kz : ℕ)
    (h : boxT3 KM KM2 tsYY nrm kz pcs parSt lamSt cenSt ySt radN rinN cc hh xs body outB prog2 out2 nzB nzO (O.n + 32) cs = true) :
    OKC (TOf3 body outB pcs parSt lamSt cenSt radN) cc hh ∧ LocP (TOf3 body outB pcs parSt lamSt cenSt radN) rinN ∧ BoxK3 k J C (TOf3 body outB pcs parSt lamSt cenSt radN) ∧
      ∀ (ρ : Fin 3 → ℝ) (u : Fin 10 → ℂ) (x : ℕ → ℂ), (ρ, x) ∈ Z3 J (ZK C (TOf3 body outB pcs parSt lamSt cenSt radN)) → K.Rel x u → Z10 ρ u → TriHoldQ (ρ, u) := by
  unfold boxT3 at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hQ, hX, hkill⟩ := h
  obtain ⟨hoc, hloc, hbx⟩ := factsQ3 ch.toChartK3 k1 nrm kz hQ
  unfold boxQ3 at hQ
  simp only [Bool.and_eq_true] at hQ
  obtain ⟨b1, h1, -⟩ := hQ
  have s := small3_of b1
  obtain ⟨-, p2, -, -, -⟩ := PKL.side_facts h1
  unfold smX3 at hX
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hX
  obtain ⟨hlam, hxs, x3, x5⟩ := hX
  have hcl := s.cl
  have hcen1 : ∀ l < 33, ((cenSt ++ xs).getD l []).length = 1 := by
    intro l hl
    rcases Nat.lt_or_ge l 30 with h20 | h20
    · rw [List.getD_append _ _ _ _ (by rw [hcl]; exact h20)]; exact s.c1 l h20
    · rw [List.getD_append_right _ _ _ _ (by rw [hcl]; exact h20), hcl]
      have hx : l - 30 < xs.length := by rw [hxs]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, Option.getD_some]
      exact of_decide_eq_true (List.all_eq_true.mp x3 _ (List.getElem_mem hx))
  have hp0 : ∀ i < 3, ∀ e ∈ decFields 96 FWSG.Ch.ts ((xs.getD i []).getD 0 (0, 0)).2, e.2 = 0 := by
    intro i hi e he
    have hx : i < xs.length := by rw [hxs]; exact hi
    have hm : xs.getD i [] ∈ xs := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, Option.getD_some]; exact List.getElem_mem hx
    exact of_decide_eq_true (List.all_eq_true.mp (FZLT.zero_all (List.all_eq_true.mp x5 _ hm)) e he)
  have hall : ∀ l < 33, sgdSt K10 96 FWSG.Ch.ts ((cenSt ++ xs).getD l []) = true :=
    hsgd_of_cenL1 ({TOf3 body outB pcs parSt lamSt cenSt radN with N := 33, cenSt := cenSt ++ xs} : PTube1) hMF (FZLT.cenL1_true (cenSt ++ xs))
  have hps := pos_of3 (body := body) (outB := outB) (radN := radN) kk (shape_facts s.shape).1 p2 s.par s.B hlam hcl hxs hcen1 hall hp0 ch.kwf ch.kout ch.kpr hkill
  -- from here on the text of `FWT3.tri_facts`
  refine ⟨hoc, hloc, hbx, tri_kill (O := O) fun ρ y hy => ?_⟩
  have hc : 0 < Real.exp (∑ k, (C.E 0 k : ℝ) * C.ly ρ k) := Real.exp_pos _
  have eM : C.M (C.psi ρ) = fun i => ((Real.exp (∑ k, (C.E 0 k : ℝ) * C.ly ρ k) : ℝ) : ℂ) * mU ρ (K.σ i) := by
    funext i; unfold CD.M; rw [Mm_psi C ch.ok hy.1.1 (C.σ i), Mm_real C ρ 0, ch.hσ]
  obtain ⟨y', hy1, hy2, hy3⟩ := hps _ hy.2.1
  obtain ⟨φ, hφ⟩ := hy2 0 (by norm_num)
  obtain ⟨μ, hμ⟩ := hy2 1 (by norm_num)
  obtain ⟨r, hr⟩ := hy2 2 (by norm_num)
  have hyy : ∀ j < 30, y' j = y j := fun j hj => hy1 j hj
  have hout : ∀ i < O.n + 32, 0 < (pk3 F3 (fun j => ((φ : ℝ) : ℂ) * ((φ : ℝ) : ℂ) * C.M (C.psi ρ) j) (qx3 (cOf y) (vOf J y) (wOf J y)) (y 28) (y 29) ((μ : ℝ) : ℂ) ((r : ℝ) : ℂ) i).re := fun i hi => by
    have a := hy3 i hi
    rw [ch.krow _ _ i hi, cOf_congr hyy, vOf_congr hyy, wOf_congr hyy, hyy 28 (by norm_num), hyy 29 (by norm_num)] at a
    have e0 : y' 30 = ((φ : ℝ) : ℂ) := hφ
    have e1 : y' 31 = ((μ : ℝ) : ℂ) := hμ
    have e2 : y' 32 = ((r : ℝ) : ℂ) := hr
    rw [e0, e1, e2] at a
    exact a
  -- the scale is not zero
  have hφ0 : φ ≠ 0 := by
    intro e
    have a0 := hout (O.n + 0) (by omega)
    have a1 := hout (O.n + 1) (by omega)
    have z : (fun j => ((φ : ℝ) : ℂ) * ((φ : ℝ) : ℂ) * C.M (C.psi ρ) j) = fun _ => (0 : ℂ) := by funext j; rw [e]; simp
    have n0 : ¬ O.n + 0 < O.n := by omega
    have n1 : ¬ O.n + 1 < O.n := by omega
    have n0' : O.n + 0 < O.n + 8 := by omega
    have n1' : O.n + 1 < O.n + 8 := by omega
    have m0 : O.n + 0 - O.n = 0 := by omega
    have m1 : O.n + 1 - O.n = 1 := by omega
    rw [z] at a0 a1
    unfold pk3 at a0 a1
    simp only [n0, n1, n0', n1', m0, m1, ite_false, ite_true] at a0 a1
    exact oct_ne a0 a1 (by rw [Fk.zer]; ring)
  -- the radius is not zero
  have hr0 : r ≠ 0 := by
    intro e
    have a0 := hout (O.n + 16 + 0) (by omega)
    have a1 := hout (O.n + 16 + 1) (by omega)
    have n0 : ¬ O.n + 16 + 0 < O.n := by omega
    have n1 : ¬ O.n + 16 + 1 < O.n := by omega
    have n0' : ¬ O.n + 16 + 0 < O.n + 8 := by omega
    have n1' : ¬ O.n + 16 + 1 < O.n + 8 := by omega
    have q0 : ¬ O.n + 16 + 0 < O.n + 16 := by omega
    have q1 : ¬ O.n + 16 + 1 < O.n + 16 := by omega
    have q0' : O.n + 16 + 0 < O.n + 24 := by omega
    have q1' : O.n + 16 + 1 < O.n + 24 := by omega
    have m0 : O.n + 16 + 0 - (O.n + 16) = 0 := by omega
    have m1 : O.n + 16 + 1 - (O.n + 16) = 1 := by omega
    unfold pk3 at a0 a1
    simp only [n0, n1, n0', n1', q0, q1, q0', q1', m0, m1, ite_false, ite_true] at a0 a1
    exact oct_ne a0 a1 (by rw [e]; simp)
  have hra : 0 < |r| := abs_pos.mpr hr0
  have hout' : ∀ i < O.n + 32, 0 < (pk3 F3 (fun j => ((φ : ℝ) : ℂ) * ((φ : ℝ) : ℂ) * C.M (C.psi ρ) j) (qx3 (cOf y) (vOf J y) (wOf J y)) (y 28) (y 29) ((μ : ℝ) : ℂ) ((|r| : ℝ) : ℂ) i).re := by
    intro i hi
    have a := hout i hi
    rcases abs_choice r with e | e
    · rw [e]; exact a
    · rw [e]; push_cast; rw [pk3_neg]; exact a
  have hc' : 0 < φ ^ 2 * Real.exp (∑ k, (C.E 0 k : ℝ) * C.ly ρ k) := by positivity
  have eM' : (fun j => ((φ : ℝ) : ℂ) * ((φ : ℝ) : ℂ) * C.M (C.psi ρ) j) = fun i => ((φ ^ 2 * Real.exp (∑ k, (C.E 0 k : ℝ) * C.ly ρ k) : ℝ) : ℂ) * mU ρ (K.σ i) := by
    funext j; rw [eM]; push_cast; ring
  obtain ⟨s', hs, hS⟩ := Fk.pos hy.1.1 hc'
  refine ⟨_, hc', fun t ht i hi => ?_⟩
  have hf := pk3_sound F3 (x := qx3 (cOf y) (vOf J y) (wOf J y)) (P := y 28) (Q := y 29) (μ := μ) (ρ := |r|) hs hra (by rw [eM']; exact hS) hout' ht i hi
  rw [← eM']
  exact hf

end facts

end FZT3

namespace FZT3.E

open Set Filter Topology MixHoTM.V0 MixHoTM.Sem PK2 PK2.RG NKTube NKTube.DC10 UTRS0M FWSG FWSG.Z FWSG.K C143CORNR.NK.ZeroPart
open GBC127A1.TP hiding mU
open NKTube.DC hiding rowZ
open MixHoTM.Eval MixHoTM.ChkE MixHoTM.KG MixHoTM.Chk MixHoTM.Kill MixTM5 MixTMKitsW192 FoldC1P.XGPos
open MixTMS hiding pk
open FWT3 FWT3.N3

section defs
variable (KM KM2 : PK) (tsYY : List (ℕ × ℕ × ℕ)) (nrm : Bool) (kz : ℕ) (pcs : List (List ((ℕ × ℕ × ℕ) × ℤ))) (parSt lamSt cenSt : List (List (ℕ × ℕ))) (ySt : List (List (List (ℕ × ℕ)))) (radN rinN : List ℕ)
  (cc hh : ℤ × ℤ × ℤ) (xs : List (List (ℕ × ℕ))) (body : List Ins) (outB : List ℕ) (prog2 : List Ins) (out2 : List ℕ) (nzB : List Ins) (nzO : List ℕ) (n : ℕ) (cs : List (ℤ × ℤ))

/-- the check of a box with three zeros, without the kill -/
def boxQ3 : Bool :=
  Bool.and (FZLT.smN pcs parSt cenSt cc hh 30) (Bool.and (PKL.sideL K10 pcs parSt lamSt cenSt 30 body outB) (FZLT.Dt.certE K10 KM nrm kz 10 6 96 FWSG.Ch.ts FWSG.Ch.tsY tsYY pcs parSt lamSt cenSt ySt radN rinN 30 prog2 out2))

/-- the small facts for the kill: `xs` = scale, number `mu` and radius -/
def smX3 : Bool := decide (lamSt.length = 0) && (decide (xs.length = 3) && (xs.all (fun l => decide (l.length = 1)) && xs.all (fun l => Nat.beq (l.getD 0 (0, 0)).2 0)))

/-- **the check of a box with three zeros and the kill** -/
def boxT3 : Bool :=
  Bool.and (boxQ3 KM tsYY nrm kz pcs parSt lamSt cenSt ySt radN rinN cc hh body outB prog2 out2) (Bool.and (smX3 lamSt xs)
    (FZLT.posF K10 KM2 6 96 FWSG.Ch.ts FWSG.Ch.tsY pcs (parSt ++ List.replicate 3 []) lamSt (cenSt ++ xs) (FWSG.K.radx 30 3 radN) 33 (PKL.buildProg1 33 nzB) ((List.range n).map (PKL.rowR1 33 nzO)) cs))
end defs

section facts
variable {KM KM2 : PK} {tsYY : List (ℕ × ℕ × ℕ)} {pcs : List (List ((ℕ × ℕ × ℕ) × ℤ))} {parSt lamSt cenSt : List (List (ℕ × ℕ))} {ySt : List (List (List (ℕ × ℕ)))} {radN rinN : List ℕ}
  {cc hh : ℤ × ℤ × ℤ} {xs : List (List (ℕ × ℕ))} {cs : List (ℤ × ℤ)}

structure Small3 (pcs : List (List ((ℕ × ℕ × ℕ) × ℤ))) (parSt cenSt : List (List (ℕ × ℕ))) (cc hh : ℤ × ℤ × ℤ) : Prop where
  shape : shapeOK 0 pcs = true
  par : parSt.length = 30
  pc : pcs = pcsOf cc hh
  pos : 0 < hh.1 ∧ 0 < hh.2.1 ∧ 0 < hh.2.2
  B : ∀ j < 30, parSt.getD j [] = []
  cl : cenSt.length = 30
  c1 : ∀ l < 30, (cenSt.getD l []).length = 1

theorem small3_of (h : FZLT.smN pcs parSt cenSt cc hh 30 = true) : Small3 pcs parSt cenSt cc hh := by
  unfold FZLT.smN at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h
  refine ⟨a1, a2, a3, a4, fun j hj => ?_, a6, fun l hl => ?_⟩
  · have hjl : j < parSt.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl, Option.getD_some]
    exact List.isEmpty_iff.mp (List.all_eq_true.mp a5 _ (List.getElem_mem hjl))
  · have hll : l < cenSt.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hll, Option.getD_some]
    exact of_decide_eq_true (List.all_eq_true.mp a7 _ (List.getElem_mem hll))

/-- **a box with three zeros** (conclusion of `FWT3.box_facts3`) -/
theorem factsQ3 {K : KD} {k2 : K2 K} {k : K3 K k2} {J : ℕ} {C : CD} {body : List Ins} {outB : List ℕ} {prog2 : List Ins} {out2 : List ℕ} {mp : ℕ}
    (ch : ChartK3 k J C body outB prog2 out2 mp) (k1 : FZLT.KitY KM tsYY) (nrm : Bool) (kz : ℕ) (h : boxQ3 KM tsYY nrm kz pcs parSt lamSt cenSt ySt radN rinN cc hh body outB prog2 out2 = true) :
    OKC (TOf3 body outB pcs parSt lamSt cenSt radN) cc hh ∧ LocP (TOf3 body outB pcs parSt lamSt cenSt radN) rinN ∧ BoxK3 k J C (TOf3 body outB pcs parSt lamSt cenSt radN) := by
  unfold boxQ3 at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨b1, h1, b3⟩ := h
  have s := small3_of b1
  obtain ⟨p1, p2, p3, p4, p5⟩ := PKL.side_facts h1
  have tl := fun q => FZLT.Dt.certE_ok K10_lok k1.ok.lok PKL.Fast.kitF_K10 k1.ok.kf k1.ok.w k1.ok.S k1.tK k1.tM k1.sz k1.nd (FZLT.E.room 30 (by norm_num)) ch.cse ch.wf ch.out h1 b3 q
  have ho : (TOf3 body outB pcs parSt lamSt cenSt radN).OK :=
    { shape := s.shape
      hpar := s.par
      hk := p4
      hwf := ch.wf
      tube := fun q => by
        obtain ⟨y, a1, a2, a3, a4⟩ := (tl q).1
        exact ⟨y, a1, a2, a3, a4⟩ }
  have hsg : ∀ l < 30, sgdSt K10 96 FWSG.Ch.ts (cenSt.getD l []) = true := hsgd_of_cenL1 (TOf3 body outB pcs parSt lamSt cenSt radN) hMF (FZLT.cenL1_true cenSt)
  have hoc : OKC (TOf3 body outB pcs parSt lamSt cenSt radN) cc hh :=
    { ok := ho
      hpcs := s.pc
      hpos := s.pos
      hB := s.B
      hcen1 := s.c1
      hsgd := hsg }
  have hloc : LocP (TOf3 body outB pcs parSt lamSt cenSt radN) rinN := fun q y hb hz => (tl q).2 y hb hz
  exact ⟨hoc, hloc, ⟨ch.ok, ch.hσ, hoc.ok, rfl, ch.row, fun a ha b hb' e za zb => PTube1.fiber_unique_okc _ hoc a b ha hb' e za zb⟩⟩

/-- the signs of the kill over the tube, fast evaluator in a small kit (`FWSG.K.pos_of` with `posF`) -/
theorem pos_of3 (k2 : FZLT.KitOK KM2) {body : List Ins} {outB : List ℕ} (h3 : pcs.length = 3) (hin : ∀ i < pcs.length, inMF K10 (pcs.getD i []) = true)
    (hpar : parSt.length = 30) (hB : ∀ j < 30, parSt.getD j [] = []) (hlam : lamSt.length = 0) (hcl : cenSt.length = 30) (hxs : xs.length = 3) (hcen1 : ∀ l < 33, ((cenSt ++ xs).getD l []).length = 1)
    (hsgd : ∀ l < 33, sgdSt K10 96 FWSG.Ch.ts ((cenSt ++ xs).getD l []) = true) (hp0 : ∀ i < 3, ∀ e ∈ decFields 96 FWSG.Ch.ts ((xs.getD i []).getD 0 (0, 0)).2, e.2 = 0)
    {nzB : List Ins} {nzO : List ℕ} {n : ℕ} (hwf : wfB (33 + 3) nzB = true) (hout : ∀ i < n, nzO.getD i 0 < 33 + 3 + nzB.length) (hpr : ProgOK (PK2.buildProg1 33 nzB))
    (ht : FZLT.posF K10 KM2 6 96 FWSG.Ch.ts FWSG.Ch.tsY pcs (parSt ++ List.replicate 3 []) lamSt (cenSt ++ xs) (FWSG.K.radx 30 3 radN) 33 (PKL.buildProg1 33 nzB) ((List.range n).map (PKL.rowR1 33 nzO)) cs = true) :
    ∀ c ∈ (TOf3 body outB pcs parSt lamSt cenSt radN).Tc, ∃ x' : ℕ → ℂ, (∀ j < 30, x' j = c.2 j) ∧ (∀ i < 3, ∃ r : ℝ, x' (30 + i) = ((r : ℝ) : ℂ)) ∧ ∀ i < n, 0 < (chartRow 33 nzB nzO x' c.1 i).re := by
  have hN0 : (TOf3 body outB pcs parSt lamSt cenSt radN).N = 30 := rfl
  have hN : (FWSG.K.TX (TOf3 body outB pcs parSt lamSt cenSt radN) xs).N = 30 + xs.length := rfl
  have hN2 : (FWSG.K.TX (TOf3 body outB pcs parSt lamSt cenSt radN) xs).N = 33 := by rw [hN, hxs]
  have hq : ∀ (q : ℕ → ℝ) (y : ℕ → ℂ), (FWSG.K.TX (TOf3 body outB pcs parSt lamSt cenSt radN) xs).box q y → ∀ i < n,
      0 < (chartRow (FWSG.K.TX (TOf3 body outB pcs parSt lamSt cenSt radN) xs).N nzB nzO (Xv1 (FWSG.K.TX (TOf3 body outB pcs parSt lamSt cenSt radN) xs).N ((FWSG.K.TX (TOf3 body outB pcs parSt lamSt cenSt radN) xs).env q y))
        ((FWSG.K.TX (TOf3 body outB pcs parSt lamSt cenSt radN) xs).env q y) i).re := by
    intro q y hy i hi
    rw [PKL.buildProg1_eq] at ht
    have r := FZLT.tube_pos1F K10 KM2 K10_lok k2.lok k2.kf k2.w k2.S rfl 6 96 FWSG.Ch.ts FWSG.Ch.tsY pcs (parSt ++ List.replicate 3 []) lamSt (cenSt ++ xs) (FWSG.K.radx 30 3 radN) 33 body outB nzB nzO hin
      (by rw [h3, List.length_append, hpar, hlam, List.length_replicate]) n hwf hout hpr cs ht q
    revert y
    show ∀ y, (FWSG.K.TX (TOf3 body outB pcs parSt lamSt cenSt radN) xs).box q y → _
    unfold FWSG.K.TX
    simp only [hN0]
    rw [hxs]
    intro y hy
    exact r y hy i hi
  have hre := (FWSG.K.TX (TOf3 body outB pcs parSt lamSt cenSt radN) xs).re_on_Tc nzB nzO (by rw [hN2]; exact hwf) n hq
  intro c hc
  obtain ⟨c', hc', c1, c2, q, c10⟩ := FWSG.K.pointx (T := TOf3 body outB pcs parSt lamSt cenSt radN) (xs := xs) h3 hpar hB hcl hc
  refine ⟨c'.2, c2, fun i hi => ⟨((FWSG.K.TX (TOf3 body outB pcs parSt lamSt cenSt radN) xs).cen q ((TOf3 body outB pcs parSt lamSt cenSt radN).N + i)).re, ?_⟩, fun i hi => ?_⟩
  · have hi' : i < xs.length := by rw [hxs]; exact hi
    have e0 : c'.2 (30 + i) = (FWSG.K.TX (TOf3 body outB pcs parSt lamSt cenSt radN) xs).cen q ((TOf3 body outB pcs parSt lamSt cenSt radN).N + i) := c10 i hi'
    rw [e0]
    have him := FWSG.K.datx_real (T := TOf3 body outB pcs parSt lamSt cenSt radN) (xs := xs) hcl (by rw [hN0, hxs]; exact hcen1) (by rw [hN0, hxs]; exact hsgd) (by rw [hxs]; exact hp0) q hi'
    apply Complex.ext <;> simp [him]
  · have k := hre c' hc' i hi
    rw [hN2, c1] at k
    exact k

/-- **a box with three zeros and its kill** (conclusion of `FWT3.tri_facts`) -/
theorem factsT3 {K : KD} {k2 : K2 K} {k : K3 K k2} {J : ℕ} {C : CD} {O : KO K} {Fk : KF O} {F3 : KF3 Fk} {body : List Ins} {outB : List ℕ} {prog2 : List Ins} {out2 : List ℕ} {mp : ℕ} {nzB : List Ins} {nzO : List ℕ}
    (ch : ChartG3 k J F3 C body outB prog2 out2 mp nzB nzO) (k1 : FZLT.KitY KM tsYY) (kk : FZLT.KitOK KM2) (nrm : Bool) (kz : ℕ)
    (h : boxT3 KM KM2 tsYY nrm kz pcs parSt lamSt cenSt ySt radN rinN cc hh xs body outB prog2 out2 nzB nzO (O.n + 32) cs = true) :
    OKC (TOf3 body outB pcs parSt lamSt cenSt radN) cc hh ∧ LocP (TOf3 body outB pcs parSt lamSt cenSt radN) rinN ∧ BoxK3 k J C (TOf3 body outB pcs parSt lamSt cenSt radN) ∧
      ∀ (ρ : Fin 3 → ℝ) (u : Fin 10 → ℂ) (x : ℕ → ℂ), (ρ, x) ∈ Z3 J (ZK C (TOf3 body outB pcs parSt lamSt cenSt radN)) → K.Rel x u → Z10 ρ u → TriHoldQ (ρ, u) := by
  unfold boxT3 at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hQ, hX, hkill⟩ := h
  obtain ⟨hoc, hloc, hbx⟩ := factsQ3 ch.toChartK3 k1 nrm kz hQ
  unfold boxQ3 at hQ
  simp only [Bool.and_eq_true] at hQ
  obtain ⟨b1, h1, -⟩ := hQ
  have s := small3_of b1
  obtain ⟨-, p2, -, -, -⟩ := PKL.side_facts h1
  unfold smX3 at hX
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hX
  obtain ⟨hlam, hxs, x3, x5⟩ := hX
  have hcl := s.cl
  have hcen1 : ∀ l < 33, ((cenSt ++ xs).getD l []).length = 1 := by
    intro l hl
    rcases Nat.lt_or_ge l 30 with h20 | h20
    · rw [List.getD_append _ _ _ _ (by rw [hcl]; exact h20)]; exact s.c1 l h20
    · rw [List.getD_append_right _ _ _ _ (by rw [hcl]; exact h20), hcl]
      have hx : l - 30 < xs.length := by rw [hxs]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, Option.getD_some]
      exact of_decide_eq_true (List.all_eq_true.mp x3 _ (List.getElem_mem hx))
  have hp0 : ∀ i < 3, ∀ e ∈ decFields 96 FWSG.Ch.ts ((xs.getD i []).getD 0 (0, 0)).2, e.2 = 0 := by
    intro i hi e he
    have hx : i < xs.length := by rw [hxs]; exact hi
    have hm : xs.getD i [] ∈ xs := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, Option.getD_some]; exact List.getElem_mem hx
    exact of_decide_eq_true (List.all_eq_true.mp (FZLT.zero_all (List.all_eq_true.mp x5 _ hm)) e he)
  have hall : ∀ l < 33, sgdSt K10 96 FWSG.Ch.ts ((cenSt ++ xs).getD l []) = true :=
    hsgd_of_cenL1 ({TOf3 body outB pcs parSt lamSt cenSt radN with N := 33, cenSt := cenSt ++ xs} : PTube1) hMF (FZLT.cenL1_true (cenSt ++ xs))
  have hps := pos_of3 (body := body) (outB := outB) (radN := radN) kk (shape_facts s.shape).1 p2 s.par s.B hlam hcl hxs hcen1 hall hp0 ch.kwf ch.kout ch.kpr hkill
  -- from here on the text of `FWT3.tri_facts`
  refine ⟨hoc, hloc, hbx, tri_kill (O := O) fun ρ y hy => ?_⟩
  have hc : 0 < Real.exp (∑ k, (C.E 0 k : ℝ) * C.ly ρ k) := Real.exp_pos _
  have eM : C.M (C.psi ρ) = fun i => ((Real.exp (∑ k, (C.E 0 k : ℝ) * C.ly ρ k) : ℝ) : ℂ) * mU ρ (K.σ i) := by
    funext i; unfold CD.M; rw [Mm_psi C ch.ok hy.1.1 (C.σ i), Mm_real C ρ 0, ch.hσ]
  obtain ⟨y', hy1, hy2, hy3⟩ := hps _ hy.2.1
  obtain ⟨φ, hφ⟩ := hy2 0 (by norm_num)
  obtain ⟨μ, hμ⟩ := hy2 1 (by norm_num)
  obtain ⟨r, hr⟩ := hy2 2 (by norm_num)
  have hyy : ∀ j < 30, y' j = y j := fun j hj => hy1 j hj
  have hout : ∀ i < O.n + 32, 0 < (pk3 F3 (fun j => ((φ : ℝ) : ℂ) * ((φ : ℝ) : ℂ) * C.M (C.psi ρ) j) (qx3 (cOf y) (vOf J y) (wOf J y)) (y 28) (y 29) ((μ : ℝ) : ℂ) ((r : ℝ) : ℂ) i).re := fun i hi => by
    have a := hy3 i hi
    rw [ch.krow _ _ i hi, cOf_congr hyy, vOf_congr hyy, wOf_congr hyy, hyy 28 (by norm_num), hyy 29 (by norm_num)] at a
    have e0 : y' 30 = ((φ : ℝ) : ℂ) := hφ
    have e1 : y' 31 = ((μ : ℝ) : ℂ) := hμ
    have e2 : y' 32 = ((r : ℝ) : ℂ) := hr
    rw [e0, e1, e2] at a
    exact a
  -- the scale is not zero
  have hφ0 : φ ≠ 0 := by
    intro e
    have a0 := hout (O.n + 0) (by omega)
    have a1 := hout (O.n + 1) (by omega)
    have z : (fun j => ((φ : ℝ) : ℂ) * ((φ : ℝ) : ℂ) * C.M (C.psi ρ) j) = fun _ => (0 : ℂ) := by funext j; rw [e]; simp
    have n0 : ¬ O.n + 0 < O.n := by omega
    have n1 : ¬ O.n + 1 < O.n := by omega
    have n0' : O.n + 0 < O.n + 8 := by omega
    have n1' : O.n + 1 < O.n + 8 := by omega
    have m0 : O.n + 0 - O.n = 0 := by omega
    have m1 : O.n + 1 - O.n = 1 := by omega
    rw [z] at a0 a1
    unfold pk3 at a0 a1
    simp only [n0, n1, n0', n1', m0, m1, ite_false, ite_true] at a0 a1
    exact oct_ne a0 a1 (by rw [Fk.zer]; ring)
  -- the radius is not zero
  have hr0 : r ≠ 0 := by
    intro e
    have a0 := hout (O.n + 16 + 0) (by omega)
    have a1 := hout (O.n + 16 + 1) (by omega)
    have n0 : ¬ O.n + 16 + 0 < O.n := by omega
    have n1 : ¬ O.n + 16 + 1 < O.n := by omega
    have n0' : ¬ O.n + 16 + 0 < O.n + 8 := by omega
    have n1' : ¬ O.n + 16 + 1 < O.n + 8 := by omega
    have q0 : ¬ O.n + 16 + 0 < O.n + 16 := by omega
    have q1 : ¬ O.n + 16 + 1 < O.n + 16 := by omega
    have q0' : O.n + 16 + 0 < O.n + 24 := by omega
    have q1' : O.n + 16 + 1 < O.n + 24 := by omega
    have m0 : O.n + 16 + 0 - (O.n + 16) = 0 := by omega
    have m1 : O.n + 16 + 1 - (O.n + 16) = 1 := by omega
    unfold pk3 at a0 a1
    simp only [n0, n1, n0', n1', q0, q1, q0', q1', m0, m1, ite_false, ite_true] at a0 a1
    exact oct_ne a0 a1 (by rw [e]; simp)
  have hra : 0 < |r| := abs_pos.mpr hr0
  have hout' : ∀ i < O.n + 32, 0 < (pk3 F3 (fun j => ((φ : ℝ) : ℂ) * ((φ : ℝ) : ℂ) * C.M (C.psi ρ) j) (qx3 (cOf y) (vOf J y) (wOf J y)) (y 28) (y 29) ((μ : ℝ) : ℂ) ((|r| : ℝ) : ℂ) i).re := by
    intro i hi
    have a := hout i hi
    rcases abs_choice r with e | e
    · rw [e]; exact a
    · rw [e]; push_cast; rw [pk3_neg]; exact a
  have hc' : 0 < φ ^ 2 * Real.exp (∑ k, (C.E 0 k : ℝ) * C.ly ρ k) := by positivity
  have eM' : (fun j => ((φ : ℝ) : ℂ) * ((φ : ℝ) : ℂ) * C.M (C.psi ρ) j) = fun i => ((φ ^ 2 * Real.exp (∑ k, (C.E 0 k : ℝ) * C.ly ρ k) : ℝ) : ℂ) * mU ρ (K.σ i) := by
    funext j; rw [eM]; push_cast; ring
  obtain ⟨s', hs, hS⟩ := Fk.pos hy.1.1 hc'
  refine ⟨_, hc', fun t ht i hi => ?_⟩
  have hf := pk3_sound F3 (x := qx3 (cOf y) (vOf J y) (wOf J y)) (P := y 28) (Q := y 29) (μ := μ) (ρ := |r|) hs hra (by rw [eM']; exact hS) hout' ht i hi
  rw [← eM']
  exact hf

end facts

end FZT3.E

end

#print axioms FZT3.factsQ3
#print axioms FZT3.factsT3
#print axioms FZT3.E.factsQ3
#print axioms FZT3.E.factsT3
