import DL2bLean1.EB.CLGlueV2
import E1D.EBLabTZgV1
import RCF3.CLLeafCellsV4M

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-!
# CORECLEB.CLTZgV1 (coreCLeb1, 2026-12-16): CL-window E_B kills on mixEBQ1's TZg tails, in coreCL1's window form

The CL-chart port of regBCLeb1's TZg window route (`RBCLEB.CLX6.restBoxKillAll_CL12TZgS3P` on CL12s):
* **`restBoxKillAll_CLW_TZg`** = dl2bLean1's `DL2bLean1.EBCL2.restBoxKillAll_CLW_EBM` (CLGlueV2; same hypotheses and proof:
  rcurveF3's sub-box CL stage 1 copy `RCF3.CLConsT.DL2bX.hS1_CLTS_EBX` (instance `RCF3.CLConsT.atqR5hfV1`) -> the Mono
  stage-1 predicate `DL2bLean1.EBCL2.PlM` -> collarCls2's three-stage T-cover consumer `E1D.EBC.restBoxKillAll_EBGTPS3`,
  signed-law pin `E1Leaf.SignedLaw.restBoxKillAll_of_signedLawPart`) with collarCls2's `E1D.EBLab.hLabKT_TZg`
  (E1D.EBLabTZgV1; binder identical to `hLabKT_TM2`) in place of `hLabKT_TM2`: tails `E1D.EBLab.tailTZg` and formulas
  `E1D.EBLab.fsTZg2` directly (no v8t tail bridge), `n0 = 120`; the leaf constants are patched off the emitted range and checked
  by regBCLeb1's bounded Bool test (`csD` / `csP` / `TnP` / `csFacts` copied from RBCLEB.CLCons12XV4, as in its TZg kill
  `RBCLEB.CLX6`: slot 13 = `(a, 0)` with `0 < a ≤ Tn`). Base set `CLSetTS c qc0 hq0 qc1 hq1 cu cv hu hv sc sr Rg` with
  `hRgM : ∀ p ∈ Rg, MonoGP3n p`.
* **`killN_of`**: the `MonoGPn` lift for coreCL1's windows: a kill of `LabRegion (CLSetTS c qa ha qb hb cu cv hu hv sc sr
  (rgPosQ GBRestQ.MonoGP3n)) S` gives the kill of `LabRegion (CLSetTS c qa' .. sr' (rgPosQ GBRestQ.MonoGPn)) S'` for equal
  constants (`qa = qa'`, .., e.g. tube constants = coreCL1's grid literals `RCF3.CLGlue.qg i`, `2 ^ 67`) and `S' ⊆ S`:
  `RG.RestBoxKillAll` only quantifies over curve ends, and at an end gauge point `D0_3 ≠ 0` (gbbm04s1
  `GBRestQ.d03_gauge_ne_of_end`), so the `MonoGPn` points of the window are `MonoGP3n` points (`GBRestQ.monoGP3n_of_monoGPn`).
  With literal `w`, `CORECL.Win.winSet c GBRestQ.MonoGPn w` unfolds to exactly that `CLSetTS` set (coreCL1's `WinsOK` entry).
Standard axioms only.
-/

namespace CORECLEB.TZg

open HA1.GK HA1.GK.TM2 L8B.F1.Iv MinkALeaf MinkALeaf.Rcp2 MinkA.CoreK1 MinkA.CoreK1.R5 RCF2.EC HpureTM3ProtoV3
  HpureTM3SoundV3 RCF3.CLConsT E1D.EBC

/-- the fixed constant row off the emitted index range (copy of `RBCLEB.CLX4.csD`) -/
def csDZ : List (Nat × (Int × Int)) :=
  [(13, (1, 0)), (15, (1, 0)), (16, (1, 0)), (17, (1, 0)), (18, (1, 0)), (19, (1, 0)), (20, (1, 0))]

/-- the patched constant table (copy of `RBCLEB.CLX4.csP`) -/
def csPZ (nL : Nat) (lenOf : Nat → Nat) (csOf : Nat → Nat → List (Nat × (Int × Int))) (i j : Nat) : List (Nat × (Int × Int)) :=
  if i < nL ∧ j < lenOf i then csOf i j else csDZ

/-- the patched cover tops (copy of `RBCLEB.CLX4.TnP`) -/
def TnPZ (nL : Nat) (lenOf : Nat → Nat) (TnOf : Nat → Nat → Int) (i j : Nat) : Int :=
  if i < nL ∧ j < lenOf i then TnOf i j else 1

/-- the Bool form of collarCls2's three csOf facts (copy of `RBCLEB.CLX4.csFacts`) -/
def csFactsZ (cs : List (Nat × (Int × Int))) (Tn : Int) : Bool :=
  ([0, 1, 2, 3, 4, 5, 6, 7, 50, 54, 86] : List Nat).all (fun k => (cs.lookup k).isNone) &&
    ((cs.lookup 13).any (fun ab => decide (ab.2 = 0 ∧ 0 < ab.1 ∧ ab.1 ≤ Tn)) &&
      ([15, 16, 17, 18, 19, 20] : List Nat).all (fun k => (cs.lookup k).any (fun ab => decide (ab ≠ (0, 0)))))

theorem csFactsZ_N (cs : List (Nat × (Int × Int))) (Tn : Int) (h : csFactsZ cs Tn = true) :
    ∀ k ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 50, 54, 86] : List Nat), cs.lookup k = none := by
  intro k hk
  unfold csFactsZ at h
  rw [Bool.and_eq_true] at h
  exact Option.isNone_iff_eq_none.mp (List.all_eq_true.mp h.1 k hk)

theorem csFactsZ_13 (cs : List (Nat × (Int × Int))) (Tn : Int) (h : csFactsZ cs Tn = true) :
    ∃ a : Int, 0 < a ∧ a ≤ Tn ∧ cs.lookup 13 = some (a, 0) := by
  unfold csFactsZ at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  have h13 := h.2.1
  cases hl : cs.lookup 13 with
  | none =>
    rw [hl] at h13
    exact absurd h13 (by simp)
  | some ab =>
    obtain ⟨a, b⟩ := ab
    rw [hl] at h13
    have h' : b = 0 ∧ 0 < a ∧ a ≤ Tn := of_decide_eq_true h13
    obtain ⟨hb, ha, hT⟩ := h'
    subst hb
    exact ⟨a, ha, hT, rfl⟩

theorem csFactsZ_S (cs : List (Nat × (Int × Int))) (Tn : Int) (h : csFactsZ cs Tn = true) :
    ∀ k ∈ ([15, 16, 17, 18, 19, 20] : List Nat), ∃ ab : Int × Int, cs.lookup k = some ab ∧ ab ≠ (0, 0) := by
  intro k hk
  unfold csFactsZ at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  have hS := List.all_eq_true.mp h.2.2 k hk
  cases hl : cs.lookup k with
  | none =>
    rw [hl] at hS
    exact absurd hS (by simp)
  | some ab =>
    rw [hl] at hS
    exact ⟨ab, rfl, of_decide_eq_true hS⟩

theorem csDZ_facts : csFactsZ csDZ 1 = true := by decide

theorem csPZ_facts (nL : Nat) (lenOf : Nat → Nat) (csOf : Nat → Nat → List (Nat × (Int × Int))) (TnOf : Nat → Nat → Int)
    (hcsF : ∀ i < nL, ∀ j < lenOf i, csFactsZ (csOf i j) (TnOf i j) = true) (i j : Nat) :
    csFactsZ (csPZ nL lenOf csOf i j) (TnPZ nL lenOf TnOf i j) = true := by
  unfold csPZ TnPZ
  by_cases h : i < nL ∧ j < lenOf i
  · rw [if_pos h, if_pos h]
    exact hcsF i h.1 j h.2
  · rw [if_neg h, if_neg h]
    exact csDZ_facts

noncomputable section

/-- **the CL-window E_B MONO label-part kill on mixEBQ1's TZg tails** (all label hypotheses discharged) -/
theorem restBoxKillAll_CLW_TZg (c : K03HGB.CB.CertB2) (hch : c.chart = K03HGB.CB.ChartB.CL)
    (X : List TM2) (qc0 hq0 qc1 hq1 scI lcI : Int) (hh0 : 0 < hq0) (hh1 : 0 < hq1)
    (hscI : scI = c.base.pc 0 + qc0) (hlcI : lcI = c.base.pc 1 + qc1)
    (htight : ∀ (q : ℕ → ℝ) (z : ℕ → ℂ), |q 0 - K03HGK3.TTM.rS qc0| ≤ K03HGK3.TTM.rS hq0 →
      |q 1 - K03HGK3.TTM.rS qc1| ≤ K03HGK3.TTM.rS hq1 → c.base.inBox q z → c.base.rows q z →
      ∀ j < c.base.chart.n, TM2Mem (X.getD j TM2.zero) (K03HGK3.TTM.uOf (c.base.pc 0 + qc0) hq0 (c.base.par q 0))
        (K03HGK3.TTM.vOf (c.base.pc 1 + qc1) hq1 (c.base.par q 1)) (z j))
    (k13 k14 k15 : Int) (cu cv hu hv sc sr : Int) (t1 : Tr) (outsOf : Nat → List (Nat × CTM)) (Rg : Set RG.GPt)
    (hRg : ∀ p ∈ Rg, ∃ r : ℝ, 0 < r ∧ p.2.2.2.2 = (r : ℂ)) (hRgM : ∀ p ∈ Rg, GBRestQ.MonoGP3n p)
    (hok1 : ∀ i < (leafBoxes t1 (sbox cu cv hu hv sc sr)).length,
      RCF3.CLS1T.stage1CLT (E1Leaf.KRec.recOfTM2 X) 2
        (oOf (kdOfP (E1Leaf.KRec.recOfTM2 X)) ((leafBoxes t1 (sbox cu cv hu hv sc sr)).getD i ([], [])))
        (hbOf ((leafBoxes t1 (sbox cu cv hu hv sc sr)).getD i ([], [])))
        (restCLT scI hq0 lcI hq1 k13 k14 k15) RCF3.CLConsT.atqR5hfV1.ps (outsOf i) = true ∧
        E1F3.CLCons.noRestCL (outsOf i) = true)
    (hno11 : ∀ i < (leafBoxes t1 (sbox cu cv hu hv sc sr)).length, ∀ sL ∈ outsOf i, sL.1 ≠ 11)
    (S : List Nat) (R : Nat → Nat) (gS : List Step3) (gL gB : Nat → List Step3) (parts : Nat → List Nat)
    (hparts : ∀ c < 48, c % 2 = 0 → parts c ≠ [] ∧ ∀ k ∈ parts c, k = 2 * c ∨ (k = 1000 + c ∧ c < 16))
    (hgT : ∀ c ∈ S, ∀ pk ∈ parts c, gS ++ (gL pk ++ gB pk) =
      (E1D.Grade3C.gradeSteps3C 11 R (E1D.EBLab.tailTZg pk) 120 (fun _ => 0) (fun _ => 0)).1)
    (hchk : ∀ c ∈ S, ∀ pk ∈ parts c,
      E1D.Grade3C.chk3C 11 R (E1D.EBLab.tailTZg pk) 120 (fun _ => 0) (fun _ => 0) = true)
    (fsE : Nat → List (List (List Nat))) (hfsE : ∀ c ∈ S, ∀ pk ∈ parts c, fsE pk = E1D.EBLab.fsTZg2 pk)
    (t2Of : Nat → Tr) (csOf : Nat → Nat → List (Nat × (Int × Int)))
    (midS : Nat → Nat → List (Nat × CTM)) (midL : Nat → Nat → Nat → List (Nat × CTM))
    (bTOf : Nat → Nat → BoxL) (t3Of : Nat → Nat → Tr) (TnOf : Nat → Nat → Int)
    (hnoR : ∀ i < (leafBoxes t1 (sbox cu cv hu hv sc sr)).length, ∀ sL ∈ outsOf i,
      sL.1 ≠ 8 ∧ sL.1 ≠ 9 ∧ sL.1 ≠ 10 ∧ sL.1 ≠ 12 ∧ sL.1 < 120)
    (hok2 : ∀ i < (leafBoxes t1 (sbox cu cv hu hv sc sr)).length,
      ∀ j < (leafBoxes (t2Of i) ((leafBoxes t1 (sbox cu cv hu hv sc sr)).getD i ([], []))).length,
      csOK (csOf i j) (outsOf i) = true ∧ ((csOf i j).lookup 12).isNone = true ∧
      (csOf i j).all (fun e => decide (e.1 < 120)) = true ∧
      sameK 2 ((leafBoxes t1 (sbox cu cv hu hv sc sr)).getD i ([], []))
        ((leafBoxes (t2Of i) ((leafBoxes t1 (sbox cu cv hu hv sc sr)).getD i ([], []))).getD j ([], [])) = true ∧
      coverTK 2 ((leafBoxes (t2Of i) ((leafBoxes t1 (sbox cu cv hu hv sc sr)).getD i ([], []))).getD j ([], []))
        (bTOf i j) 0 (TnOf i j) = true ∧
      stage2A (hbOf ((leafBoxes (t2Of i) ((leafBoxes t1 (sbox cu cv hu hv sc sr)).getD i ([], []))).getD j ([], [])))
        (outsOf i) (isRE (csOf i j))
        (env2E 2 ((leafBoxes (t2Of i) ((leafBoxes t1 (sbox cu cv hu hv sc sr)).getD i ([], []))).getD j ([], []))
          (csOf i j)) 120 gS (midS i j) = true ∧
      (∀ c ∈ S, ∀ pk ∈ parts c,
        E1D.StageG.stage2A3 (hbOf ((leafBoxes (t2Of i) ((leafBoxes t1 (sbox cu cv hu hv sc sr)).getD i ([], []))).getD j
          ([], []))) (outsOf i) (midS i j) (isRE (csOf i j))
          (env2E 2 ((leafBoxes (t2Of i) ((leafBoxes t1 (sbox cu cv hu hv sc sr)).getD i ([], []))).getD j ([], []))
            (csOf i j)) (120 + gS.length) (gL pk) (midL i j pk) = true) ∧
      ∀ k < (leafBoxes (t3Of i j) (bTOf i j)).length,
        sameK 2 ((leafBoxes t1 (sbox cu cv hu hv sc sr)).getD i ([], []))
          ((leafBoxes (t3Of i j) (bTOf i j)).getD k ([], [])) = true ∧
        sameK (2 + 1) ((leafBoxes (t2Of i) ((leafBoxes t1 (sbox cu cv hu hv sc sr)).getD i ([], []))).getD j ([], []))
          ((leafBoxes (t3Of i j) (bTOf i j)).getD k ([], [])) = true ∧
        ∀ c ∈ S, ∀ pk ∈ parts c,
        stage2Bq (hbOf ((leafBoxes (t3Of i j) (bTOf i j)).getD k ([], []))) (outsOf i) (midS i j ++ midL i j pk)
          (isRET (csOf i j)) (env2ET 2 ((leafBoxes (t3Of i j) (bTOf i j)).getD k ([], [])) (csOf i j))
          (120 + gS.length + (gL pk).length) (gB pk) (fsE pk) = true)
    (hcsF : ∀ i < (leafBoxes t1 (sbox cu cv hu hv sc sr)).length,
      ∀ j < (leafBoxes (t2Of i) ((leafBoxes t1 (sbox cu cv hu hv sc sr)).getD i ([], []))).length,
      csFactsZ (csOf i j) (TnOf i j) = true) :
    RG.RestBoxKillAll (E1Leaf.LabelPart.LabRegion (RCF3.CLConsT.CLSetTS c qc0 hq0 qc1 hq1 cu cv hu hv sc sr Rg) S) := by
  apply E1Leaf.SignedLaw.restBoxKillAll_of_signedLawPart
  have hcsL : ∀ i < (leafBoxes t1 (sbox cu cv hu hv sc sr)).length,
      ∀ j < (fun i => (leafBoxes (t2Of i) ((leafBoxes t1 (sbox cu cv hu hv sc sr)).getD i ([], []))).length) i,
      csFactsZ (csOf i j) (TnOf i j) = true := hcsF
  suffices hK : RG.RestBoxKillAll (E1Leaf.LabelPart.LabRegion
      {p | p ∈ RCF3.CLConsT.CLSetTS c qc0 hq0 qc1 hq1 cu cv hu hv sc sr Rg ∧ E1Leaf.SignedLaw.SignedLawGP p} S) by
    intro m0 m1 m2 m3 m4 m5 E h1 h2 h3 hp
    exact hK m0 m1 m2 m3 m4 m5 E h1 h2 h3 ⟨⟨hp.1.1, hp.2.2⟩, hp.1.2⟩
  refine E1D.EBC.restBoxKillAll_EBGTPS3 2 rfl
    {p | p ∈ RCF3.CLConsT.CLSetTS c qc0 hq0 qc1 hq1 cu cv hu hv sc sr Rg ∧ E1Leaf.SignedLaw.SignedLawGP p} S
    (fun _ => 0) R rfl rfl rfl E1D.EBLab.tailTZg 120 (by norm_num) (by norm_num) gS gL gB parts hgT hchk
    E1D.EBLab.fsTZg2 DL2bLean1.EBCL2.PlM (leafBoxes t1 (sbox cu cv hu hv sc sr)).length
    (fun i => (leafBoxes t1 (sbox cu cv hu hv sc sr)).getD i ([], [])) outsOf t2Of
    (csPZ (leafBoxes t1 (sbox cu cv hu hv sc sr)).length
      (fun i => (leafBoxes (t2Of i) ((leafBoxes t1 (sbox cu cv hu hv sc sr)).getD i ([], []))).length) csOf)
    midS midL bTOf t3Of
    (TnPZ (leafBoxes t1 (sbox cu cv hu hv sc sr)).length
      (fun i => (leafBoxes (t2Of i) ((leafBoxes t1 (sbox cu cv hu hv sc sr)).getD i ([], []))).length) TnOf)
    ?_ hnoR ?_
    (E1D.EBLab.hLabKT_TZg (fun _ => 0) rfl S parts DL2bLean1.EBCL2.PlM (fun _ _ _ _ h => h.1) (fun _ _ _ _ h => h.2)
      hparts (leafBoxes t1 (sbox cu cv hu hv sc sr)).length _ _
      (fun i j => csFactsZ_N _ _ (csPZ_facts (leafBoxes t1 (sbox cu cv hu hv sc sr)).length
        (fun i => (leafBoxes (t2Of i) ((leafBoxes t1 (sbox cu cv hu hv sc sr)).getD i ([], []))).length) csOf TnOf hcsL i j))
      (fun i j => csFactsZ_13 _ _ (csPZ_facts (leafBoxes t1 (sbox cu cv hu hv sc sr)).length
        (fun i => (leafBoxes (t2Of i) ((leafBoxes t1 (sbox cu cv hu hv sc sr)).getD i ([], []))).length) csOf TnOf hcsL i j))
      (fun i j => csFactsZ_S _ _ (csPZ_facts (leafBoxes t1 (sbox cu cv hu hv sc sr)).length
        (fun i => (leafBoxes (t2Of i) ((leafBoxes t1 (sbox cu cv hu hv sc sr)).getD i ([], []))).length) csOf TnOf hcsL i j)))
  · intro p hp hef
    obtain ⟨i, hi, val, x, hin, hx, hrK, hlit, h86, h91, h92, h54, h50, h51, h52, h93, ha2, hplain⟩ :=
      RCF3.CLConsT.DL2bX.hS1_CLTS_EBX RCF3.CLConsT.atqR5hfV1 c hch X qc0 hq0 qc1 hq1 scI lcI hh0 hh1 hscI hlcI htight
        k13 k14 k15 cu cv hu hv sc sr t1 outsOf Rg hRg hok1 p hp.1 hef
    obtain ⟨r2, r3, w, hrows, hbk, hv0, hv1, hvj, hr2, hr3, inp, hf, hi0, hi1, h20, hiw, -⟩ := hplain
    obtain ⟨hw0, hr3c, he, hff, hr2c, hdp, hKw, -⟩ :=
      JK2KG.R5hfV1.nz_of_facts r2 r3 inp w 0 (A0EB.z0o p.2.2.1) hi0 hi1 h20 hiw hrows hf
    have hv : ∀ k, k ≠ 11 → Function.update val 11 1 k = val k := fun k hk => Function.update_of_ne hk 1 val
    have hV0 : Function.update val 11 1 0 = (r2 : ℂ) := by rw [hv 0 (by norm_num)]; exact hv0
    have hV1 : Function.update val 11 1 1 = (r3 : ℂ) := by rw [hv 1 (by norm_num)]; exact hv1
    have hVz : ∀ j, j < 6 → Function.update val 11 1 (j + 2) = w j := by
      intro j hj
      rw [hv (j + 2) (by omega)]
      exact hvj j hj
    have hV50 : Function.update val 11 1 50 = p.1.bm1 := by rw [hv 50 (by norm_num)]; exact h50
    have hV54 : Function.update val 11 1 54 = p.1.bm5 := by rw [hv 54 (by norm_num)]; exact h54
    have hV86 : Function.update val 11 1 86 = RCF2.KGp p := by rw [hv 86 (by norm_num)]; exact h86
    have hPlC : MixEBQ.EBConsLink.PlC p (x 2) 1 (Function.update val 11 1) :=
      JK2KG.R5hfV1.DL2bX.plC_of_plain_nz p (x 2) 1 (Function.update val 11 1) r2 r3 w hr2 hr3 hV0 hV1 hVz hbk
        hrows hV50 hV54 hV86 hef.1 he hff hdp hKw
    obtain ⟨-, -, hsw⟩ := EBD1.Arc.plain_nd r2 r3 w hrows hr2c hr3c
    have hb3 : p.1.bm3 = (r3 : ℂ) * p.1.bm1 := by
      rw [hbk]
      exact EBD1.Arc.bm3_of_rows r2 r3 w hrows hr3c hsw
    have hMono := JK2KG.R5hfV1.DL2bX.monoF_of_law p r2 r3 w hbk hb3 hr3.ne' (mul_ne_zero hr2c hw0) hef hp.2
      (hRgM p hp.1.2.2) (Function.update val 11 1) hV0 hV1 (hVz 0 (by norm_num))
    refine ⟨i, hi, Function.update val 11 1, x, 1, hin, hx, hrK, ?_, one_pos, ?_, ?_, ?_⟩
    · intro sL hsL
      rw [hv sL.1 (hno11 i hi sL hsL)]
      exact hlit sL hsL
    · simp
    · simp only [zpow_zero, one_mul]
      rw [hv 2 (by norm_num)]
      exact ha2
    · have key : DL2bLean1.EBCL2.PlM p (x 2) 1 (Function.update val 11 1) := ⟨hPlC, hMono⟩
      simpa using key
  · intro i hi j hj
    have hij : i < (leafBoxes t1 (sbox cu cv hu hv sc sr)).length ∧
        j < (fun i => (leafBoxes (t2Of i) ((leafBoxes t1 (sbox cu cv hu hv sc sr)).getD i ([], []))).length) i :=
      ⟨hi, hj⟩
    have e1 : csPZ (leafBoxes t1 (sbox cu cv hu hv sc sr)).length
        (fun i => (leafBoxes (t2Of i) ((leafBoxes t1 (sbox cu cv hu hv sc sr)).getD i ([], []))).length) csOf i j =
        csOf i j := if_pos hij
    have e2 : TnPZ (leafBoxes t1 (sbox cu cv hu hv sc sr)).length
        (fun i => (leafBoxes (t2Of i) ((leafBoxes t1 (sbox cu cv hu hv sc sr)).getD i ([], []))).length) TnOf i j =
        TnOf i j := if_pos hij
    rw [e1, e2]
    obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := hok2 i hi j hj
    refine ⟨o1, o2, o3, o4, o5, o6, o7, fun k hk => ?_⟩
    obtain ⟨q1, q2, q3⟩ := o8 k hk
    refine ⟨q1, q2, fun c hc pk hpk => ?_⟩
    rw [← hfsE c hc pk hpk]
    exact q3 c hc pk hpk

/-- **the `MonoGPn` lift** (coreCL1's window sets): a kill on `rgPosQ MonoGP3n` gives the kill on `rgPosQ MonoGPn` for equal
constants and a smaller label list (`D0_3 ≠ 0` at every end gauge point) -/
theorem killN_of (c : K03HGB.CB.CertB2) (qa ha qb hb cu cv hu hv sc sr : Int)
    (qa' ha' qb' hb' cu' cv' hu' hv' sc' sr' : Int) (S S' : List Nat)
    (hqa : qa = qa') (hha : ha = ha') (hqb : qb = qb') (hhb : hb = hb') (hcu : cu = cu') (hcv : cv = cv')
    (hhu : hu = hu') (hhv : hv = hv') (hsc : sc = sc') (hsr : sr = sr') (hS : ∀ x ∈ S', x ∈ S)
    (h : RG.RestBoxKillAll (E1Leaf.LabelPart.LabRegion (RCF3.CLConsT.CLSetTS c qa ha qb hb cu cv hu hv sc sr
      (RCF3.CLLeafCells.rgPosQ GBRestQ.MonoGP3n)) S)) :
    RG.RestBoxKillAll (E1Leaf.LabelPart.LabRegion (RCF3.CLConsT.CLSetTS c qa' ha' qb' hb' cu' cv' hu' hv' sc' sr'
      (RCF3.CLLeafCells.rgPosQ GBRestQ.MonoGPn)) S') := by
  subst hqa hha hqb hhb hcu hcv hhu hhv hsc hsr
  intro m0 m1 m2 m3 m4 m5 Eend hI hA hEq hp
  apply h m0 m1 m2 m3 m4 m5 Eend hI hA hEq
  obtain ⟨⟨hX, hsl, hpos, hM⟩, hlab⟩ := hp
  exact And.intro (And.intro hX (And.intro hsl (And.intro hpos
      (GBRestQ.monoGP3n_of_monoGPn _ hM (GBRestQ.d03_gauge_ne_of_end Eend)))))
    (fun s a2v hs hps ha rho eps hR => hS _ (hlab s a2v hs hps ha rho eps hR))

end

end CORECLEB.TZg

#print axioms CORECLEB.TZg.restBoxKillAll_CLW_TZg
#print axioms CORECLEB.TZg.killN_of
