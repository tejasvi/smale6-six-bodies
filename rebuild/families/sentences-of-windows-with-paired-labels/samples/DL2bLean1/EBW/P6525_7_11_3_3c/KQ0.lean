import DL2bLean1.EB.CLGlueV4TCB4T7NegV1
import DL2bLean1.EBW.P6525_7_11_3_3c.T7g0.Hok2

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-!
# DL2bLean1.EBW.P6525_7_11_3_3c.KQ0 (dl2bLean1 gen_wm_pe_neg_v1 route T7Z0N, 2026-12-18): an E_B label-part kill of the SIDE-B (sub-)window 6525_7_11_3_3c

Stage 1: c3aRibV3 / rcurveF3 side-B module `S1` (foreign), E_B data T7g0 (ebEng1 engine 1c90d9c6, tcb4t_v7 lane +1), collarCls2's E1D.EBLab.TCB4T7.hLabK_TCB4T7Z0 (ebEng1 tcb4t_v7) on side B, Mono vacuity.
**`kill`**: for every positive-rK base region `Rg` of Mono points the label part of the side-B window set is killed
(`DL2bLean1.EBCL4T7N.restBoxKillAll_CLW_TCB4T7Z0neg`). Joins with the other parts by `DL2bLean1.EBCL3P.kill_join2`. Standard axioms only.
-/

namespace DL2bLean1.EBW.P6525_7_11_3_3c.KQ0

open HA1.GK HA1.GK.TM2 L8B.F1.Iv MinkALeaf MinkA.CoreK1.R5 RCF2.EC

noncomputable section

theorem hno11 : ∀ i < (leafBoxes RHOESH2.NEGS1.L06525.S7_11_3_3c.t1 (RCF3.CLConsT.sbox RHOESH2.NEGS1.L06525.S7_11_3_3c.cuS RHOESH2.NEGS1.L06525.S7_11_3_3c.cvS RHOESH2.NEGS1.L06525.S7_11_3_3c.huS RHOESH2.NEGS1.L06525.S7_11_3_3c.hvS RHOESH2.NEGS1.L06525.S7_11_3_3c.scS RHOESH2.NEGS1.L06525.S7_11_3_3c.srS)).length,
    ∀ sL ∈ RHOESH2.NEGS1.L06525.S7_11_3_3c.outsOf i, sL.1 ≠ 11 := by
  intro i hi
  rw [RHOESH2.NEGS1.L06525.S7_11_3_3c.len1] at hi
  interval_cases i <;> decide +kernel

theorem hnoR : ∀ i < (leafBoxes RHOESH2.NEGS1.L06525.S7_11_3_3c.t1 (RCF3.CLConsT.sbox RHOESH2.NEGS1.L06525.S7_11_3_3c.cuS RHOESH2.NEGS1.L06525.S7_11_3_3c.cvS RHOESH2.NEGS1.L06525.S7_11_3_3c.huS RHOESH2.NEGS1.L06525.S7_11_3_3c.hvS RHOESH2.NEGS1.L06525.S7_11_3_3c.scS RHOESH2.NEGS1.L06525.S7_11_3_3c.srS)).length,
    ∀ sL ∈ RHOESH2.NEGS1.L06525.S7_11_3_3c.outsOf i, sL.1 ≠ 8 ∧ sL.1 ≠ 9 ∧ sL.1 ≠ 10 ∧ sL.1 < 120 := by
  intro i hi
  rw [RHOESH2.NEGS1.L06525.S7_11_3_3c.len1] at hi
  interval_cases i <;> decide +kernel

theorem hparts : ∀ c ∈ T7g0.SL, c % 4 = 0 → c < 16 ∧ T7g0.partsF c ≠ [] ∧ ∀ k ∈ T7g0.partsF c, k = 4000 + c := by
  decide +kernel

theorem hcs : ∀ i < (leafBoxes RHOESH2.NEGS1.L06525.S7_11_3_3c.t1 (RCF3.CLConsT.sbox RHOESH2.NEGS1.L06525.S7_11_3_3c.cuS RHOESH2.NEGS1.L06525.S7_11_3_3c.cvS RHOESH2.NEGS1.L06525.S7_11_3_3c.huS RHOESH2.NEGS1.L06525.S7_11_3_3c.hvS RHOESH2.NEGS1.L06525.S7_11_3_3c.scS RHOESH2.NEGS1.L06525.S7_11_3_3c.srS)).length,
    ∀ j < (leafBoxes (T7g0.t2Of i) ((leafBoxes RHOESH2.NEGS1.L06525.S7_11_3_3c.t1 (RCF3.CLConsT.sbox RHOESH2.NEGS1.L06525.S7_11_3_3c.cuS RHOESH2.NEGS1.L06525.S7_11_3_3c.cvS RHOESH2.NEGS1.L06525.S7_11_3_3c.huS RHOESH2.NEGS1.L06525.S7_11_3_3c.hvS RHOESH2.NEGS1.L06525.S7_11_3_3c.scS RHOESH2.NEGS1.L06525.S7_11_3_3c.srS)).getD i
      ([], []))).length, DL2bLean1.EBCL4T7.CsGoodT4T7 (T7g0.csOf i j) := by
  decide +kernel

/-- **the E_B label-part kill of the side-B (sub-)window** -/
theorem kill (Rg : Set RG.GPt) (hRg : ∀ p ∈ Rg, ∃ r : ℝ, 0 < r ∧ p.2.2.2.2 = (r : ℂ))
    (hRgM : ∀ p ∈ Rg, GBRestQ.MonoGP3n p) :
    RG.RestBoxKillAll (E1Leaf.LabelPart.LabRegion (RCF3.CLVacNBV2.CLSetTSneg RHOESH2.NEGS1.L06525.S7_11_3_3c.cRec K03HGK3.TightB.CL.L06525.R07.qa_11
      K03HGK3.TightB.CL.L06525.R07.ha_11 K03HGK3.TightB.CL.L06525.R07.qb_11 K03HGK3.TightB.CL.L06525.R07.hb_11
      RHOESH2.NEGS1.L06525.S7_11_3_3c.cuS RHOESH2.NEGS1.L06525.S7_11_3_3c.cvS RHOESH2.NEGS1.L06525.S7_11_3_3c.huS RHOESH2.NEGS1.L06525.S7_11_3_3c.hvS RHOESH2.NEGS1.L06525.S7_11_3_3c.scS RHOESH2.NEGS1.L06525.S7_11_3_3c.srS Rg)
      [8, 9, 10, 11, 12, 13, 14, 15]) :=
  DL2bLean1.EBCL4T7N.restBoxKillAll_CLW_TCB4T7Z0neg RHOESH2.NEGS1.L06525.S7_11_3_3c.cRec RHOESH2.NEGS1.L06525.S7_11_3_3c.hch K03HGK3.TightB.CL.L06525.R07.X3_11
    K03HGK3.TightB.CL.L06525.R07.qa_11 K03HGK3.TightB.CL.L06525.R07.ha_11 K03HGK3.TightB.CL.L06525.R07.qb_11
    K03HGK3.TightB.CL.L06525.R07.hb_11 RHOESH2.NEGS1.L06525.S7_11_3_3c.scI RHOESH2.NEGS1.L06525.S7_11_3_3c.lcI (by decide) (by decide) RHOESH2.NEGS1.L06525.S7_11_3_3c.hscI RHOESH2.NEGS1.L06525.S7_11_3_3c.hlcI
    K03HGK3.TightB.CL.L06525.R07.tight_11 RHOESH2.NEGS1.L06525.S7_11_3_3c.kS.1 RHOESH2.NEGS1.L06525.S7_11_3_3c.kS.2.1 RHOESH2.NEGS1.L06525.S7_11_3_3c.kS.2.2 RHOESH2.NEGS1.L06525.S7_11_3_3c.cuS RHOESH2.NEGS1.L06525.S7_11_3_3c.cvS RHOESH2.NEGS1.L06525.S7_11_3_3c.huS RHOESH2.NEGS1.L06525.S7_11_3_3c.hvS RHOESH2.NEGS1.L06525.S7_11_3_3c.scS RHOESH2.NEGS1.L06525.S7_11_3_3c.srS
    RHOESH2.NEGS1.L06525.S7_11_3_3c.t1 RHOESH2.NEGS1.L06525.S7_11_3_3c.outsOf Rg hRg hRgM RHOESH2.NEGS1.L06525.S7_11_3_3c.hok1 hno11 T7g0.SL T7g0.Wf T7g0.Rf (by decide +kernel) (by decide +kernel)
    (by decide +kernel) T7g0.gS T7g0.gR T7g0.partsF hparts (by decide +kernel) T7g0.hgT T7g0.hchk T7g0.t2Of T7g0.csOf T7g0.midS hnoR
    (fun i hi j hj => T7g0.hok2 i (by rw [RHOESH2.NEGS1.L06525.S7_11_3_3c.len1] at hi; exact hi) j hj) hcs

end

end DL2bLean1.EBW.P6525_7_11_3_3c.KQ0

#print axioms DL2bLean1.EBW.P6525_7_11_3_3c.KQ0.kill
