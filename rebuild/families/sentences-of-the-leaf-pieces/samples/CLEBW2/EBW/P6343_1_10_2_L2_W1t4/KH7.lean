import DL2bLean1.EB.CLGlueV4TCB4T7
import CLEBW2.EBW.P6343_1_10_2_L2_W1t4.H7.Hok2

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-!
# CLEBW2.EBW.P6343_1_10_2_L2_W1t4.KH7 (dl2bLean1 gen_wm_pe_v3 route T7Z12, 2026-12-15): an E_B label-part kill of the CL window 6343_1_10_2_L2_W1t4

Record (TM2GK.ProdB.regS_CL_final_v1_k126.Ck 43), tight cell `K03HGK3.TightBK256.CL.L06343.R028C160` (162), tube `K03HGK3.TightBK256.CL.L06343.R028C160.X3_162`, label part [24, 25, 26, 27, 28, 29, 30, 31, 40, 41, 42, 43, 44, 45, 46, 47], root-free E_B data H7 through collarCls2's E1D.EBLab.TCB4T7.hLabK_TCB4T7Z12 (ebEng1 tcb4t_v7), Mono vacuity.
**`kill`**: for every positive-rK base region `Rg` of Mono points the label part of the window base set is killed
(`DL2bLean1.EBCL4T7.restBoxKillAll_CLW_TCB4T7Z12`). Joins with the other parts by `DL2bLean1.EBCL3P.kill_join2`. Standard axioms only.
-/

namespace CLEBW2.EBW.P6343_1_10_2_L2_W1t4.KH7

open HA1.GK HA1.GK.TM2 L8B.F1.Iv MinkALeaf MinkA.CoreK1.R5 RCF2.EC

noncomputable section

theorem hno11 : ∀ i < (leafBoxes S1.t1 (RCF3.CLConsT.sbox S1.cuS S1.cvS S1.huS S1.hvS S1.scS S1.srS)).length,
    ∀ sL ∈ S1.outsOf i, sL.1 ≠ 11 := by
  intro i hi
  rw [S1.len1] at hi
  interval_cases i <;> decide +kernel

theorem hnoR : ∀ i < (leafBoxes S1.t1 (RCF3.CLConsT.sbox S1.cuS S1.cvS S1.huS S1.hvS S1.scS S1.srS)).length,
    ∀ sL ∈ S1.outsOf i, sL.1 ≠ 8 ∧ sL.1 ≠ 9 ∧ sL.1 ≠ 10 ∧ sL.1 < 120 := by
  intro i hi
  rw [S1.len1] at hi
  interval_cases i <;> decide +kernel

theorem hparts : ∀ c ∈ H7.SL, c % 4 = 0 → 16 ≤ c ∧ c < 48 ∧ H7.partsF c ≠ [] ∧ ∀ k ∈ H7.partsF c, k = 4000 + c := by
  decide +kernel

theorem hcs : ∀ i < (leafBoxes S1.t1 (RCF3.CLConsT.sbox S1.cuS S1.cvS S1.huS S1.hvS S1.scS S1.srS)).length,
    ∀ j < (leafBoxes (H7.t2Of i) ((leafBoxes S1.t1 (RCF3.CLConsT.sbox S1.cuS S1.cvS S1.huS S1.hvS S1.scS S1.srS)).getD i
      ([], []))).length, DL2bLean1.EBCL4T7.CsGoodT4T7 (H7.csOf i j) := by
  decide +kernel

/-- **the E_B label-part kill of the window** -/
theorem kill (Rg : Set RG.GPt) (hRg : ∀ p ∈ Rg, ∃ r : ℝ, 0 < r ∧ p.2.2.2.2 = (r : ℂ))
    (hRgM : ∀ p ∈ Rg, GBRestQ.MonoGP3n p) :
    RG.RestBoxKillAll (E1Leaf.LabelPart.LabRegion (RCF3.CLConsT.CLSetTS S1.cRec K03HGK3.TightBK256.CL.L06343.R028C160.qa_162
      K03HGK3.TightBK256.CL.L06343.R028C160.ha_162 K03HGK3.TightBK256.CL.L06343.R028C160.qb_162 K03HGK3.TightBK256.CL.L06343.R028C160.hb_162
      S1.cuS S1.cvS S1.huS S1.hvS S1.scS S1.srS Rg)
      [24, 25, 26, 27, 28, 29, 30, 31, 40, 41, 42, 43, 44, 45, 46, 47]) :=
  DL2bLean1.EBCL4T7.restBoxKillAll_CLW_TCB4T7Z12 S1.cRec S1.hch K03HGK3.TightBK256.CL.L06343.R028C160.X3_162
    K03HGK3.TightBK256.CL.L06343.R028C160.qa_162 K03HGK3.TightBK256.CL.L06343.R028C160.ha_162 K03HGK3.TightBK256.CL.L06343.R028C160.qb_162
    K03HGK3.TightBK256.CL.L06343.R028C160.hb_162 S1.scI S1.lcI (by decide) (by decide) S1.hscI S1.hlcI
    K03HGK3.TightBK256.CL.L06343.R028C160.tight_162 S1.kS.1 S1.kS.2.1 S1.kS.2.2 S1.cuS S1.cvS S1.huS S1.hvS S1.scS S1.srS
    S1.t1 S1.outsOf Rg hRg hRgM S1.hok1 hno11 H7.SL H7.Wf H7.Rf (by decide +kernel) (by decide +kernel)
    (by decide +kernel) H7.gS H7.gR H7.partsF hparts (by decide +kernel) H7.hgT H7.hchk H7.t2Of H7.csOf H7.midS hnoR
    (fun i hi j hj => H7.hok2 i (by rw [S1.len1] at hi; exact hi) j hj) hcs

end

end CLEBW2.EBW.P6343_1_10_2_L2_W1t4.KH7

#print axioms CLEBW2.EBW.P6343_1_10_2_L2_W1t4.KH7.kill
