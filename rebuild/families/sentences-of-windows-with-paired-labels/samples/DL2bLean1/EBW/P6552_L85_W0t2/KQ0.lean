import DL2bLean1.EB.CLGlueV4TCB4T12
import DL2bLean1.EBW.P6552_L85_W0t2.T12g0.Hok2

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-!
# DL2bLean1.EBW.P6552_L85_W0t2.KQ0 (dl2bLean1 gen_wm_pe_v3 route T12Z0, 2026-12-15): an E_B label-part kill of the CL window 6552_L85_W0t2

Record (TM2GK.ProdB.regS_CL_final_v1_k131.Ck 2), tight cell `K03HGK3.TightBK256.CL.L06552.R191C080` (085), tube `K03HGK3.TightBK256.CL.L06552.R191C080.X3_085`, label part [8, 9, 10, 11, 12, 13, 14, 15], root-free E_B data T12g0 through collarCls2's E1D.EBLab.TCB4T12.hLabK_TCB4T12Z0 (ebEng1 tcb4t_v12), Mono vacuity.
**`kill`**: for every positive-rK base region `Rg` of Mono points the label part of the window base set is killed
(`DL2bLean1.EBCL4T12.restBoxKillAll_CLW_TCB4T12Z0`). Joins with the other parts by `DL2bLean1.EBCL3P.kill_join2`. Standard axioms only.
-/

namespace DL2bLean1.EBW.P6552_L85_W0t2.KQ0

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

theorem hparts : ∀ c ∈ T12g0.SL, c % 4 = 0 → c < 16 ∧ T12g0.partsF c ≠ [] ∧ ∀ k ∈ T12g0.partsF c, k = 4000 + c := by
  decide +kernel

theorem hcs : ∀ i < (leafBoxes S1.t1 (RCF3.CLConsT.sbox S1.cuS S1.cvS S1.huS S1.hvS S1.scS S1.srS)).length,
    ∀ j < (leafBoxes (T12g0.t2Of i) ((leafBoxes S1.t1 (RCF3.CLConsT.sbox S1.cuS S1.cvS S1.huS S1.hvS S1.scS S1.srS)).getD i
      ([], []))).length, DL2bLean1.EBCL4T12.CsGoodT4T12 (T12g0.csOf i j) := by
  decide +kernel

/-- **the E_B label-part kill of the window** -/
theorem kill (Rg : Set RG.GPt) (hRg : ∀ p ∈ Rg, ∃ r : ℝ, 0 < r ∧ p.2.2.2.2 = (r : ℂ))
    (hRgM : ∀ p ∈ Rg, GBRestQ.MonoGP3n p) :
    RG.RestBoxKillAll (E1Leaf.LabelPart.LabRegion (RCF3.CLConsT.CLSetTS S1.cRec K03HGK3.TightBK256.CL.L06552.R191C080.qa_085
      K03HGK3.TightBK256.CL.L06552.R191C080.ha_085 K03HGK3.TightBK256.CL.L06552.R191C080.qb_085 K03HGK3.TightBK256.CL.L06552.R191C080.hb_085
      S1.cuS S1.cvS S1.huS S1.hvS S1.scS S1.srS Rg)
      [8, 9, 10, 11, 12, 13, 14, 15]) :=
  DL2bLean1.EBCL4T12.restBoxKillAll_CLW_TCB4T12Z0 S1.cRec S1.hch K03HGK3.TightBK256.CL.L06552.R191C080.X3_085
    K03HGK3.TightBK256.CL.L06552.R191C080.qa_085 K03HGK3.TightBK256.CL.L06552.R191C080.ha_085 K03HGK3.TightBK256.CL.L06552.R191C080.qb_085
    K03HGK3.TightBK256.CL.L06552.R191C080.hb_085 S1.scI S1.lcI (by decide) (by decide) S1.hscI S1.hlcI
    K03HGK3.TightBK256.CL.L06552.R191C080.tight_085 S1.kS.1 S1.kS.2.1 S1.kS.2.2 S1.cuS S1.cvS S1.huS S1.hvS S1.scS S1.srS
    S1.t1 S1.outsOf Rg hRg hRgM S1.hok1 hno11 T12g0.SL T12g0.Wf T12g0.Rf (by decide +kernel) (by decide +kernel)
    (by decide +kernel) T12g0.gS T12g0.gR T12g0.partsF hparts (by decide +kernel) T12g0.hgT T12g0.hchk T12g0.t2Of T12g0.csOf T12g0.midS hnoR
    (fun i hi j hj => T12g0.hok2 i (by rw [S1.len1] at hi; exact hi) j hj) hcs

end

end DL2bLean1.EBW.P6552_L85_W0t2.KQ0

#print axioms DL2bLean1.EBW.P6552_L85_W0t2.KQ0.kill
