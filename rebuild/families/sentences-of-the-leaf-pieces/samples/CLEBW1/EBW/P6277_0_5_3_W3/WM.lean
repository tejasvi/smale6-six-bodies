import DL2bLean1.EB.CLGlueV2
import CLEBW1.EBW.P6277_0_5_3_W3.E.Hok2

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-!
# CLEBW1.EBW.P6277_0_5_3_W3.WM (clEBw1 gen_wm_c1 = dl2bLean1 gen_wm_v1 for set-C, 2026-12-14): the E_B MONO part-B kill of window 6277_0_5_3_W3

Record (TM2GK.ProdB.regS_CL_final_v1_k125.Ck 27), tight cell `K03HGK3.TightB.CL.L06277.R00` (05, tube `K03HGK3.TightB.CL.L06277.R00.X3_05`), sub-box / s-slab of the set-C glue window `RHOESH.CLFB.P6277_0_5_3_W3` (monoSsH1 RHOESH.CLR.L6277H,
hypothesis HB_0_5_3_<n> of window W3; S1: clEBw1 gen_f3clts_v14c1 --s1only with the exact D-source slab ints),
part-B labels [0, 1, 2, 3, 4, 5, 6, 7], E_B data E (ebEng1 ebgt_emit v7.16 --mode3, Mono parts [2 c] of the even labels, odd twins vacuous).
**`kill`**: for every positive-rK base region `Rg` of Mono points (`hRgM : ∀ p ∈ Rg, GBRestQ.MonoGP3n p`) the label part B
of the window base set is killed (`DL2bLean1.EBCL2.restBoxKillAll_CLW_EBM`). Standard axioms only.
-/

namespace CLEBW1.EBW.P6277_0_5_3_W3.WM

open HA1.GK HA1.GK.TM2 L8B.F1.Iv MinkALeaf MinkA.CoreK1.R5 RCF2.EC

noncomputable section

theorem hno11 : ∀ i < (leafBoxes S1.t1 (RCF3.CLConsT.sbox S1.cuS S1.cvS S1.huS S1.hvS S1.scS S1.srS)).length,
    ∀ sL ∈ S1.outsOf i, sL.1 ≠ 11 := by
  intro i hi
  rw [S1.len1] at hi
  interval_cases i <;> decide +kernel

theorem hnoR : ∀ i < (leafBoxes S1.t1 (RCF3.CLConsT.sbox S1.cuS S1.cvS S1.huS S1.hvS S1.scS S1.srS)).length,
    ∀ sL ∈ S1.outsOf i, sL.1 ≠ 8 ∧ sL.1 ≠ 9 ∧ sL.1 ≠ 10 ∧ sL.1 ≠ 12 ∧ sL.1 < 120 := by
  intro i hi
  rw [S1.len1] at hi
  interval_cases i <;> decide +kernel

theorem hparts : ∀ c < 48, c % 2 = 0 → E.partsF c ≠ [] ∧ ∀ k ∈ E.partsF c, k = 2 * c ∨ (k = 1000 + c ∧ c < 16) := by
  decide +kernel

theorem hpk : ∀ c ∈ E.SL, ∀ pk ∈ E.partsF c, pk < 96 ∧ pk % 2 = 0 := by
  decide +kernel

theorem hfsE : ∀ c ∈ E.SL, ∀ pk ∈ E.partsF c, E.fsE pk = E1D.EBLab.fsTM2 pk := by
  intro c hc pk hpk'
  exact DL2bLean1.EBCL2.fsOf_eq pk (by have := (hpk c hc pk hpk').1; omega)

theorem hcs : ∀ i < (leafBoxes S1.t1 (RCF3.CLConsT.sbox S1.cuS S1.cvS S1.huS S1.hvS S1.scS S1.srS)).length,
    ∀ j < (leafBoxes (E.t2Of i) ((leafBoxes S1.t1 (RCF3.CLConsT.sbox S1.cuS S1.cvS S1.huS S1.hvS S1.scS S1.srS)).getD i
      ([], []))).length, DL2bLean1.EBCL2.CsGood (E.csOf i j) (E.TnOf i j) := by
  decide +kernel

/-- **the E_B MONO part-B kill of the window** -/
theorem kill (Rg : Set RG.GPt) (hRg : ∀ p ∈ Rg, ∃ r : ℝ, 0 < r ∧ p.2.2.2.2 = (r : ℂ))
    (hRgM : ∀ p ∈ Rg, GBRestQ.MonoGP3n p) :
    RG.RestBoxKillAll (E1Leaf.LabelPart.LabRegion (RCF3.CLConsT.CLSetTS S1.cRec K03HGK3.TightB.CL.L06277.R00.qa_05
      K03HGK3.TightB.CL.L06277.R00.ha_05 K03HGK3.TightB.CL.L06277.R00.qb_05 K03HGK3.TightB.CL.L06277.R00.hb_05
      S1.cuS S1.cvS S1.huS S1.hvS S1.scS S1.srS Rg)
      [0, 1, 2, 3, 4, 5, 6, 7]) :=
  DL2bLean1.EBCL2.restBoxKillAll_CLW_EBM S1.cRec S1.hch K03HGK3.TightB.CL.L06277.R00.X3_05
    K03HGK3.TightB.CL.L06277.R00.qa_05 K03HGK3.TightB.CL.L06277.R00.ha_05 K03HGK3.TightB.CL.L06277.R00.qb_05
    K03HGK3.TightB.CL.L06277.R00.hb_05 S1.scI S1.lcI (by decide) (by decide) S1.hscI S1.hlcI
    K03HGK3.TightB.CL.L06277.R00.tight_05 S1.kS.1 S1.kS.2.1 S1.kS.2.2 S1.cuS S1.cvS S1.huS S1.hvS S1.scS S1.srS
    S1.t1 S1.outsOf Rg hRg hRgM S1.hok1 hno11 hno11 E.SL E.Rf E.gS E.gL E.gB E.partsF hparts hpk E.hgT E.hchk
    E.fsE hfsE E.t2Of E.csOf E.midS E.midL E.bTOf E.t3Of E.TnOf hnoR
    (fun i hi j hj => E.hok2 i (by rw [S1.len1] at hi; exact hi) j hj) hcs

end

end CLEBW1.EBW.P6277_0_5_3_W3.WM

#print axioms CLEBW1.EBW.P6277_0_5_3_W3.WM.kill
