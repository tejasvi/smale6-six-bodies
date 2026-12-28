import SCEB1.S3GlueV1
import SCEB1.W.S3.L01783N.B01.S09L2B0pa3.E.Hok2

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-!
# SCEB1.W.S3.L01783N.B01.S09L2B0pa3.WM: the E_B MONO label-part kill of one SCE1 S3 window

Window S3.L01783N.B01L2.S09.B0 (line / side / band box / section as in the name; sqrt rK slab [0.668750000,0.671875000]), tight cell `K03HGK3.TightBK4.S3.L01783.R00` (01), stage 1 `SCEB1.W.S3.L01783N.B01.S09L2B0pa3.S1`
(sce1EB1 gen_s3ts_v6(c)_s1o_v1 --s1only --eb), E_B labels `[8, 9, 44, 45]` (even excluded labels + odd twins), E_B data `SCEB1.W.S3.L01783N.B01.S09L2B0pa3.E` (ebEng1 ebgt_emit v7
--mode3, parts [2 c], v8t T tails). **`kill`**: for every positive-rK base region `Rg` of Mono points (`hRgM`), the label part
`[8, 9, 44, 45]` of the window base set is killed (`SCEB1.S3Glue.restBoxKillAll_S3WN_EBM`). Standard axioms only.
-/

namespace SCEB1.W.S3.L01783N.B01.S09L2B0pa3.WM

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

/-- **the E_B MONO label-part kill of the window** -/
theorem kill (Rg : Set RG.GPt) (hRg : ∀ p ∈ Rg, ∃ r : ℝ, 0 < r ∧ p.2.2.2.2 = (r : ℂ))
    (hRgM : ∀ p ∈ Rg, GBRestQ.MonoGP3n p) :
    RG.RestBoxKillAll (E1Leaf.LabelPart.LabRegion (SCE1.S3ConsTN.S3SetTSN S1.cRec K03HGK3.TightBK4.S3.L01783.R00.qa_01
      K03HGK3.TightBK4.S3.L01783.R00.ha_01 K03HGK3.TightBK4.S3.L01783.R00.qb_01 K03HGK3.TightBK4.S3.L01783.R00.hb_01
      S1.cuS S1.cvS S1.huS S1.hvS S1.scS S1.srS Rg)
      [8, 9, 44, 45]) :=
  SCEB1.S3Glue.restBoxKillAll_S3WN_EBM S1.cRec S1.hch K03HGK3.TightBK4.S3.L01783.R00.X1_01
    K03HGK3.TightBK4.S3.L01783.R00.qa_01 K03HGK3.TightBK4.S3.L01783.R00.ha_01 K03HGK3.TightBK4.S3.L01783.R00.qb_01 K03HGK3.TightBK4.S3.L01783.R00.hb_01 S1.scI S1.lcI (by decide) (by decide) S1.hscI S1.hlcI S1.hside3 S1.hsideA
    K03HGK3.TightBK4.S3.L01783.R00.tight_01 S1.kS.1 S1.kS.2.1 S1.kS.2.2 S1.cuS S1.cvS S1.huS S1.hvS S1.scS S1.srS
    S1.t1 S1.outsOf Rg hRg hRgM S1.hok1 hno11 E.SL E.Rf E.gS E.gL E.gB E.partsF hparts hpk E.hgT E.hchk
    E.fsE hfsE E.t2Of E.csOf E.midS E.midL E.bTOf E.t3Of E.TnOf hnoR
    (fun i hi j hj => E.hok2 i (by rw [S1.len1] at hi; exact hi) j hj) hcs

end

end SCEB1.W.S3.L01783N.B01.S09L2B0pa3.WM

#print axioms SCEB1.W.S3.L01783N.B01.S09L2B0pa3.WM.kill
