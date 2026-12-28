import DL2bLean1.EB.CLGlueV2Neg
import DL2bLean1.EBW.P6516_10_12_4_17n.E.Hok2

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-!
# DL2bLean1.EBW.P6516_10_12_4_17n.WM (dl2bLean1 gen_wm_v1, 2026-12-13): the E_B MONO part-B kill of monoSs1's window 6516_10_12_4_17n

Record -, tight cell `K03HGK3.TightB.CL.L06516.R10` (12), sub-box / s-slab of monoSs1's window_slabs row (S1: rcurveF3 gen_f3clts_v14 --s1only),
part-B labels [24, 25], E_B data E (ebEng1 ebgt_emit v7.10 --mode3, Mono parts [2 c] of the even labels, odd twins vacuous).
**`kill`**: for every positive-rK base region `Rg` of Mono points (`hRgM : ∀ p ∈ Rg, GBRestQ.MonoGP3n p`; monoSs1:
`Rg = RHOES.MG.rgPosQ Q` with `hQ : ∀ p, Q p → GBRestQ.MonoGP3n p`) the label part B of the window base set is killed
(`DL2bLean1.EBCL2.restBoxKillAll_CLW_EBM`). Standard axioms only.
-/

namespace DL2bLean1.EBW.P6516_10_12_4_17n.WM

open HA1.GK HA1.GK.TM2 L8B.F1.Iv MinkALeaf MinkA.CoreK1.R5 RCF2.EC

noncomputable section

theorem hno11 : ∀ i < (leafBoxes RHOESH2.NEGS1.L06516.S10_12_4_17.t1 (RCF3.CLConsT.sbox RHOESH2.NEGS1.L06516.S10_12_4_17.cuS RHOESH2.NEGS1.L06516.S10_12_4_17.cvS RHOESH2.NEGS1.L06516.S10_12_4_17.huS RHOESH2.NEGS1.L06516.S10_12_4_17.hvS RHOESH2.NEGS1.L06516.S10_12_4_17.scS RHOESH2.NEGS1.L06516.S10_12_4_17.srS)).length,
    ∀ sL ∈ RHOESH2.NEGS1.L06516.S10_12_4_17.outsOf i, sL.1 ≠ 11 := by
  intro i hi
  rw [RHOESH2.NEGS1.L06516.S10_12_4_17.len1] at hi
  interval_cases i <;> decide +kernel

theorem hnoR : ∀ i < (leafBoxes RHOESH2.NEGS1.L06516.S10_12_4_17.t1 (RCF3.CLConsT.sbox RHOESH2.NEGS1.L06516.S10_12_4_17.cuS RHOESH2.NEGS1.L06516.S10_12_4_17.cvS RHOESH2.NEGS1.L06516.S10_12_4_17.huS RHOESH2.NEGS1.L06516.S10_12_4_17.hvS RHOESH2.NEGS1.L06516.S10_12_4_17.scS RHOESH2.NEGS1.L06516.S10_12_4_17.srS)).length,
    ∀ sL ∈ RHOESH2.NEGS1.L06516.S10_12_4_17.outsOf i, sL.1 ≠ 8 ∧ sL.1 ≠ 9 ∧ sL.1 ≠ 10 ∧ sL.1 ≠ 12 ∧ sL.1 < 120 := by
  intro i hi
  rw [RHOESH2.NEGS1.L06516.S10_12_4_17.len1] at hi
  interval_cases i <;> decide +kernel

theorem hparts : ∀ c < 48, c % 2 = 0 → E.partsF c ≠ [] ∧ ∀ k ∈ E.partsF c, k = 2 * c ∨ (k = 1000 + c ∧ c < 16) := by
  decide +kernel

theorem hpk : ∀ c ∈ E.SL, ∀ pk ∈ E.partsF c, pk < 96 ∧ pk % 2 = 0 := by
  decide +kernel

theorem hfsE : ∀ c ∈ E.SL, ∀ pk ∈ E.partsF c, E.fsE pk = E1D.EBLab.fsTM2 pk := by
  intro c hc pk hpk'
  exact DL2bLean1.EBCL2.fsOf_eq pk (by have := (hpk c hc pk hpk').1; omega)

theorem hcs : ∀ i < (leafBoxes RHOESH2.NEGS1.L06516.S10_12_4_17.t1 (RCF3.CLConsT.sbox RHOESH2.NEGS1.L06516.S10_12_4_17.cuS RHOESH2.NEGS1.L06516.S10_12_4_17.cvS RHOESH2.NEGS1.L06516.S10_12_4_17.huS RHOESH2.NEGS1.L06516.S10_12_4_17.hvS RHOESH2.NEGS1.L06516.S10_12_4_17.scS RHOESH2.NEGS1.L06516.S10_12_4_17.srS)).length,
    ∀ j < (leafBoxes (E.t2Of i) ((leafBoxes RHOESH2.NEGS1.L06516.S10_12_4_17.t1 (RCF3.CLConsT.sbox RHOESH2.NEGS1.L06516.S10_12_4_17.cuS RHOESH2.NEGS1.L06516.S10_12_4_17.cvS RHOESH2.NEGS1.L06516.S10_12_4_17.huS RHOESH2.NEGS1.L06516.S10_12_4_17.hvS RHOESH2.NEGS1.L06516.S10_12_4_17.scS RHOESH2.NEGS1.L06516.S10_12_4_17.srS)).getD i
      ([], []))).length, DL2bLean1.EBCL2.CsGood (E.csOf i j) (E.TnOf i j) := by
  decide +kernel

/-- **the E_B MONO part-B kill of the window** -/
theorem kill (Rg : Set RG.GPt) (hRg : ∀ p ∈ Rg, ∃ r : ℝ, 0 < r ∧ p.2.2.2.2 = (r : ℂ))
    (hRgM : ∀ p ∈ Rg, GBRestQ.MonoGP3n p) :
    RG.RestBoxKillAll (E1Leaf.LabelPart.LabRegion (RCF3.CLVacNBV2.CLSetTSneg RHOESH2.NEGS1.L06516.S10_12_4_17.cRec K03HGK3.TightB.CL.L06516.R10.qa_12
      K03HGK3.TightB.CL.L06516.R10.ha_12 K03HGK3.TightB.CL.L06516.R10.qb_12 K03HGK3.TightB.CL.L06516.R10.hb_12
      RHOESH2.NEGS1.L06516.S10_12_4_17.cuS RHOESH2.NEGS1.L06516.S10_12_4_17.cvS RHOESH2.NEGS1.L06516.S10_12_4_17.huS RHOESH2.NEGS1.L06516.S10_12_4_17.hvS RHOESH2.NEGS1.L06516.S10_12_4_17.scS RHOESH2.NEGS1.L06516.S10_12_4_17.srS Rg)
      [24, 25]) :=
  DL2bLean1.EBCL2N.restBoxKillAll_CLW_EBMneg RHOESH2.NEGS1.L06516.S10_12_4_17.cRec RHOESH2.NEGS1.L06516.S10_12_4_17.hch K03HGK3.TightB.CL.L06516.R10.X3_12
    K03HGK3.TightB.CL.L06516.R10.qa_12 K03HGK3.TightB.CL.L06516.R10.ha_12 K03HGK3.TightB.CL.L06516.R10.qb_12
    K03HGK3.TightB.CL.L06516.R10.hb_12 RHOESH2.NEGS1.L06516.S10_12_4_17.scI RHOESH2.NEGS1.L06516.S10_12_4_17.lcI (by decide) (by decide) RHOESH2.NEGS1.L06516.S10_12_4_17.hscI RHOESH2.NEGS1.L06516.S10_12_4_17.hlcI
    K03HGK3.TightB.CL.L06516.R10.tight_12 RHOESH2.NEGS1.L06516.S10_12_4_17.kS.1 RHOESH2.NEGS1.L06516.S10_12_4_17.kS.2.1 RHOESH2.NEGS1.L06516.S10_12_4_17.kS.2.2 RHOESH2.NEGS1.L06516.S10_12_4_17.cuS RHOESH2.NEGS1.L06516.S10_12_4_17.cvS RHOESH2.NEGS1.L06516.S10_12_4_17.huS RHOESH2.NEGS1.L06516.S10_12_4_17.hvS RHOESH2.NEGS1.L06516.S10_12_4_17.scS RHOESH2.NEGS1.L06516.S10_12_4_17.srS
    RHOESH2.NEGS1.L06516.S10_12_4_17.t1 RHOESH2.NEGS1.L06516.S10_12_4_17.outsOf Rg hRg hRgM RHOESH2.NEGS1.L06516.S10_12_4_17.hok1 hno11 hno11 E.SL E.Rf E.gS E.gL E.gB E.partsF hparts hpk E.hgT E.hchk
    E.fsE hfsE E.t2Of E.csOf E.midS E.midL E.bTOf E.t3Of E.TnOf hnoR
    (fun i hi j hj => E.hok2 i (by rw [RHOESH2.NEGS1.L06516.S10_12_4_17.len1] at hi; exact hi) j hj) hcs

end

end DL2bLean1.EBW.P6516_10_12_4_17n.WM

#print axioms DL2bLean1.EBW.P6516_10_12_4_17n.WM.kill
