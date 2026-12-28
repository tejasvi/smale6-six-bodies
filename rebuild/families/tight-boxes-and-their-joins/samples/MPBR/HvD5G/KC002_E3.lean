import MPBR.HvDead5B0
import SymTMRotP.KC002.E3

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

/-! # MPBR.HvD5G.KC002_E3 (minkH1 dead5_glue_emit_v1): lane-B E_B residue sections closed by symTMrot1's t-free DeadOK5 record kills
of `SymTMRotP.KC002.E3` (one theorem per section, generic in the parent cert, every window). Standard axioms only. -/

namespace MPBR.HvD5G.KC002_E3

open MinkALeaf

/-- section b1prod3_b1xb1v5s42c1_colW_k0_r6s0 (windows 0, sigma 0): symTMrot1 DeadOK5 kill `SymTMRot.Prod.KC002.E3.R0.killP` -/
theorem dk_b1prod3_b1xb1v5s42c1_colW_k0_r6s0 (c : RG.Eng.Cert) (hc : c.huge = false) (hT : MPBR.TightR.TightOKR c (KCP.Pack.pcertOf 88 (MPBR.Prod.b1prod3_b1xb1v5s42c1_colW_k0.Ds.getD 6 0))) (hnd : RG.Eng.ndOK c = true)
    (hpos : ∀ r2 r3 : ℝ, c.prect.memR (RGC1H4.EngR.sOf r2 r3) (RGC1H4.EngR.dOf r2 r3) → 0 < r2 ∧ 0 < r3)
    (B0 : BoxL) (chart : RG.GPt → ℝ × ℝ) (Rg : Set RG.GPt) (hRgG : ∀ p ∈ Rg, HVRK.LV.GaugeMonoR p) (X : Set RG.GPt) :
    RG.RestBoxKillAll (MPBR.StageR.cellGPPR c (KCP.Pack.pcertOf 88 (MPBR.Prod.b1prod3_b1xb1v5s42c1_colW_k0.Ds.getD 6 0)) false B0 chart Rg ∩ X) :=
  MPBR.HvDead5B0.recKill0 c hc (KCP.Pack.pcertOf 88 (MPBR.Prod.b1prod3_b1xb1v5s42c1_colW_k0.Ds.getD 6 0)) hT hnd hpos B0 chart Rg hRgG X (SymTMRot.Prod.KC002.E3.R0.killP X)

end MPBR.HvD5G.KC002_E3

#print axioms MPBR.HvD5G.KC002_E3.dk_b1prod3_b1xb1v5s42c1_colW_k0_r6s0

