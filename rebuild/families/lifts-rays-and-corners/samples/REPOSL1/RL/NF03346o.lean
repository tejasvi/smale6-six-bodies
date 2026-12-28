import REPOSL1.RL.F03346
import LKEQ.RBQa00005
import LK1EA.GlueNV1
import H1bFQ2G.MonoRgSV1
import H1bFQ2G.CongrV1
import H1bFQ2G.S12V1
import H1bFQ2G.FullLV1
import H1bFQ2G.FullLCellV1
import GBRayLow_v3

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! # REPOSL1.RL.NF03346o (reposL1 emit_gapjoin_r2.py): the FC1 slabs of my ray rows below their s_lo, ALL labels (`hRg : ∀ p ∈ Rg, p ∈ H1bFQ2G.RgS0`). Standard axioms only. -/

namespace REPOSL1.RL.NF03346o

namespace R181r54
noncomputable abbrev dP : RG.Eng.PCert := REPOSL1.RL.F03346.R181r54.dP
theorem ag0 : H1bFQ2G.agreeB LKEQ.R181r54.dP dP = true := by decide +kernel
/-- `[0.2294, 0.3500]`: zeta = 1 by the ray leaf, the other labels by `LKEQ.R181r54`; every slab box inside -/
theorem kp0 (c : RG.Eng.Cert) (hc : c.huge = false) (hT : RG.Eng.TightOK c dP) (hnd : RG.Eng.ndOK c = true)
    (hpos : ∀ r2 r3 : ℝ, c.prect.memR r2 r3 → 0 < r2 ∧ 0 < r3) (Rg : Set RG.GPt) (hRg : ∀ p ∈ Rg, p ∈ H1bFQ2G.RgS0)
    (B : MinkALeaf.BoxL) (hB : LK1EA.GlueN.subBox B LKEQ.R181r54.B0 = true) :
    RG.RestBoxKillAll (RCF2.EP.cellGPP c dP false B MinkA.CoreK1.R5.chartK1 Rg) :=
  LK1EA.GlueN.killAll_of_z1_ne c dP false B MinkA.CoreK1.R5.chartK1 Rg (REPOSL1.RL.F03346.R181r54.killZ1 c hc hT hnd hpos B Rg)
    (H1bFQ2G.kill_transfer c ag0 false B MinkA.CoreK1.R5.chartK1 (Rg ∩ {p | RCF2.zetap p ≠ 1})
      (fun hT' => LKEQ.R181r54.killNeW c hc hT' hnd hpos B hB Rg (fun p hp => H1bFQ2G.hRgS0 p (hRg p hp))
        (fun p hp rho eps eps3 hBs => by
          obtain ⟨h1, h2, h3⟩ := H1bFQ2G.mono_facts_rgS0_B p (hRg p hp) rho eps eps3 hBs
          exact ⟨h1, h2, h3⟩)) hT)
namespace S0
noncomputable abbrev dP : RG.Eng.PCert := REPOSL1.RL.NF03346o.R181r54.dP
noncomputable abbrev B0 : MinkALeaf.BoxL := E1Leaf.LPK.slabB dP 350225809942358071912379 72898226922762139234784
/-- slab s0, ALL labels, interface of the FC1 record glue (kind zsplit) -/
theorem kill (c : RG.Eng.Cert) (hc : c.huge = false) (hT : RG.Eng.TightOK c dP) (hnd : RG.Eng.ndOK c = true)
    (hpos : ∀ r2 r3 : ℝ, c.prect.memR r2 r3 → 0 < r2 ∧ 0 < r3) (Rg : Set RG.GPt) (hRg : ∀ p ∈ Rg, p ∈ H1bFQ2G.RgS0) :
    RG.RestBoxKillAll (RCF2.EP.cellGPP c dP false B0 MinkA.CoreK1.R5.chartK1 Rg) :=
  REPOSL1.RL.NF03346o.R181r54.kp0 c hc hT hnd hpos Rg hRg B0 (by decide +kernel)
end S0
end R181r54

end REPOSL1.RL.NF03346o

#print axioms REPOSL1.RL.NF03346o.R181r54.S0.kill
