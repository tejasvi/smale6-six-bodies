import CPZR.XEKZ9I00001
import LK1EA.GlueNV1
import H1bFQ2G.FullLCellV1
import H1bFQ2G.CongrV1
import H1bFQ2G.S12V1
import GBRayLow_v3

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! # FC1K1C.F1CM1.EKF100502 (fc1OpenD1 k1cell/k1cell_emit_v2.awk): cells of one tight row for the FC1 record glue (kind zsplit): the seven glue
slabs from the all-label leaf `CPZR.XEKZ9I00001.EKF100502.killAllW` (module `CPZR.XEKZ9I00001`, dP / B0 of `LKEQ.EKF100502`), zeta = 1 included.
Region H1bFQ2G.RgS0. Standard axioms only. -/

namespace FC1K1C.F1CM1.EKF100502

open MinkALeaf

noncomputable abbrev dP : RG.Eng.PCert := LKEQ.EKF100502.dP

namespace S0
noncomputable abbrev dP : RG.Eng.PCert := FC1K1C.F1CM1.EKF100502.dP
noncomputable abbrev B0 : MinkALeaf.BoxL := E1Leaf.LPK.slabB dP 350225809942358071912379 72898226922762139234784
theorem hsub : LK1EA.GlueN.subBox B0 LKEQ.EKF100502.B0 = true := by decide +kernel
/-- slab s0, ALL labels, interface of the FC1 record glue (kind zsplit) -/
theorem kill (c : RG.Eng.Cert) (hc : c.huge = false) (hT : RG.Eng.TightOK c dP) (hnd : RG.Eng.ndOK c = true)
    (hpos : ∀ r2 r3 : ℝ, c.prect.memR r2 r3 → 0 < r2 ∧ 0 < r3) (Rg : Set RG.GPt) (hRg : ∀ p ∈ Rg, p ∈ H1bFQ2G.RgS0) :
    RG.RestBoxKillAll (RCF2.EP.cellGPP c dP false B0 MinkA.CoreK1.R5.chartK1 Rg) :=
  CPZR.XEKZ9I00001.EKF100502.killAllW c hc hT hnd hpos B0 hsub Rg (fun p hp => H1bFQ2G.hRgS0 p (hRg p hp))
    (fun p hp rho eps eps3 hB => by
      obtain ⟨h1, h2, h3⟩ := H1bFQ2G.mono_facts_rgS0_B p (hRg p hp) rho eps eps3 hB
      exact ⟨h1, h2, h3⟩)
end S0

namespace S1
noncomputable abbrev dP : RG.Eng.PCert := FC1K1C.F1CM1.EKF100502.dP
noncomputable abbrev B0 : MinkALeaf.BoxL := E1Leaf.LPK.slabB dP 483570327845851669882470 60446290980731458735311
theorem hsub : LK1EA.GlueN.subBox B0 LKEQ.EKF100502.B0 = true := by decide +kernel
/-- slab s1, ALL labels, interface of the FC1 record glue (kind zsplit) -/
theorem kill (c : RG.Eng.Cert) (hc : c.huge = false) (hT : RG.Eng.TightOK c dP) (hnd : RG.Eng.ndOK c = true)
    (hpos : ∀ r2 r3 : ℝ, c.prect.memR r2 r3 → 0 < r2 ∧ 0 < r3) (Rg : Set RG.GPt) (hRg : ∀ p ∈ Rg, p ∈ H1bFQ2G.RgS0) :
    RG.RestBoxKillAll (RCF2.EP.cellGPP c dP false B0 MinkA.CoreK1.R5.chartK1 Rg) :=
  CPZR.XEKZ9I00001.EKF100502.killAllW c hc hT hnd hpos B0 hsub Rg (fun p hp => H1bFQ2G.hRgS0 p (hRg p hp))
    (fun p hp rho eps eps3 hB => by
      obtain ⟨h1, h2, h3⟩ := H1bFQ2G.mono_facts_rgS0_B p (hRg p hp) rho eps eps3 hB
      exact ⟨h1, h2, h3⟩)
end S1

namespace S2
noncomputable abbrev dP : RG.Eng.PCert := FC1K1C.F1CM1.EKF100502.dP
noncomputable abbrev B0 : MinkALeaf.BoxL := E1Leaf.LPK.slabB dP 604462909807314587353088 60446290980731458735310
theorem hsub : LK1EA.GlueN.subBox B0 LKEQ.EKF100502.B0 = true := by decide +kernel
/-- slab s2, ALL labels, interface of the FC1 record glue (kind zsplit) -/
theorem kill (c : RG.Eng.Cert) (hc : c.huge = false) (hT : RG.Eng.TightOK c dP) (hnd : RG.Eng.ndOK c = true)
    (hpos : ∀ r2 r3 : ℝ, c.prect.memR r2 r3 → 0 < r2 ∧ 0 < r3) (Rg : Set RG.GPt) (hRg : ∀ p ∈ Rg, p ∈ H1bFQ2G.RgS0) :
    RG.RestBoxKillAll (RCF2.EP.cellGPP c dP false B0 MinkA.CoreK1.R5.chartK1 Rg) :=
  CPZR.XEKZ9I00001.EKF100502.killAllW c hc hT hnd hpos B0 hsub Rg (fun p hp => H1bFQ2G.hRgS0 p (hRg p hp))
    (fun p hp rho eps eps3 hB => by
      obtain ⟨h1, h2, h3⟩ := H1bFQ2G.mono_facts_rgS0_B p (hRg p hp) rho eps eps3 hB
      exact ⟨h1, h2, h3⟩)
end S2

namespace S3
noncomputable abbrev dP : RG.Eng.PCert := FC1K1C.F1CM1.EKF100502.dP
noncomputable abbrev B0 : MinkALeaf.BoxL := E1Leaf.LPK.slabB dP 725355491768777504823705 60446290980731458735311
theorem hsub : LK1EA.GlueN.subBox B0 LKEQ.EKF100502.B0 = true := by decide +kernel
/-- slab s3, ALL labels, interface of the FC1 record glue (kind zsplit) -/
theorem kill (c : RG.Eng.Cert) (hc : c.huge = false) (hT : RG.Eng.TightOK c dP) (hnd : RG.Eng.ndOK c = true)
    (hpos : ∀ r2 r3 : ℝ, c.prect.memR r2 r3 → 0 < r2 ∧ 0 < r3) (Rg : Set RG.GPt) (hRg : ∀ p ∈ Rg, p ∈ H1bFQ2G.RgS0) :
    RG.RestBoxKillAll (RCF2.EP.cellGPP c dP false B0 MinkA.CoreK1.R5.chartK1 Rg) :=
  CPZR.XEKZ9I00001.EKF100502.killAllW c hc hT hnd hpos B0 hsub Rg (fun p hp => H1bFQ2G.hRgS0 p (hRg p hp))
    (fun p hp rho eps eps3 hB => by
      obtain ⟨h1, h2, h3⟩ := H1bFQ2G.mono_facts_rgS0_B p (hRg p hp) rho eps eps3 hB
      exact ⟨h1, h2, h3⟩)
end S3

namespace S4
noncomputable abbrev dP : RG.Eng.PCert := FC1K1C.F1CM1.EKF100502.dP
noncomputable abbrev B0 : MinkALeaf.BoxL := E1Leaf.LPK.slabB dP 876471219220606151661977 90669436471097188102965
theorem hsub : LK1EA.GlueN.subBox B0 LKEQ.EKF100502.B0 = true := by decide +kernel
/-- slab s4, ALL labels, interface of the FC1 record glue (kind zsplit) -/
theorem kill (c : RG.Eng.Cert) (hc : c.huge = false) (hT : RG.Eng.TightOK c dP) (hnd : RG.Eng.ndOK c = true)
    (hpos : ∀ r2 r3 : ℝ, c.prect.memR r2 r3 → 0 < r2 ∧ 0 < r3) (Rg : Set RG.GPt) (hRg : ∀ p ∈ Rg, p ∈ H1bFQ2G.RgS0) :
    RG.RestBoxKillAll (RCF2.EP.cellGPP c dP false B0 MinkA.CoreK1.R5.chartK1 Rg) :=
  CPZR.XEKZ9I00001.EKF100502.killAllW c hc hT hnd hpos B0 hsub Rg (fun p hp => H1bFQ2G.hRgS0 p (hRg p hp))
    (fun p hp rho eps eps3 hB => by
      obtain ⟨h1, h2, h3⟩ := H1bFQ2G.mono_facts_rgS0_B p (hRg p hp) rho eps eps3 hB
      exact ⟨h1, h2, h3⟩)
end S4

namespace S5
noncomputable abbrev dP : RG.Eng.PCert := FC1K1C.F1CM1.EKF100502.dP
noncomputable abbrev B0 : MinkALeaf.BoxL := E1Leaf.LPK.slabB dP 1087791452489243331400617 120650796797539991635678
theorem hsub : LK1EA.GlueN.subBox B0 LKEQ.EKF100502.B0 = true := by decide +kernel
/-- slab s5, ALL labels, interface of the FC1 record glue (kind zsplit) -/
theorem kill (c : RG.Eng.Cert) (hc : c.huge = false) (hT : RG.Eng.TightOK c dP) (hnd : RG.Eng.ndOK c = true)
    (hpos : ∀ r2 r3 : ℝ, c.prect.memR r2 r3 → 0 < r2 ∧ 0 < r3) (Rg : Set RG.GPt) (hRg : ∀ p ∈ Rg, p ∈ H1bFQ2G.RgS0) :
    RG.RestBoxKillAll (RCF2.EP.cellGPP c dP false B0 MinkA.CoreK1.R5.chartK1 Rg) :=
  CPZR.XEKZ9I00001.EKF100502.killAllW c hc hT hnd hpos B0 hsub Rg (fun p hp => H1bFQ2G.hRgS0 p (hRg p hp))
    (fun p hp rho eps eps3 hB => by
      obtain ⟨h1, h2, h3⟩ := H1bFQ2G.mono_facts_rgS0_B p (hRg p hp) rho eps eps3 hB
      exact ⟨h1, h2, h3⟩)
end S5

namespace S6
noncomputable abbrev dP : RG.Eng.PCert := FC1K1C.F1CM1.EKF100502.dP
noncomputable abbrev B0 : MinkALeaf.BoxL := E1Leaf.LPK.slabB dP 1208684034450706248871234 241785163922925834943
theorem hsub : LK1EA.GlueN.subBox B0 LKEQ.EKF100502.B0 = true := by decide +kernel
/-- slab s6, ALL labels, interface of the FC1 record glue (kind zsplit) -/
theorem kill (c : RG.Eng.Cert) (hc : c.huge = false) (hT : RG.Eng.TightOK c dP) (hnd : RG.Eng.ndOK c = true)
    (hpos : ∀ r2 r3 : ℝ, c.prect.memR r2 r3 → 0 < r2 ∧ 0 < r3) (Rg : Set RG.GPt) (hRg : ∀ p ∈ Rg, p ∈ H1bFQ2G.RgS0) :
    RG.RestBoxKillAll (RCF2.EP.cellGPP c dP false B0 MinkA.CoreK1.R5.chartK1 Rg) :=
  CPZR.XEKZ9I00001.EKF100502.killAllW c hc hT hnd hpos B0 hsub Rg (fun p hp => H1bFQ2G.hRgS0 p (hRg p hp))
    (fun p hp rho eps eps3 hB => by
      obtain ⟨h1, h2, h3⟩ := H1bFQ2G.mono_facts_rgS0_B p (hRg p hp) rho eps eps3 hB
      exact ⟨h1, h2, h3⟩)
end S6

end FC1K1C.F1CM1.EKF100502
#print axioms FC1K1C.F1CM1.EKF100502.S0.kill
#print axioms FC1K1C.F1CM1.EKF100502.S1.kill
#print axioms FC1K1C.F1CM1.EKF100502.S2.kill
#print axioms FC1K1C.F1CM1.EKF100502.S3.kill
#print axioms FC1K1C.F1CM1.EKF100502.S4.kill
#print axioms FC1K1C.F1CM1.EKF100502.S5.kill
#print axioms FC1K1C.F1CM1.EKF100502.S6.kill
