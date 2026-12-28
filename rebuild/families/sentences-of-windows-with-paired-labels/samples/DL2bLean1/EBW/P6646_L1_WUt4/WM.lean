import DL2bLean1.EB.CLGlueV3PA2B
import DL2bLean1.EBW.P6646_L1_WUt4.KQ0
import DL2bLean1.EBW.P6646_L1_WUt4.KQ1
import DL2bLean1.EBW.P6646_L1_WUt4.KQ2
import DL2bLean1.EBW.P6646_L1_WUt4.KQ3
import DL2bLean1.EBW.P6646_L1_WUt4.KQ4
import DL2bLean1.EBW.P6646_L1_WUt4.KQ5

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-!
# DL2bLean1.EBW.P6646_L1_WUt4.WM (dl2bLean1 gen_wm_joinN_v1, 2026-12-18): the E_B MONO part-B kill of the CL window 6646_L1_WUt4

Joined from 6 label-part kills (`KQ0.kill` [0, 1, 2, 3, 4, 5, 6, 7], `KQ1.kill` [8, 9, 10, 11, 12, 13, 14, 15], `KQ2.kill` [16, 17, 18, 19, 20, 21, 22, 23], `KQ3.kill` [24, 25, 26, 27, 28, 29, 30, 31], `KQ4.kill` [32, 33, 34, 35, 36, 37, 38, 39], `KQ5.kill` [40, 41, 42, 43, 44, 45, 46, 47]) by nested `DL2bLean1.EBCL3P.kill_join2` (PartOK by decide).
**`kill`**: for every positive-rK base region `Rg` of Mono points the part-B label list of the window base set is killed.
Standard axioms only.
-/

namespace DL2bLean1.EBW.P6646_L1_WUt4.WM

noncomputable section

/-- **the E_B MONO part-B kill of the window** -/
theorem kill (Rg : Set RG.GPt) (hRg : ∀ p ∈ Rg, ∃ r : ℝ, 0 < r ∧ p.2.2.2.2 = (r : ℂ))
    (hRgM : ∀ p ∈ Rg, GBRestQ.MonoGP3n p) :
    RG.RestBoxKillAll (E1Leaf.LabelPart.LabRegion (RCF3.CLConsT.CLSetTS S1.cRec K03HGK3.TightBK256.CL.L06646.R191C000.qa_001
      K03HGK3.TightBK256.CL.L06646.R191C000.ha_001 K03HGK3.TightBK256.CL.L06646.R191C000.qb_001 K03HGK3.TightBK256.CL.L06646.R191C000.hb_001
      S1.cuS S1.cvS S1.huS S1.hvS S1.scS S1.srS Rg)
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]) :=
  DL2bLean1.EBCL3P.kill_join2 _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47] [0, 1, 2, 3, 4, 5, 6, 7] [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47] (by decide) (KQ0.kill Rg hRg hRgM)
      (DL2bLean1.EBCL3P.kill_join2 _ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47] [8, 9, 10, 11, 12, 13, 14, 15] [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47] (by decide) (KQ1.kill Rg hRg hRgM)
      (DL2bLean1.EBCL3P.kill_join2 _ [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47] [16, 17, 18, 19, 20, 21, 22, 23] [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47] (by decide) (KQ2.kill Rg hRg hRgM)
      (DL2bLean1.EBCL3P.kill_join2 _ [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47] [24, 25, 26, 27, 28, 29, 30, 31] [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47] (by decide) (KQ3.kill Rg hRg hRgM)
      (DL2bLean1.EBCL3P.kill_join2 _ [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47] [32, 33, 34, 35, 36, 37, 38, 39] [40, 41, 42, 43, 44, 45, 46, 47] (by decide) (KQ4.kill Rg hRg hRgM)
      (DL2bLean1.EBCL3P.kill_join2 _ [40, 41, 42, 43, 44, 45, 46, 47] [40, 41, 42, 43, 44, 45, 46, 47] [40, 41, 42, 43, 44, 45, 46, 47] (by decide) (KQ5.kill Rg hRg hRgM) (KQ5.kill Rg hRg hRgM))))))

end

end DL2bLean1.EBW.P6646_L1_WUt4.WM

#print axioms DL2bLean1.EBW.P6646_L1_WUt4.WM.kill
