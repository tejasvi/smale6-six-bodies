import SCEB1.JZB.S3.L05415N.B32L12
import SCE1.Gen.ProdP.S3.L05415N.B32L12
import SCEB1.S3ChainV1
import SCEB1.S3JoinV1
import RCF3.CLLeafCellsV4M
import E1Leaf.LabelPartV1

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-! # SCEB1.JFB.S3.L05415N.B32L12: the COMPLETE kills of the window sections of band box S3.L05415N.B32L12

9 rows; per row the S24 label partition [KEPT (production kill), WIN (`SCEB1.JZB.S3.L05415N.B32L12.<sid>.killWin`)]: `kill` (cap Q, eps = 1 and Mono on Q) and `killMono` (Q = GBRestQ.MonoGP3n) at the production section's own fields. Standard axioms only. -/

-- S3.L05415N.B32L12 section `S04`: KEPT `[0, 1, 4, 5, 8, 9, 12, 13, 16, 17, 20, 21, 24, 25, 28, 29, 32, 33, 40, 41, 44, 45]` from `SCE1.Gen.ProdP.S3.L05415N.B32L12.S04.kill`, WIN `[36, 37]` from `SCEB1.JZB.S3.L05415N.B32L12.S04.killWin`
namespace SCEB1.JFB.S3.L05415N.B32L12.S04

noncomputable section

theorem setEqJ (Rg : Set RG.GPt) :
    SCE1.S3ConsTN.S3SetTSN SCEB1.W.S3.L05415N.B32.S04L12B0pa3.S1.cRec K03HGK3.TightBK4.S3.L05415.R03.qa_02 K03HGK3.TightBK4.S3.L05415.R03.ha_02 K03HGK3.TightBK4.S3.L05415.R03.qb_02 K03HGK3.TightBK4.S3.L05415.R03.hb_02 SCEB1.W.S3.L05415N.B32.S04L12B0pa3.S1.cuS SCEB1.W.S3.L05415N.B32.S04L12B0pa3.S1.cvS SCEB1.W.S3.L05415N.B32.S04L12B0pa3.S1.huS SCEB1.W.S3.L05415N.B32.S04L12B0pa3.S1.hvS SCEB1.JZB.S3.L05415N.B32L12.S04.scZ SCEB1.JZB.S3.L05415N.B32L12.S04.srZ Rg =
    SCE1.S3ConsTN.S3SetTSN SCE1.Gen.ProdP.S3.L05415N.B32L12.S04.cRec K03HGK3.TightBK4.S3.L05415.R03.qa_02 K03HGK3.TightBK4.S3.L05415.R03.ha_02 K03HGK3.TightBK4.S3.L05415.R03.qb_02 K03HGK3.TightBK4.S3.L05415.R03.hb_02 SCE1.Gen.ProdP.S3.L05415N.B32L12.S04.cuS SCE1.Gen.ProdP.S3.L05415N.B32L12.S04.cvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S04.huS SCE1.Gen.ProdP.S3.L05415N.B32L12.S04.hvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S04.scS SCE1.Gen.ProdP.S3.L05415N.B32L12.S04.srS Rg := by
  first
  | rfl
  | (congr 1 <;> first | rfl | decide +kernel)

/-- **the complete window section kill** -/
theorem kill (Q : RG.GPt → Prop) (hQe : ∀ p, Q p → ∀ rho eps : ℂ, RCF2.BaseRel p rho eps → eps = 1)
    (hQM : ∀ p, Q p → GBRestQ.MonoGP3n p) :
    RG.RestBoxKillAll (SCE1.S3ConsTN.S3SetTSN SCE1.Gen.ProdP.S3.L05415N.B32L12.S04.cRec K03HGK3.TightBK4.S3.L05415.R03.qa_02 K03HGK3.TightBK4.S3.L05415.R03.ha_02 K03HGK3.TightBK4.S3.L05415.R03.qb_02 K03HGK3.TightBK4.S3.L05415.R03.hb_02 SCE1.Gen.ProdP.S3.L05415N.B32L12.S04.cuS SCE1.Gen.ProdP.S3.L05415N.B32L12.S04.cvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S04.huS SCE1.Gen.ProdP.S3.L05415N.B32L12.S04.hvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S04.scS SCE1.Gen.ProdP.S3.L05415N.B32L12.S04.srS (RCF3.CLLeafCells.rgPosQ Q)) := by
  refine E1Leaf.LabelPart.restBoxKillAll_of_label_partition _ MinkA.CoreK1.R5.S24 [[0, 1, 4, 5, 8, 9, 12, 13, 16, 17, 20, 21, 24, 25, 28, 29, 32, 33, 40, 41, 44, 45], [36, 37]] (by decide +kernel)
    (RCF3.CLLeafCells.hLabS24_of_Q Q hQe _ (fun p hp => hp.2.2.2)) ?_
  intro S hS
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl
  · first
    | exact SCEB1.S3Join.restBoxKillAll_mono (SCEB1.S3Join.labRegion_mono (by decide +kernel))
        (SCE1.Gen.ProdP.S3.L05415N.B32L12.S04.kill (RCF3.CLLeafCells.rgPosQ Q) (RCF3.CLLeafCells.rgPosQ_pos Q))
    | exact SCEB1.S3Join.restBoxKillAll_mono (SCEB1.S3Join.labRegion_mono (by decide +kernel))
        (SCEB1.S3Join.labKill_TSN SCE1.Gen.ProdP.S3.L05415N.B32L12.S04.cRec K03HGK3.TightBK4.S3.L05415.R03.qa_02 K03HGK3.TightBK4.S3.L05415.R03.ha_02 K03HGK3.TightBK4.S3.L05415.R03.qb_02 K03HGK3.TightBK4.S3.L05415.R03.hb_02 SCE1.Gen.ProdP.S3.L05415N.B32L12.S04.cuS SCE1.Gen.ProdP.S3.L05415N.B32L12.S04.cvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S04.huS SCE1.Gen.ProdP.S3.L05415N.B32L12.S04.hvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S04.scS SCE1.Gen.ProdP.S3.L05415N.B32L12.S04.srS _ SCE1.Gen.ProdP.S3.L05415N.B32L12.S04.kill (RCF3.CLLeafCells.rgPosQ Q) (RCF3.CLLeafCells.rgPosQ_pos Q))
  · rw [← setEqJ]
    exact SCEB1.JZB.S3.L05415N.B32L12.S04.killWin Q hQM

/-- the complete window section kill at the cap `Q = GBRestQ.MonoGP3n` -/
theorem killMono :
    RG.RestBoxKillAll (SCE1.S3ConsTN.S3SetTSN SCE1.Gen.ProdP.S3.L05415N.B32L12.S04.cRec K03HGK3.TightBK4.S3.L05415.R03.qa_02 K03HGK3.TightBK4.S3.L05415.R03.ha_02 K03HGK3.TightBK4.S3.L05415.R03.qb_02 K03HGK3.TightBK4.S3.L05415.R03.hb_02 SCE1.Gen.ProdP.S3.L05415N.B32L12.S04.cuS SCE1.Gen.ProdP.S3.L05415N.B32L12.S04.cvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S04.huS SCE1.Gen.ProdP.S3.L05415N.B32L12.S04.hvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S04.scS SCE1.Gen.ProdP.S3.L05415N.B32L12.S04.srS (RCF3.CLLeafCells.rgPosQ GBRestQ.MonoGP3n)) :=
  kill GBRestQ.MonoGP3n (fun p hM rho eps hB => GBRestQ.eps_one_of_monoGP p hM.1 rho eps hB hM.2.1) (fun _ h => h)

end

end SCEB1.JFB.S3.L05415N.B32L12.S04

-- S3.L05415N.B32L12 section `S05`: KEPT `[0, 1, 4, 5, 8, 9, 12, 13, 16, 17, 20, 21, 28, 29, 32, 33, 36, 37, 40, 41, 44, 45]` from `SCE1.Gen.ProdP.S3.L05415N.B32L12.S05.kill`, WIN `[24, 25]` from `SCEB1.JZB.S3.L05415N.B32L12.S05.killWin`
namespace SCEB1.JFB.S3.L05415N.B32L12.S05

noncomputable section

theorem setEqJ (Rg : Set RG.GPt) :
    SCE1.S3ConsTN.S3SetTSN SCEB1.W.S3.L05415N.B32.S05L12B0pa3.S1.cRec K03HGK3.TightBK4.S3.L05415.R03.qa_02 K03HGK3.TightBK4.S3.L05415.R03.ha_02 K03HGK3.TightBK4.S3.L05415.R03.qb_02 K03HGK3.TightBK4.S3.L05415.R03.hb_02 SCEB1.W.S3.L05415N.B32.S05L12B0pa3.S1.cuS SCEB1.W.S3.L05415N.B32.S05L12B0pa3.S1.cvS SCEB1.W.S3.L05415N.B32.S05L12B0pa3.S1.huS SCEB1.W.S3.L05415N.B32.S05L12B0pa3.S1.hvS SCEB1.JZB.S3.L05415N.B32L12.S05.scZ SCEB1.JZB.S3.L05415N.B32L12.S05.srZ Rg =
    SCE1.S3ConsTN.S3SetTSN SCE1.Gen.ProdP.S3.L05415N.B32L12.S05.cRec K03HGK3.TightBK4.S3.L05415.R03.qa_02 K03HGK3.TightBK4.S3.L05415.R03.ha_02 K03HGK3.TightBK4.S3.L05415.R03.qb_02 K03HGK3.TightBK4.S3.L05415.R03.hb_02 SCE1.Gen.ProdP.S3.L05415N.B32L12.S05.cuS SCE1.Gen.ProdP.S3.L05415N.B32L12.S05.cvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S05.huS SCE1.Gen.ProdP.S3.L05415N.B32L12.S05.hvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S05.scS SCE1.Gen.ProdP.S3.L05415N.B32L12.S05.srS Rg := by
  first
  | rfl
  | (congr 1 <;> first | rfl | decide +kernel)

/-- **the complete window section kill** -/
theorem kill (Q : RG.GPt → Prop) (hQe : ∀ p, Q p → ∀ rho eps : ℂ, RCF2.BaseRel p rho eps → eps = 1)
    (hQM : ∀ p, Q p → GBRestQ.MonoGP3n p) :
    RG.RestBoxKillAll (SCE1.S3ConsTN.S3SetTSN SCE1.Gen.ProdP.S3.L05415N.B32L12.S05.cRec K03HGK3.TightBK4.S3.L05415.R03.qa_02 K03HGK3.TightBK4.S3.L05415.R03.ha_02 K03HGK3.TightBK4.S3.L05415.R03.qb_02 K03HGK3.TightBK4.S3.L05415.R03.hb_02 SCE1.Gen.ProdP.S3.L05415N.B32L12.S05.cuS SCE1.Gen.ProdP.S3.L05415N.B32L12.S05.cvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S05.huS SCE1.Gen.ProdP.S3.L05415N.B32L12.S05.hvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S05.scS SCE1.Gen.ProdP.S3.L05415N.B32L12.S05.srS (RCF3.CLLeafCells.rgPosQ Q)) := by
  refine E1Leaf.LabelPart.restBoxKillAll_of_label_partition _ MinkA.CoreK1.R5.S24 [[0, 1, 4, 5, 8, 9, 12, 13, 16, 17, 20, 21, 28, 29, 32, 33, 36, 37, 40, 41, 44, 45], [24, 25]] (by decide +kernel)
    (RCF3.CLLeafCells.hLabS24_of_Q Q hQe _ (fun p hp => hp.2.2.2)) ?_
  intro S hS
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl
  · first
    | exact SCEB1.S3Join.restBoxKillAll_mono (SCEB1.S3Join.labRegion_mono (by decide +kernel))
        (SCE1.Gen.ProdP.S3.L05415N.B32L12.S05.kill (RCF3.CLLeafCells.rgPosQ Q) (RCF3.CLLeafCells.rgPosQ_pos Q))
    | exact SCEB1.S3Join.restBoxKillAll_mono (SCEB1.S3Join.labRegion_mono (by decide +kernel))
        (SCEB1.S3Join.labKill_TSN SCE1.Gen.ProdP.S3.L05415N.B32L12.S05.cRec K03HGK3.TightBK4.S3.L05415.R03.qa_02 K03HGK3.TightBK4.S3.L05415.R03.ha_02 K03HGK3.TightBK4.S3.L05415.R03.qb_02 K03HGK3.TightBK4.S3.L05415.R03.hb_02 SCE1.Gen.ProdP.S3.L05415N.B32L12.S05.cuS SCE1.Gen.ProdP.S3.L05415N.B32L12.S05.cvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S05.huS SCE1.Gen.ProdP.S3.L05415N.B32L12.S05.hvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S05.scS SCE1.Gen.ProdP.S3.L05415N.B32L12.S05.srS _ SCE1.Gen.ProdP.S3.L05415N.B32L12.S05.kill (RCF3.CLLeafCells.rgPosQ Q) (RCF3.CLLeafCells.rgPosQ_pos Q))
  · rw [← setEqJ]
    exact SCEB1.JZB.S3.L05415N.B32L12.S05.killWin Q hQM

/-- the complete window section kill at the cap `Q = GBRestQ.MonoGP3n` -/
theorem killMono :
    RG.RestBoxKillAll (SCE1.S3ConsTN.S3SetTSN SCE1.Gen.ProdP.S3.L05415N.B32L12.S05.cRec K03HGK3.TightBK4.S3.L05415.R03.qa_02 K03HGK3.TightBK4.S3.L05415.R03.ha_02 K03HGK3.TightBK4.S3.L05415.R03.qb_02 K03HGK3.TightBK4.S3.L05415.R03.hb_02 SCE1.Gen.ProdP.S3.L05415N.B32L12.S05.cuS SCE1.Gen.ProdP.S3.L05415N.B32L12.S05.cvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S05.huS SCE1.Gen.ProdP.S3.L05415N.B32L12.S05.hvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S05.scS SCE1.Gen.ProdP.S3.L05415N.B32L12.S05.srS (RCF3.CLLeafCells.rgPosQ GBRestQ.MonoGP3n)) :=
  kill GBRestQ.MonoGP3n (fun p hM rho eps hB => GBRestQ.eps_one_of_monoGP p hM.1 rho eps hB hM.2.1) (fun _ h => h)

end

end SCEB1.JFB.S3.L05415N.B32L12.S05

-- S3.L05415N.B32L12 section `S11`: KEPT `[0, 1, 4, 5, 8, 9, 12, 13, 16, 17, 20, 21, 24, 25, 32, 33, 36, 37, 40, 41, 44, 45]` from `SCE1.Gen.ProdP.S3.L05415N.B32L12.S11.kill`, WIN `[28, 29]` from `SCEB1.JZB.S3.L05415N.B32L12.S11.killWin`
namespace SCEB1.JFB.S3.L05415N.B32L12.S11

noncomputable section

theorem setEqJ (Rg : Set RG.GPt) :
    SCE1.S3ConsTN.S3SetTSN SCEB1.W.S3.L05415N.B32.S11L12B0pa3.S1.cRec K03HGK3.TightBK4.S3.L05415.R03.qa_02 K03HGK3.TightBK4.S3.L05415.R03.ha_02 K03HGK3.TightBK4.S3.L05415.R03.qb_02 K03HGK3.TightBK4.S3.L05415.R03.hb_02 SCEB1.W.S3.L05415N.B32.S11L12B0pa3.S1.cuS SCEB1.W.S3.L05415N.B32.S11L12B0pa3.S1.cvS SCEB1.W.S3.L05415N.B32.S11L12B0pa3.S1.huS SCEB1.W.S3.L05415N.B32.S11L12B0pa3.S1.hvS SCEB1.JZB.S3.L05415N.B32L12.S11.scZ SCEB1.JZB.S3.L05415N.B32L12.S11.srZ Rg =
    SCE1.S3ConsTN.S3SetTSN SCE1.Gen.ProdP.S3.L05415N.B32L12.S11.cRec K03HGK3.TightBK4.S3.L05415.R03.qa_02 K03HGK3.TightBK4.S3.L05415.R03.ha_02 K03HGK3.TightBK4.S3.L05415.R03.qb_02 K03HGK3.TightBK4.S3.L05415.R03.hb_02 SCE1.Gen.ProdP.S3.L05415N.B32L12.S11.cuS SCE1.Gen.ProdP.S3.L05415N.B32L12.S11.cvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S11.huS SCE1.Gen.ProdP.S3.L05415N.B32L12.S11.hvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S11.scS SCE1.Gen.ProdP.S3.L05415N.B32L12.S11.srS Rg := by
  first
  | rfl
  | (congr 1 <;> first | rfl | decide +kernel)

/-- **the complete window section kill** -/
theorem kill (Q : RG.GPt → Prop) (hQe : ∀ p, Q p → ∀ rho eps : ℂ, RCF2.BaseRel p rho eps → eps = 1)
    (hQM : ∀ p, Q p → GBRestQ.MonoGP3n p) :
    RG.RestBoxKillAll (SCE1.S3ConsTN.S3SetTSN SCE1.Gen.ProdP.S3.L05415N.B32L12.S11.cRec K03HGK3.TightBK4.S3.L05415.R03.qa_02 K03HGK3.TightBK4.S3.L05415.R03.ha_02 K03HGK3.TightBK4.S3.L05415.R03.qb_02 K03HGK3.TightBK4.S3.L05415.R03.hb_02 SCE1.Gen.ProdP.S3.L05415N.B32L12.S11.cuS SCE1.Gen.ProdP.S3.L05415N.B32L12.S11.cvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S11.huS SCE1.Gen.ProdP.S3.L05415N.B32L12.S11.hvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S11.scS SCE1.Gen.ProdP.S3.L05415N.B32L12.S11.srS (RCF3.CLLeafCells.rgPosQ Q)) := by
  refine E1Leaf.LabelPart.restBoxKillAll_of_label_partition _ MinkA.CoreK1.R5.S24 [[0, 1, 4, 5, 8, 9, 12, 13, 16, 17, 20, 21, 24, 25, 32, 33, 36, 37, 40, 41, 44, 45], [28, 29]] (by decide +kernel)
    (RCF3.CLLeafCells.hLabS24_of_Q Q hQe _ (fun p hp => hp.2.2.2)) ?_
  intro S hS
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl
  · first
    | exact SCEB1.S3Join.restBoxKillAll_mono (SCEB1.S3Join.labRegion_mono (by decide +kernel))
        (SCE1.Gen.ProdP.S3.L05415N.B32L12.S11.kill (RCF3.CLLeafCells.rgPosQ Q) (RCF3.CLLeafCells.rgPosQ_pos Q))
    | exact SCEB1.S3Join.restBoxKillAll_mono (SCEB1.S3Join.labRegion_mono (by decide +kernel))
        (SCEB1.S3Join.labKill_TSN SCE1.Gen.ProdP.S3.L05415N.B32L12.S11.cRec K03HGK3.TightBK4.S3.L05415.R03.qa_02 K03HGK3.TightBK4.S3.L05415.R03.ha_02 K03HGK3.TightBK4.S3.L05415.R03.qb_02 K03HGK3.TightBK4.S3.L05415.R03.hb_02 SCE1.Gen.ProdP.S3.L05415N.B32L12.S11.cuS SCE1.Gen.ProdP.S3.L05415N.B32L12.S11.cvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S11.huS SCE1.Gen.ProdP.S3.L05415N.B32L12.S11.hvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S11.scS SCE1.Gen.ProdP.S3.L05415N.B32L12.S11.srS _ SCE1.Gen.ProdP.S3.L05415N.B32L12.S11.kill (RCF3.CLLeafCells.rgPosQ Q) (RCF3.CLLeafCells.rgPosQ_pos Q))
  · rw [← setEqJ]
    exact SCEB1.JZB.S3.L05415N.B32L12.S11.killWin Q hQM

/-- the complete window section kill at the cap `Q = GBRestQ.MonoGP3n` -/
theorem killMono :
    RG.RestBoxKillAll (SCE1.S3ConsTN.S3SetTSN SCE1.Gen.ProdP.S3.L05415N.B32L12.S11.cRec K03HGK3.TightBK4.S3.L05415.R03.qa_02 K03HGK3.TightBK4.S3.L05415.R03.ha_02 K03HGK3.TightBK4.S3.L05415.R03.qb_02 K03HGK3.TightBK4.S3.L05415.R03.hb_02 SCE1.Gen.ProdP.S3.L05415N.B32L12.S11.cuS SCE1.Gen.ProdP.S3.L05415N.B32L12.S11.cvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S11.huS SCE1.Gen.ProdP.S3.L05415N.B32L12.S11.hvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S11.scS SCE1.Gen.ProdP.S3.L05415N.B32L12.S11.srS (RCF3.CLLeafCells.rgPosQ GBRestQ.MonoGP3n)) :=
  kill GBRestQ.MonoGP3n (fun p hM rho eps hB => GBRestQ.eps_one_of_monoGP p hM.1 rho eps hB hM.2.1) (fun _ h => h)

end

end SCEB1.JFB.S3.L05415N.B32L12.S11

-- S3.L05415N.B32L12 section `S08`: KEPT `[0, 1, 8, 9, 16, 17, 20, 21, 24, 25, 28, 29, 32, 33, 36, 37, 40, 41, 44, 45]` from `SCE1.Gen.ProdP.S3.L05415N.B32L12.S08.kill`, WIN `[4, 5, 12, 13]` from `SCEB1.JZB.S3.L05415N.B32L12.S08.killWin`
namespace SCEB1.JFB.S3.L05415N.B32L12.S08

noncomputable section

theorem setEqJ (Rg : Set RG.GPt) :
    SCE1.S3ConsTN.S3SetTSN SCEB1.W.S3.L05415N.B32.S08L12B0pa3.S1.cRec K03HGK3.TightBK4.S3.L05415.R03.qa_02 K03HGK3.TightBK4.S3.L05415.R03.ha_02 K03HGK3.TightBK4.S3.L05415.R03.qb_02 K03HGK3.TightBK4.S3.L05415.R03.hb_02 SCEB1.W.S3.L05415N.B32.S08L12B0pa3.S1.cuS SCEB1.W.S3.L05415N.B32.S08L12B0pa3.S1.cvS SCEB1.W.S3.L05415N.B32.S08L12B0pa3.S1.huS SCEB1.W.S3.L05415N.B32.S08L12B0pa3.S1.hvS SCEB1.JZB.S3.L05415N.B32L12.S08.scZ SCEB1.JZB.S3.L05415N.B32L12.S08.srZ Rg =
    SCE1.S3ConsTN.S3SetTSN SCE1.Gen.ProdP.S3.L05415N.B32L12.S08.cRec K03HGK3.TightBK4.S3.L05415.R03.qa_02 K03HGK3.TightBK4.S3.L05415.R03.ha_02 K03HGK3.TightBK4.S3.L05415.R03.qb_02 K03HGK3.TightBK4.S3.L05415.R03.hb_02 SCE1.Gen.ProdP.S3.L05415N.B32L12.S08.cuS SCE1.Gen.ProdP.S3.L05415N.B32L12.S08.cvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S08.huS SCE1.Gen.ProdP.S3.L05415N.B32L12.S08.hvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S08.scS SCE1.Gen.ProdP.S3.L05415N.B32L12.S08.srS Rg := by
  first
  | rfl
  | (congr 1 <;> first | rfl | decide +kernel)

/-- **the complete window section kill** -/
theorem kill (Q : RG.GPt → Prop) (hQe : ∀ p, Q p → ∀ rho eps : ℂ, RCF2.BaseRel p rho eps → eps = 1)
    (hQM : ∀ p, Q p → GBRestQ.MonoGP3n p) :
    RG.RestBoxKillAll (SCE1.S3ConsTN.S3SetTSN SCE1.Gen.ProdP.S3.L05415N.B32L12.S08.cRec K03HGK3.TightBK4.S3.L05415.R03.qa_02 K03HGK3.TightBK4.S3.L05415.R03.ha_02 K03HGK3.TightBK4.S3.L05415.R03.qb_02 K03HGK3.TightBK4.S3.L05415.R03.hb_02 SCE1.Gen.ProdP.S3.L05415N.B32L12.S08.cuS SCE1.Gen.ProdP.S3.L05415N.B32L12.S08.cvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S08.huS SCE1.Gen.ProdP.S3.L05415N.B32L12.S08.hvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S08.scS SCE1.Gen.ProdP.S3.L05415N.B32L12.S08.srS (RCF3.CLLeafCells.rgPosQ Q)) := by
  refine E1Leaf.LabelPart.restBoxKillAll_of_label_partition _ MinkA.CoreK1.R5.S24 [[0, 1, 8, 9, 16, 17, 20, 21, 24, 25, 28, 29, 32, 33, 36, 37, 40, 41, 44, 45], [4, 5, 12, 13]] (by decide +kernel)
    (RCF3.CLLeafCells.hLabS24_of_Q Q hQe _ (fun p hp => hp.2.2.2)) ?_
  intro S hS
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl
  · first
    | exact SCEB1.S3Join.restBoxKillAll_mono (SCEB1.S3Join.labRegion_mono (by decide +kernel))
        (SCE1.Gen.ProdP.S3.L05415N.B32L12.S08.kill (RCF3.CLLeafCells.rgPosQ Q) (RCF3.CLLeafCells.rgPosQ_pos Q))
    | exact SCEB1.S3Join.restBoxKillAll_mono (SCEB1.S3Join.labRegion_mono (by decide +kernel))
        (SCEB1.S3Join.labKill_TSN SCE1.Gen.ProdP.S3.L05415N.B32L12.S08.cRec K03HGK3.TightBK4.S3.L05415.R03.qa_02 K03HGK3.TightBK4.S3.L05415.R03.ha_02 K03HGK3.TightBK4.S3.L05415.R03.qb_02 K03HGK3.TightBK4.S3.L05415.R03.hb_02 SCE1.Gen.ProdP.S3.L05415N.B32L12.S08.cuS SCE1.Gen.ProdP.S3.L05415N.B32L12.S08.cvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S08.huS SCE1.Gen.ProdP.S3.L05415N.B32L12.S08.hvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S08.scS SCE1.Gen.ProdP.S3.L05415N.B32L12.S08.srS _ SCE1.Gen.ProdP.S3.L05415N.B32L12.S08.kill (RCF3.CLLeafCells.rgPosQ Q) (RCF3.CLLeafCells.rgPosQ_pos Q))
  · rw [← setEqJ]
    exact SCEB1.JZB.S3.L05415N.B32L12.S08.killWin Q hQM

/-- the complete window section kill at the cap `Q = GBRestQ.MonoGP3n` -/
theorem killMono :
    RG.RestBoxKillAll (SCE1.S3ConsTN.S3SetTSN SCE1.Gen.ProdP.S3.L05415N.B32L12.S08.cRec K03HGK3.TightBK4.S3.L05415.R03.qa_02 K03HGK3.TightBK4.S3.L05415.R03.ha_02 K03HGK3.TightBK4.S3.L05415.R03.qb_02 K03HGK3.TightBK4.S3.L05415.R03.hb_02 SCE1.Gen.ProdP.S3.L05415N.B32L12.S08.cuS SCE1.Gen.ProdP.S3.L05415N.B32L12.S08.cvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S08.huS SCE1.Gen.ProdP.S3.L05415N.B32L12.S08.hvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S08.scS SCE1.Gen.ProdP.S3.L05415N.B32L12.S08.srS (RCF3.CLLeafCells.rgPosQ GBRestQ.MonoGP3n)) :=
  kill GBRestQ.MonoGP3n (fun p hM rho eps hB => GBRestQ.eps_one_of_monoGP p hM.1 rho eps hB hM.2.1) (fun _ h => h)

end

end SCEB1.JFB.S3.L05415N.B32L12.S08

-- S3.L05415N.B32L12 section `S09`: KEPT `[0, 1, 4, 5, 12, 13, 16, 17, 20, 21, 24, 25, 28, 29, 32, 33, 36, 37, 40, 41]` from `SCE1.Gen.ProdP.S3.L05415N.B32L12.S09.kill`, WIN `[8, 9, 44, 45]` from `SCEB1.JZB.S3.L05415N.B32L12.S09.killWin`
namespace SCEB1.JFB.S3.L05415N.B32L12.S09

noncomputable section

theorem setEqJ (Rg : Set RG.GPt) :
    SCE1.S3ConsTN.S3SetTSN SCEB1.W.S3.L05415N.B32.S09L12B0pa3.S1.cRec K03HGK3.TightBK4.S3.L05415.R03.qa_02 K03HGK3.TightBK4.S3.L05415.R03.ha_02 K03HGK3.TightBK4.S3.L05415.R03.qb_02 K03HGK3.TightBK4.S3.L05415.R03.hb_02 SCEB1.W.S3.L05415N.B32.S09L12B0pa3.S1.cuS SCEB1.W.S3.L05415N.B32.S09L12B0pa3.S1.cvS SCEB1.W.S3.L05415N.B32.S09L12B0pa3.S1.huS SCEB1.W.S3.L05415N.B32.S09L12B0pa3.S1.hvS SCEB1.JZB.S3.L05415N.B32L12.S09.scZ SCEB1.JZB.S3.L05415N.B32L12.S09.srZ Rg =
    SCE1.S3ConsTN.S3SetTSN SCE1.Gen.ProdP.S3.L05415N.B32L12.S09.cRec K03HGK3.TightBK4.S3.L05415.R03.qa_02 K03HGK3.TightBK4.S3.L05415.R03.ha_02 K03HGK3.TightBK4.S3.L05415.R03.qb_02 K03HGK3.TightBK4.S3.L05415.R03.hb_02 SCE1.Gen.ProdP.S3.L05415N.B32L12.S09.cuS SCE1.Gen.ProdP.S3.L05415N.B32L12.S09.cvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S09.huS SCE1.Gen.ProdP.S3.L05415N.B32L12.S09.hvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S09.scS SCE1.Gen.ProdP.S3.L05415N.B32L12.S09.srS Rg := by
  first
  | rfl
  | (congr 1 <;> first | rfl | decide +kernel)

/-- **the complete window section kill** -/
theorem kill (Q : RG.GPt → Prop) (hQe : ∀ p, Q p → ∀ rho eps : ℂ, RCF2.BaseRel p rho eps → eps = 1)
    (hQM : ∀ p, Q p → GBRestQ.MonoGP3n p) :
    RG.RestBoxKillAll (SCE1.S3ConsTN.S3SetTSN SCE1.Gen.ProdP.S3.L05415N.B32L12.S09.cRec K03HGK3.TightBK4.S3.L05415.R03.qa_02 K03HGK3.TightBK4.S3.L05415.R03.ha_02 K03HGK3.TightBK4.S3.L05415.R03.qb_02 K03HGK3.TightBK4.S3.L05415.R03.hb_02 SCE1.Gen.ProdP.S3.L05415N.B32L12.S09.cuS SCE1.Gen.ProdP.S3.L05415N.B32L12.S09.cvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S09.huS SCE1.Gen.ProdP.S3.L05415N.B32L12.S09.hvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S09.scS SCE1.Gen.ProdP.S3.L05415N.B32L12.S09.srS (RCF3.CLLeafCells.rgPosQ Q)) := by
  refine E1Leaf.LabelPart.restBoxKillAll_of_label_partition _ MinkA.CoreK1.R5.S24 [[0, 1, 4, 5, 12, 13, 16, 17, 20, 21, 24, 25, 28, 29, 32, 33, 36, 37, 40, 41], [8, 9, 44, 45]] (by decide +kernel)
    (RCF3.CLLeafCells.hLabS24_of_Q Q hQe _ (fun p hp => hp.2.2.2)) ?_
  intro S hS
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl
  · first
    | exact SCEB1.S3Join.restBoxKillAll_mono (SCEB1.S3Join.labRegion_mono (by decide +kernel))
        (SCE1.Gen.ProdP.S3.L05415N.B32L12.S09.kill (RCF3.CLLeafCells.rgPosQ Q) (RCF3.CLLeafCells.rgPosQ_pos Q))
    | exact SCEB1.S3Join.restBoxKillAll_mono (SCEB1.S3Join.labRegion_mono (by decide +kernel))
        (SCEB1.S3Join.labKill_TSN SCE1.Gen.ProdP.S3.L05415N.B32L12.S09.cRec K03HGK3.TightBK4.S3.L05415.R03.qa_02 K03HGK3.TightBK4.S3.L05415.R03.ha_02 K03HGK3.TightBK4.S3.L05415.R03.qb_02 K03HGK3.TightBK4.S3.L05415.R03.hb_02 SCE1.Gen.ProdP.S3.L05415N.B32L12.S09.cuS SCE1.Gen.ProdP.S3.L05415N.B32L12.S09.cvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S09.huS SCE1.Gen.ProdP.S3.L05415N.B32L12.S09.hvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S09.scS SCE1.Gen.ProdP.S3.L05415N.B32L12.S09.srS _ SCE1.Gen.ProdP.S3.L05415N.B32L12.S09.kill (RCF3.CLLeafCells.rgPosQ Q) (RCF3.CLLeafCells.rgPosQ_pos Q))
  · rw [← setEqJ]
    exact SCEB1.JZB.S3.L05415N.B32L12.S09.killWin Q hQM

/-- the complete window section kill at the cap `Q = GBRestQ.MonoGP3n` -/
theorem killMono :
    RG.RestBoxKillAll (SCE1.S3ConsTN.S3SetTSN SCE1.Gen.ProdP.S3.L05415N.B32L12.S09.cRec K03HGK3.TightBK4.S3.L05415.R03.qa_02 K03HGK3.TightBK4.S3.L05415.R03.ha_02 K03HGK3.TightBK4.S3.L05415.R03.qb_02 K03HGK3.TightBK4.S3.L05415.R03.hb_02 SCE1.Gen.ProdP.S3.L05415N.B32L12.S09.cuS SCE1.Gen.ProdP.S3.L05415N.B32L12.S09.cvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S09.huS SCE1.Gen.ProdP.S3.L05415N.B32L12.S09.hvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S09.scS SCE1.Gen.ProdP.S3.L05415N.B32L12.S09.srS (RCF3.CLLeafCells.rgPosQ GBRestQ.MonoGP3n)) :=
  kill GBRestQ.MonoGP3n (fun p hM rho eps hB => GBRestQ.eps_one_of_monoGP p hM.1 rho eps hB hM.2.1) (fun _ h => h)

end

end SCEB1.JFB.S3.L05415N.B32L12.S09

-- S3.L05415N.B32L12 section `S10`: KEPT `[0, 1, 4, 5, 8, 9, 12, 13, 20, 21, 24, 25, 28, 29, 32, 33, 36, 37, 40, 41, 44, 45]` from `SCE1.Gen.ProdP.S3.L05415N.B32L12.S10.kill`, WIN `[16, 17]` from `SCEB1.JZB.S3.L05415N.B32L12.S10.killWin`
namespace SCEB1.JFB.S3.L05415N.B32L12.S10

noncomputable section

theorem setEqJ (Rg : Set RG.GPt) :
    SCE1.S3ConsTN.S3SetTSN SCEB1.W.S3.L05415N.B32.S10L12B0pa3.S1.cRec K03HGK3.TightBK4.S3.L05415.R03.qa_02 K03HGK3.TightBK4.S3.L05415.R03.ha_02 K03HGK3.TightBK4.S3.L05415.R03.qb_02 K03HGK3.TightBK4.S3.L05415.R03.hb_02 SCEB1.W.S3.L05415N.B32.S10L12B0pa3.S1.cuS SCEB1.W.S3.L05415N.B32.S10L12B0pa3.S1.cvS SCEB1.W.S3.L05415N.B32.S10L12B0pa3.S1.huS SCEB1.W.S3.L05415N.B32.S10L12B0pa3.S1.hvS SCEB1.JZB.S3.L05415N.B32L12.S10.scZ SCEB1.JZB.S3.L05415N.B32L12.S10.srZ Rg =
    SCE1.S3ConsTN.S3SetTSN SCE1.Gen.ProdP.S3.L05415N.B32L12.S10.cRec K03HGK3.TightBK4.S3.L05415.R03.qa_02 K03HGK3.TightBK4.S3.L05415.R03.ha_02 K03HGK3.TightBK4.S3.L05415.R03.qb_02 K03HGK3.TightBK4.S3.L05415.R03.hb_02 SCE1.Gen.ProdP.S3.L05415N.B32L12.S10.cuS SCE1.Gen.ProdP.S3.L05415N.B32L12.S10.cvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S10.huS SCE1.Gen.ProdP.S3.L05415N.B32L12.S10.hvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S10.scS SCE1.Gen.ProdP.S3.L05415N.B32L12.S10.srS Rg := by
  first
  | rfl
  | (congr 1 <;> first | rfl | decide +kernel)

/-- **the complete window section kill** -/
theorem kill (Q : RG.GPt → Prop) (hQe : ∀ p, Q p → ∀ rho eps : ℂ, RCF2.BaseRel p rho eps → eps = 1)
    (hQM : ∀ p, Q p → GBRestQ.MonoGP3n p) :
    RG.RestBoxKillAll (SCE1.S3ConsTN.S3SetTSN SCE1.Gen.ProdP.S3.L05415N.B32L12.S10.cRec K03HGK3.TightBK4.S3.L05415.R03.qa_02 K03HGK3.TightBK4.S3.L05415.R03.ha_02 K03HGK3.TightBK4.S3.L05415.R03.qb_02 K03HGK3.TightBK4.S3.L05415.R03.hb_02 SCE1.Gen.ProdP.S3.L05415N.B32L12.S10.cuS SCE1.Gen.ProdP.S3.L05415N.B32L12.S10.cvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S10.huS SCE1.Gen.ProdP.S3.L05415N.B32L12.S10.hvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S10.scS SCE1.Gen.ProdP.S3.L05415N.B32L12.S10.srS (RCF3.CLLeafCells.rgPosQ Q)) := by
  refine E1Leaf.LabelPart.restBoxKillAll_of_label_partition _ MinkA.CoreK1.R5.S24 [[0, 1, 4, 5, 8, 9, 12, 13, 20, 21, 24, 25, 28, 29, 32, 33, 36, 37, 40, 41, 44, 45], [16, 17]] (by decide +kernel)
    (RCF3.CLLeafCells.hLabS24_of_Q Q hQe _ (fun p hp => hp.2.2.2)) ?_
  intro S hS
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl
  · first
    | exact SCEB1.S3Join.restBoxKillAll_mono (SCEB1.S3Join.labRegion_mono (by decide +kernel))
        (SCE1.Gen.ProdP.S3.L05415N.B32L12.S10.kill (RCF3.CLLeafCells.rgPosQ Q) (RCF3.CLLeafCells.rgPosQ_pos Q))
    | exact SCEB1.S3Join.restBoxKillAll_mono (SCEB1.S3Join.labRegion_mono (by decide +kernel))
        (SCEB1.S3Join.labKill_TSN SCE1.Gen.ProdP.S3.L05415N.B32L12.S10.cRec K03HGK3.TightBK4.S3.L05415.R03.qa_02 K03HGK3.TightBK4.S3.L05415.R03.ha_02 K03HGK3.TightBK4.S3.L05415.R03.qb_02 K03HGK3.TightBK4.S3.L05415.R03.hb_02 SCE1.Gen.ProdP.S3.L05415N.B32L12.S10.cuS SCE1.Gen.ProdP.S3.L05415N.B32L12.S10.cvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S10.huS SCE1.Gen.ProdP.S3.L05415N.B32L12.S10.hvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S10.scS SCE1.Gen.ProdP.S3.L05415N.B32L12.S10.srS _ SCE1.Gen.ProdP.S3.L05415N.B32L12.S10.kill (RCF3.CLLeafCells.rgPosQ Q) (RCF3.CLLeafCells.rgPosQ_pos Q))
  · rw [← setEqJ]
    exact SCEB1.JZB.S3.L05415N.B32L12.S10.killWin Q hQM

/-- the complete window section kill at the cap `Q = GBRestQ.MonoGP3n` -/
theorem killMono :
    RG.RestBoxKillAll (SCE1.S3ConsTN.S3SetTSN SCE1.Gen.ProdP.S3.L05415N.B32L12.S10.cRec K03HGK3.TightBK4.S3.L05415.R03.qa_02 K03HGK3.TightBK4.S3.L05415.R03.ha_02 K03HGK3.TightBK4.S3.L05415.R03.qb_02 K03HGK3.TightBK4.S3.L05415.R03.hb_02 SCE1.Gen.ProdP.S3.L05415N.B32L12.S10.cuS SCE1.Gen.ProdP.S3.L05415N.B32L12.S10.cvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S10.huS SCE1.Gen.ProdP.S3.L05415N.B32L12.S10.hvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S10.scS SCE1.Gen.ProdP.S3.L05415N.B32L12.S10.srS (RCF3.CLLeafCells.rgPosQ GBRestQ.MonoGP3n)) :=
  kill GBRestQ.MonoGP3n (fun p hM rho eps hB => GBRestQ.eps_one_of_monoGP p hM.1 rho eps hB hM.2.1) (fun _ h => h)

end

end SCEB1.JFB.S3.L05415N.B32L12.S10

-- S3.L05415N.B32L12 section `S12`: KEPT `[0, 1, 4, 5, 8, 9, 12, 13, 16, 17, 20, 21, 32, 33, 36, 37, 40, 41, 44, 45]` from `SCE1.Gen.ProdP.S3.L05415N.B32L12.S12.kill`, WIN `[24, 25, 28, 29]` from `SCEB1.JZB.S3.L05415N.B32L12.S12.killWin`
namespace SCEB1.JFB.S3.L05415N.B32L12.S12

noncomputable section

theorem setEqJ (Rg : Set RG.GPt) :
    SCE1.S3ConsTN.S3SetTSN SCEB1.W.S3.L05415N.B32.S12L12B0pa3.S1.cRec K03HGK3.TightBK4.S3.L05415.R03.qa_02 K03HGK3.TightBK4.S3.L05415.R03.ha_02 K03HGK3.TightBK4.S3.L05415.R03.qb_02 K03HGK3.TightBK4.S3.L05415.R03.hb_02 SCEB1.W.S3.L05415N.B32.S12L12B0pa3.S1.cuS SCEB1.W.S3.L05415N.B32.S12L12B0pa3.S1.cvS SCEB1.W.S3.L05415N.B32.S12L12B0pa3.S1.huS SCEB1.W.S3.L05415N.B32.S12L12B0pa3.S1.hvS SCEB1.JZB.S3.L05415N.B32L12.S12.scZ SCEB1.JZB.S3.L05415N.B32L12.S12.srZ Rg =
    SCE1.S3ConsTN.S3SetTSN SCE1.Gen.ProdP.S3.L05415N.B32L12.S12.cRec K03HGK3.TightBK4.S3.L05415.R03.qa_02 K03HGK3.TightBK4.S3.L05415.R03.ha_02 K03HGK3.TightBK4.S3.L05415.R03.qb_02 K03HGK3.TightBK4.S3.L05415.R03.hb_02 SCE1.Gen.ProdP.S3.L05415N.B32L12.S12.cuS SCE1.Gen.ProdP.S3.L05415N.B32L12.S12.cvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S12.huS SCE1.Gen.ProdP.S3.L05415N.B32L12.S12.hvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S12.scS SCE1.Gen.ProdP.S3.L05415N.B32L12.S12.srS Rg := by
  first
  | rfl
  | (congr 1 <;> first | rfl | decide +kernel)

/-- **the complete window section kill** -/
theorem kill (Q : RG.GPt → Prop) (hQe : ∀ p, Q p → ∀ rho eps : ℂ, RCF2.BaseRel p rho eps → eps = 1)
    (hQM : ∀ p, Q p → GBRestQ.MonoGP3n p) :
    RG.RestBoxKillAll (SCE1.S3ConsTN.S3SetTSN SCE1.Gen.ProdP.S3.L05415N.B32L12.S12.cRec K03HGK3.TightBK4.S3.L05415.R03.qa_02 K03HGK3.TightBK4.S3.L05415.R03.ha_02 K03HGK3.TightBK4.S3.L05415.R03.qb_02 K03HGK3.TightBK4.S3.L05415.R03.hb_02 SCE1.Gen.ProdP.S3.L05415N.B32L12.S12.cuS SCE1.Gen.ProdP.S3.L05415N.B32L12.S12.cvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S12.huS SCE1.Gen.ProdP.S3.L05415N.B32L12.S12.hvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S12.scS SCE1.Gen.ProdP.S3.L05415N.B32L12.S12.srS (RCF3.CLLeafCells.rgPosQ Q)) := by
  refine E1Leaf.LabelPart.restBoxKillAll_of_label_partition _ MinkA.CoreK1.R5.S24 [[0, 1, 4, 5, 8, 9, 12, 13, 16, 17, 20, 21, 32, 33, 36, 37, 40, 41, 44, 45], [24, 25, 28, 29]] (by decide +kernel)
    (RCF3.CLLeafCells.hLabS24_of_Q Q hQe _ (fun p hp => hp.2.2.2)) ?_
  intro S hS
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl
  · first
    | exact SCEB1.S3Join.restBoxKillAll_mono (SCEB1.S3Join.labRegion_mono (by decide +kernel))
        (SCE1.Gen.ProdP.S3.L05415N.B32L12.S12.kill (RCF3.CLLeafCells.rgPosQ Q) (RCF3.CLLeafCells.rgPosQ_pos Q))
    | exact SCEB1.S3Join.restBoxKillAll_mono (SCEB1.S3Join.labRegion_mono (by decide +kernel))
        (SCEB1.S3Join.labKill_TSN SCE1.Gen.ProdP.S3.L05415N.B32L12.S12.cRec K03HGK3.TightBK4.S3.L05415.R03.qa_02 K03HGK3.TightBK4.S3.L05415.R03.ha_02 K03HGK3.TightBK4.S3.L05415.R03.qb_02 K03HGK3.TightBK4.S3.L05415.R03.hb_02 SCE1.Gen.ProdP.S3.L05415N.B32L12.S12.cuS SCE1.Gen.ProdP.S3.L05415N.B32L12.S12.cvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S12.huS SCE1.Gen.ProdP.S3.L05415N.B32L12.S12.hvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S12.scS SCE1.Gen.ProdP.S3.L05415N.B32L12.S12.srS _ SCE1.Gen.ProdP.S3.L05415N.B32L12.S12.kill (RCF3.CLLeafCells.rgPosQ Q) (RCF3.CLLeafCells.rgPosQ_pos Q))
  · rw [← setEqJ]
    exact SCEB1.JZB.S3.L05415N.B32L12.S12.killWin Q hQM

/-- the complete window section kill at the cap `Q = GBRestQ.MonoGP3n` -/
theorem killMono :
    RG.RestBoxKillAll (SCE1.S3ConsTN.S3SetTSN SCE1.Gen.ProdP.S3.L05415N.B32L12.S12.cRec K03HGK3.TightBK4.S3.L05415.R03.qa_02 K03HGK3.TightBK4.S3.L05415.R03.ha_02 K03HGK3.TightBK4.S3.L05415.R03.qb_02 K03HGK3.TightBK4.S3.L05415.R03.hb_02 SCE1.Gen.ProdP.S3.L05415N.B32L12.S12.cuS SCE1.Gen.ProdP.S3.L05415N.B32L12.S12.cvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S12.huS SCE1.Gen.ProdP.S3.L05415N.B32L12.S12.hvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S12.scS SCE1.Gen.ProdP.S3.L05415N.B32L12.S12.srS (RCF3.CLLeafCells.rgPosQ GBRestQ.MonoGP3n)) :=
  kill GBRestQ.MonoGP3n (fun p hM rho eps hB => GBRestQ.eps_one_of_monoGP p hM.1 rho eps hB hM.2.1) (fun _ h => h)

end

end SCEB1.JFB.S3.L05415N.B32L12.S12

-- S3.L05415N.B32L12 section `S13`: KEPT `[0, 1, 4, 5, 8, 9, 12, 13, 16, 17, 20, 21, 24, 25, 28, 29, 32, 33, 40, 41, 44, 45]` from `SCE1.Gen.ProdP.S3.L05415N.B32L12.S13.kill`, WIN `[36, 37]` from `SCEB1.JZB.S3.L05415N.B32L12.S13.killWin`
namespace SCEB1.JFB.S3.L05415N.B32L12.S13

noncomputable section

theorem setEqJ (Rg : Set RG.GPt) :
    SCE1.S3ConsTN.S3SetTSN SCEB1.W.S3.L05415N.B32.S13L12B0pa3.S1.cRec K03HGK3.TightBK4.S3.L05415.R03.qa_02 K03HGK3.TightBK4.S3.L05415.R03.ha_02 K03HGK3.TightBK4.S3.L05415.R03.qb_02 K03HGK3.TightBK4.S3.L05415.R03.hb_02 SCEB1.W.S3.L05415N.B32.S13L12B0pa3.S1.cuS SCEB1.W.S3.L05415N.B32.S13L12B0pa3.S1.cvS SCEB1.W.S3.L05415N.B32.S13L12B0pa3.S1.huS SCEB1.W.S3.L05415N.B32.S13L12B0pa3.S1.hvS SCEB1.JZB.S3.L05415N.B32L12.S13.scZ SCEB1.JZB.S3.L05415N.B32L12.S13.srZ Rg =
    SCE1.S3ConsTN.S3SetTSN SCE1.Gen.ProdP.S3.L05415N.B32L12.S13.cRec K03HGK3.TightBK4.S3.L05415.R03.qa_02 K03HGK3.TightBK4.S3.L05415.R03.ha_02 K03HGK3.TightBK4.S3.L05415.R03.qb_02 K03HGK3.TightBK4.S3.L05415.R03.hb_02 SCE1.Gen.ProdP.S3.L05415N.B32L12.S13.cuS SCE1.Gen.ProdP.S3.L05415N.B32L12.S13.cvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S13.huS SCE1.Gen.ProdP.S3.L05415N.B32L12.S13.hvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S13.scS SCE1.Gen.ProdP.S3.L05415N.B32L12.S13.srS Rg := by
  first
  | rfl
  | (congr 1 <;> first | rfl | decide +kernel)

/-- **the complete window section kill** -/
theorem kill (Q : RG.GPt → Prop) (hQe : ∀ p, Q p → ∀ rho eps : ℂ, RCF2.BaseRel p rho eps → eps = 1)
    (hQM : ∀ p, Q p → GBRestQ.MonoGP3n p) :
    RG.RestBoxKillAll (SCE1.S3ConsTN.S3SetTSN SCE1.Gen.ProdP.S3.L05415N.B32L12.S13.cRec K03HGK3.TightBK4.S3.L05415.R03.qa_02 K03HGK3.TightBK4.S3.L05415.R03.ha_02 K03HGK3.TightBK4.S3.L05415.R03.qb_02 K03HGK3.TightBK4.S3.L05415.R03.hb_02 SCE1.Gen.ProdP.S3.L05415N.B32L12.S13.cuS SCE1.Gen.ProdP.S3.L05415N.B32L12.S13.cvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S13.huS SCE1.Gen.ProdP.S3.L05415N.B32L12.S13.hvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S13.scS SCE1.Gen.ProdP.S3.L05415N.B32L12.S13.srS (RCF3.CLLeafCells.rgPosQ Q)) := by
  refine E1Leaf.LabelPart.restBoxKillAll_of_label_partition _ MinkA.CoreK1.R5.S24 [[0, 1, 4, 5, 8, 9, 12, 13, 16, 17, 20, 21, 24, 25, 28, 29, 32, 33, 40, 41, 44, 45], [36, 37]] (by decide +kernel)
    (RCF3.CLLeafCells.hLabS24_of_Q Q hQe _ (fun p hp => hp.2.2.2)) ?_
  intro S hS
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl
  · first
    | exact SCEB1.S3Join.restBoxKillAll_mono (SCEB1.S3Join.labRegion_mono (by decide +kernel))
        (SCE1.Gen.ProdP.S3.L05415N.B32L12.S13.kill (RCF3.CLLeafCells.rgPosQ Q) (RCF3.CLLeafCells.rgPosQ_pos Q))
    | exact SCEB1.S3Join.restBoxKillAll_mono (SCEB1.S3Join.labRegion_mono (by decide +kernel))
        (SCEB1.S3Join.labKill_TSN SCE1.Gen.ProdP.S3.L05415N.B32L12.S13.cRec K03HGK3.TightBK4.S3.L05415.R03.qa_02 K03HGK3.TightBK4.S3.L05415.R03.ha_02 K03HGK3.TightBK4.S3.L05415.R03.qb_02 K03HGK3.TightBK4.S3.L05415.R03.hb_02 SCE1.Gen.ProdP.S3.L05415N.B32L12.S13.cuS SCE1.Gen.ProdP.S3.L05415N.B32L12.S13.cvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S13.huS SCE1.Gen.ProdP.S3.L05415N.B32L12.S13.hvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S13.scS SCE1.Gen.ProdP.S3.L05415N.B32L12.S13.srS _ SCE1.Gen.ProdP.S3.L05415N.B32L12.S13.kill (RCF3.CLLeafCells.rgPosQ Q) (RCF3.CLLeafCells.rgPosQ_pos Q))
  · rw [← setEqJ]
    exact SCEB1.JZB.S3.L05415N.B32L12.S13.killWin Q hQM

/-- the complete window section kill at the cap `Q = GBRestQ.MonoGP3n` -/
theorem killMono :
    RG.RestBoxKillAll (SCE1.S3ConsTN.S3SetTSN SCE1.Gen.ProdP.S3.L05415N.B32L12.S13.cRec K03HGK3.TightBK4.S3.L05415.R03.qa_02 K03HGK3.TightBK4.S3.L05415.R03.ha_02 K03HGK3.TightBK4.S3.L05415.R03.qb_02 K03HGK3.TightBK4.S3.L05415.R03.hb_02 SCE1.Gen.ProdP.S3.L05415N.B32L12.S13.cuS SCE1.Gen.ProdP.S3.L05415N.B32L12.S13.cvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S13.huS SCE1.Gen.ProdP.S3.L05415N.B32L12.S13.hvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S13.scS SCE1.Gen.ProdP.S3.L05415N.B32L12.S13.srS (RCF3.CLLeafCells.rgPosQ GBRestQ.MonoGP3n)) :=
  kill GBRestQ.MonoGP3n (fun p hM rho eps hB => GBRestQ.eps_one_of_monoGP p hM.1 rho eps hB hM.2.1) (fun _ h => h)

end

end SCEB1.JFB.S3.L05415N.B32L12.S13

-- S3.L05415N.B32L12 section `S15`: KEPT `[0, 1, 4, 5, 8, 9, 16, 17, 20, 21, 24, 25, 28, 29, 32, 33, 36, 37, 40, 41]` from `SCE1.Gen.ProdP.S3.L05415N.B32L12.S15.kill`, WIN `[12, 13, 44, 45]` from `SCEB1.JZB.S3.L05415N.B32L12.S15.killWin`
namespace SCEB1.JFB.S3.L05415N.B32L12.S15

noncomputable section

theorem setEqJ (Rg : Set RG.GPt) :
    SCE1.S3ConsTN.S3SetTSN SCEB1.W.S3.L05415N.B32.S15L12B0pa3.S1.cRec K03HGK3.TightBK4.S3.L05415.R03.qa_02 K03HGK3.TightBK4.S3.L05415.R03.ha_02 K03HGK3.TightBK4.S3.L05415.R03.qb_02 K03HGK3.TightBK4.S3.L05415.R03.hb_02 SCEB1.W.S3.L05415N.B32.S15L12B0pa3.S1.cuS SCEB1.W.S3.L05415N.B32.S15L12B0pa3.S1.cvS SCEB1.W.S3.L05415N.B32.S15L12B0pa3.S1.huS SCEB1.W.S3.L05415N.B32.S15L12B0pa3.S1.hvS SCEB1.JZB.S3.L05415N.B32L12.S15.scZ SCEB1.JZB.S3.L05415N.B32L12.S15.srZ Rg =
    SCE1.S3ConsTN.S3SetTSN SCE1.Gen.ProdP.S3.L05415N.B32L12.S15.cRec K03HGK3.TightBK4.S3.L05415.R03.qa_02 K03HGK3.TightBK4.S3.L05415.R03.ha_02 K03HGK3.TightBK4.S3.L05415.R03.qb_02 K03HGK3.TightBK4.S3.L05415.R03.hb_02 SCE1.Gen.ProdP.S3.L05415N.B32L12.S15.cuS SCE1.Gen.ProdP.S3.L05415N.B32L12.S15.cvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S15.huS SCE1.Gen.ProdP.S3.L05415N.B32L12.S15.hvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S15.scS SCE1.Gen.ProdP.S3.L05415N.B32L12.S15.srS Rg := by
  first
  | rfl
  | (congr 1 <;> first | rfl | decide +kernel)

/-- **the complete window section kill** -/
theorem kill (Q : RG.GPt → Prop) (hQe : ∀ p, Q p → ∀ rho eps : ℂ, RCF2.BaseRel p rho eps → eps = 1)
    (hQM : ∀ p, Q p → GBRestQ.MonoGP3n p) :
    RG.RestBoxKillAll (SCE1.S3ConsTN.S3SetTSN SCE1.Gen.ProdP.S3.L05415N.B32L12.S15.cRec K03HGK3.TightBK4.S3.L05415.R03.qa_02 K03HGK3.TightBK4.S3.L05415.R03.ha_02 K03HGK3.TightBK4.S3.L05415.R03.qb_02 K03HGK3.TightBK4.S3.L05415.R03.hb_02 SCE1.Gen.ProdP.S3.L05415N.B32L12.S15.cuS SCE1.Gen.ProdP.S3.L05415N.B32L12.S15.cvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S15.huS SCE1.Gen.ProdP.S3.L05415N.B32L12.S15.hvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S15.scS SCE1.Gen.ProdP.S3.L05415N.B32L12.S15.srS (RCF3.CLLeafCells.rgPosQ Q)) := by
  refine E1Leaf.LabelPart.restBoxKillAll_of_label_partition _ MinkA.CoreK1.R5.S24 [[0, 1, 4, 5, 8, 9, 16, 17, 20, 21, 24, 25, 28, 29, 32, 33, 36, 37, 40, 41], [12, 13, 44, 45]] (by decide +kernel)
    (RCF3.CLLeafCells.hLabS24_of_Q Q hQe _ (fun p hp => hp.2.2.2)) ?_
  intro S hS
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl
  · first
    | exact SCEB1.S3Join.restBoxKillAll_mono (SCEB1.S3Join.labRegion_mono (by decide +kernel))
        (SCE1.Gen.ProdP.S3.L05415N.B32L12.S15.kill (RCF3.CLLeafCells.rgPosQ Q) (RCF3.CLLeafCells.rgPosQ_pos Q))
    | exact SCEB1.S3Join.restBoxKillAll_mono (SCEB1.S3Join.labRegion_mono (by decide +kernel))
        (SCEB1.S3Join.labKill_TSN SCE1.Gen.ProdP.S3.L05415N.B32L12.S15.cRec K03HGK3.TightBK4.S3.L05415.R03.qa_02 K03HGK3.TightBK4.S3.L05415.R03.ha_02 K03HGK3.TightBK4.S3.L05415.R03.qb_02 K03HGK3.TightBK4.S3.L05415.R03.hb_02 SCE1.Gen.ProdP.S3.L05415N.B32L12.S15.cuS SCE1.Gen.ProdP.S3.L05415N.B32L12.S15.cvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S15.huS SCE1.Gen.ProdP.S3.L05415N.B32L12.S15.hvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S15.scS SCE1.Gen.ProdP.S3.L05415N.B32L12.S15.srS _ SCE1.Gen.ProdP.S3.L05415N.B32L12.S15.kill (RCF3.CLLeafCells.rgPosQ Q) (RCF3.CLLeafCells.rgPosQ_pos Q))
  · rw [← setEqJ]
    exact SCEB1.JZB.S3.L05415N.B32L12.S15.killWin Q hQM

/-- the complete window section kill at the cap `Q = GBRestQ.MonoGP3n` -/
theorem killMono :
    RG.RestBoxKillAll (SCE1.S3ConsTN.S3SetTSN SCE1.Gen.ProdP.S3.L05415N.B32L12.S15.cRec K03HGK3.TightBK4.S3.L05415.R03.qa_02 K03HGK3.TightBK4.S3.L05415.R03.ha_02 K03HGK3.TightBK4.S3.L05415.R03.qb_02 K03HGK3.TightBK4.S3.L05415.R03.hb_02 SCE1.Gen.ProdP.S3.L05415N.B32L12.S15.cuS SCE1.Gen.ProdP.S3.L05415N.B32L12.S15.cvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S15.huS SCE1.Gen.ProdP.S3.L05415N.B32L12.S15.hvS SCE1.Gen.ProdP.S3.L05415N.B32L12.S15.scS SCE1.Gen.ProdP.S3.L05415N.B32L12.S15.srS (RCF3.CLLeafCells.rgPosQ GBRestQ.MonoGP3n)) :=
  kill GBRestQ.MonoGP3n (fun p hM rho eps hB => GBRestQ.eps_one_of_monoGP p hM.1 rho eps hB hM.2.1) (fun _ h => h)

end

end SCEB1.JFB.S3.L05415N.B32L12.S15

#print axioms SCEB1.JFB.S3.L05415N.B32L12.S04.kill
#print axioms SCEB1.JFB.S3.L05415N.B32L12.S04.killMono
#print axioms SCEB1.JFB.S3.L05415N.B32L12.S05.kill
#print axioms SCEB1.JFB.S3.L05415N.B32L12.S05.killMono
#print axioms SCEB1.JFB.S3.L05415N.B32L12.S11.kill
#print axioms SCEB1.JFB.S3.L05415N.B32L12.S11.killMono
#print axioms SCEB1.JFB.S3.L05415N.B32L12.S08.kill
#print axioms SCEB1.JFB.S3.L05415N.B32L12.S08.killMono
#print axioms SCEB1.JFB.S3.L05415N.B32L12.S09.kill
#print axioms SCEB1.JFB.S3.L05415N.B32L12.S09.killMono
#print axioms SCEB1.JFB.S3.L05415N.B32L12.S10.kill
#print axioms SCEB1.JFB.S3.L05415N.B32L12.S10.killMono
#print axioms SCEB1.JFB.S3.L05415N.B32L12.S12.kill
#print axioms SCEB1.JFB.S3.L05415N.B32L12.S12.killMono
#print axioms SCEB1.JFB.S3.L05415N.B32L12.S13.kill
#print axioms SCEB1.JFB.S3.L05415N.B32L12.S13.killMono
#print axioms SCEB1.JFB.S3.L05415N.B32L12.S15.kill
#print axioms SCEB1.JFB.S3.L05415N.B32L12.S15.killMono
