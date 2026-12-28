import RBCLEBP.W.PB00200.U4V8.EB.Data
import FastEval1.S2A3Eq

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RBCLEBP.W.PB00200.U4V8.EB

open HA1.GK HA1.GK.TM2 L8B.F1.Iv MinkALeaf MinkALeaf.Rcp2 MinkA.CoreK1 MinkA.CoreK1.R5 RCF2.EC E1D.EBC

set_option maxHeartbeats 0 in
theorem sS_0_0 : stage2A (hbOf ((leafBoxes (t2Of 0) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 0)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 0) (isRE (csOf 0 0)) (env2E 2 ((leafBoxes (t2Of 0) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 0)).getD 0 ([], [])) (csOf 0 0)) 120 gS (midS 0 0) = true :=
  FastEval1.S2F3.stage2A_of_fast (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sL_0_0_56 : E1D.StageG.stage2A3 (hbOf ((leafBoxes (t2Of 0) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 0)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 0) (midS 0 0) (isRE (csOf 0 0)) (env2E 2 ((leafBoxes (t2Of 0) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 0)).getD 0 ([], [])) (csOf 0 0))
    (120 + gS.length) (gL 56) (midL 0 0 56) = true :=
  FastEval1.S2F3.stage2A3_of_fast (by decide +kernel)
theorem sk_0_0_0 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 0) ((leafBoxes (t3Of 0 0) (bTOf 0 0)).getD 0 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 0) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 0)).getD 0 ([], [])) ((leafBoxes (t3Of 0 0) (bTOf 0 0)).getD 0 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_0_0_0_56 : stage2Bq (hbOf ((leafBoxes (t3Of 0 0) (bTOf 0 0)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 0) (midS 0 0 ++ midL 0 0 56) (isRET (csOf 0 0))
    (env2ET 2 ((leafBoxes (t3Of 0 0) (bTOf 0 0)).getD 0 ([], [])) (csOf 0 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
theorem sk_0_0_1 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 0) ((leafBoxes (t3Of 0 0) (bTOf 0 0)).getD 1 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 0) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 0)).getD 0 ([], [])) ((leafBoxes (t3Of 0 0) (bTOf 0 0)).getD 1 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_0_0_1_56 : stage2Bq (hbOf ((leafBoxes (t3Of 0 0) (bTOf 0 0)).getD 1 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 0) (midS 0 0 ++ midL 0 0 56) (isRET (csOf 0 0))
    (env2ET 2 ((leafBoxes (t3Of 0 0) (bTOf 0 0)).getD 1 ([], [])) (csOf 0 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem sS_1_0 : stage2A (hbOf ((leafBoxes (t2Of 1) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 1)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 1) (isRE (csOf 1 0)) (env2E 2 ((leafBoxes (t2Of 1) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 1)).getD 0 ([], [])) (csOf 1 0)) 120 gS (midS 1 0) = true :=
  FastEval1.S2F3.stage2A_of_fast (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sL_1_0_56 : E1D.StageG.stage2A3 (hbOf ((leafBoxes (t2Of 1) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 1)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 1) (midS 1 0) (isRE (csOf 1 0)) (env2E 2 ((leafBoxes (t2Of 1) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 1)).getD 0 ([], [])) (csOf 1 0))
    (120 + gS.length) (gL 56) (midL 1 0 56) = true :=
  FastEval1.S2F3.stage2A3_of_fast (by decide +kernel)
theorem sk_1_0_0 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 1) ((leafBoxes (t3Of 1 0) (bTOf 1 0)).getD 0 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 1) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 1)).getD 0 ([], [])) ((leafBoxes (t3Of 1 0) (bTOf 1 0)).getD 0 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_1_0_0_56 : stage2Bq (hbOf ((leafBoxes (t3Of 1 0) (bTOf 1 0)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 1) (midS 1 0 ++ midL 1 0 56) (isRET (csOf 1 0))
    (env2ET 2 ((leafBoxes (t3Of 1 0) (bTOf 1 0)).getD 0 ([], [])) (csOf 1 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
theorem sk_1_0_1 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 1) ((leafBoxes (t3Of 1 0) (bTOf 1 0)).getD 1 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 1) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 1)).getD 0 ([], [])) ((leafBoxes (t3Of 1 0) (bTOf 1 0)).getD 1 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_1_0_1_56 : stage2Bq (hbOf ((leafBoxes (t3Of 1 0) (bTOf 1 0)).getD 1 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 1) (midS 1 0 ++ midL 1 0 56) (isRET (csOf 1 0))
    (env2ET 2 ((leafBoxes (t3Of 1 0) (bTOf 1 0)).getD 1 ([], [])) (csOf 1 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem sS_2_0 : stage2A (hbOf ((leafBoxes (t2Of 2) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 2)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 2) (isRE (csOf 2 0)) (env2E 2 ((leafBoxes (t2Of 2) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 2)).getD 0 ([], [])) (csOf 2 0)) 120 gS (midS 2 0) = true :=
  FastEval1.S2F3.stage2A_of_fast (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sL_2_0_56 : E1D.StageG.stage2A3 (hbOf ((leafBoxes (t2Of 2) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 2)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 2) (midS 2 0) (isRE (csOf 2 0)) (env2E 2 ((leafBoxes (t2Of 2) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 2)).getD 0 ([], [])) (csOf 2 0))
    (120 + gS.length) (gL 56) (midL 2 0 56) = true :=
  FastEval1.S2F3.stage2A3_of_fast (by decide +kernel)
theorem sk_2_0_0 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 2) ((leafBoxes (t3Of 2 0) (bTOf 2 0)).getD 0 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 2) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 2)).getD 0 ([], [])) ((leafBoxes (t3Of 2 0) (bTOf 2 0)).getD 0 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_2_0_0_56 : stage2Bq (hbOf ((leafBoxes (t3Of 2 0) (bTOf 2 0)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 2) (midS 2 0 ++ midL 2 0 56) (isRET (csOf 2 0))
    (env2ET 2 ((leafBoxes (t3Of 2 0) (bTOf 2 0)).getD 0 ([], [])) (csOf 2 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
theorem sk_2_0_1 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 2) ((leafBoxes (t3Of 2 0) (bTOf 2 0)).getD 1 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 2) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 2)).getD 0 ([], [])) ((leafBoxes (t3Of 2 0) (bTOf 2 0)).getD 1 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_2_0_1_56 : stage2Bq (hbOf ((leafBoxes (t3Of 2 0) (bTOf 2 0)).getD 1 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 2) (midS 2 0 ++ midL 2 0 56) (isRET (csOf 2 0))
    (env2ET 2 ((leafBoxes (t3Of 2 0) (bTOf 2 0)).getD 1 ([], [])) (csOf 2 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem sS_3_0 : stage2A (hbOf ((leafBoxes (t2Of 3) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 3)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 3) (isRE (csOf 3 0)) (env2E 2 ((leafBoxes (t2Of 3) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 3)).getD 0 ([], [])) (csOf 3 0)) 120 gS (midS 3 0) = true :=
  FastEval1.S2F3.stage2A_of_fast (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sL_3_0_56 : E1D.StageG.stage2A3 (hbOf ((leafBoxes (t2Of 3) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 3)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 3) (midS 3 0) (isRE (csOf 3 0)) (env2E 2 ((leafBoxes (t2Of 3) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 3)).getD 0 ([], [])) (csOf 3 0))
    (120 + gS.length) (gL 56) (midL 3 0 56) = true :=
  FastEval1.S2F3.stage2A3_of_fast (by decide +kernel)
theorem sk_3_0_0 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 3) ((leafBoxes (t3Of 3 0) (bTOf 3 0)).getD 0 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 3) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 3)).getD 0 ([], [])) ((leafBoxes (t3Of 3 0) (bTOf 3 0)).getD 0 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_3_0_0_56 : stage2Bq (hbOf ((leafBoxes (t3Of 3 0) (bTOf 3 0)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 3) (midS 3 0 ++ midL 3 0 56) (isRET (csOf 3 0))
    (env2ET 2 ((leafBoxes (t3Of 3 0) (bTOf 3 0)).getD 0 ([], [])) (csOf 3 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
theorem sk_3_0_1 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 3) ((leafBoxes (t3Of 3 0) (bTOf 3 0)).getD 1 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 3) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 3)).getD 0 ([], [])) ((leafBoxes (t3Of 3 0) (bTOf 3 0)).getD 1 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_3_0_1_56 : stage2Bq (hbOf ((leafBoxes (t3Of 3 0) (bTOf 3 0)).getD 1 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 3) (midS 3 0 ++ midL 3 0 56) (isRET (csOf 3 0))
    (env2ET 2 ((leafBoxes (t3Of 3 0) (bTOf 3 0)).getD 1 ([], [])) (csOf 3 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem sS_4_0 : stage2A (hbOf ((leafBoxes (t2Of 4) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 4)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 4) (isRE (csOf 4 0)) (env2E 2 ((leafBoxes (t2Of 4) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 4)).getD 0 ([], [])) (csOf 4 0)) 120 gS (midS 4 0) = true :=
  FastEval1.S2F3.stage2A_of_fast (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sL_4_0_56 : E1D.StageG.stage2A3 (hbOf ((leafBoxes (t2Of 4) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 4)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 4) (midS 4 0) (isRE (csOf 4 0)) (env2E 2 ((leafBoxes (t2Of 4) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 4)).getD 0 ([], [])) (csOf 4 0))
    (120 + gS.length) (gL 56) (midL 4 0 56) = true :=
  FastEval1.S2F3.stage2A3_of_fast (by decide +kernel)
theorem sk_4_0_0 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 4) ((leafBoxes (t3Of 4 0) (bTOf 4 0)).getD 0 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 4) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 4)).getD 0 ([], [])) ((leafBoxes (t3Of 4 0) (bTOf 4 0)).getD 0 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_4_0_0_56 : stage2Bq (hbOf ((leafBoxes (t3Of 4 0) (bTOf 4 0)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 4) (midS 4 0 ++ midL 4 0 56) (isRET (csOf 4 0))
    (env2ET 2 ((leafBoxes (t3Of 4 0) (bTOf 4 0)).getD 0 ([], [])) (csOf 4 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
theorem sk_4_0_1 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 4) ((leafBoxes (t3Of 4 0) (bTOf 4 0)).getD 1 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 4) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 4)).getD 0 ([], [])) ((leafBoxes (t3Of 4 0) (bTOf 4 0)).getD 1 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_4_0_1_56 : stage2Bq (hbOf ((leafBoxes (t3Of 4 0) (bTOf 4 0)).getD 1 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 4) (midS 4 0 ++ midL 4 0 56) (isRET (csOf 4 0))
    (env2ET 2 ((leafBoxes (t3Of 4 0) (bTOf 4 0)).getD 1 ([], [])) (csOf 4 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem sS_5_0 : stage2A (hbOf ((leafBoxes (t2Of 5) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 5)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 5) (isRE (csOf 5 0)) (env2E 2 ((leafBoxes (t2Of 5) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 5)).getD 0 ([], [])) (csOf 5 0)) 120 gS (midS 5 0) = true :=
  FastEval1.S2F3.stage2A_of_fast (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sL_5_0_56 : E1D.StageG.stage2A3 (hbOf ((leafBoxes (t2Of 5) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 5)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 5) (midS 5 0) (isRE (csOf 5 0)) (env2E 2 ((leafBoxes (t2Of 5) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 5)).getD 0 ([], [])) (csOf 5 0))
    (120 + gS.length) (gL 56) (midL 5 0 56) = true :=
  FastEval1.S2F3.stage2A3_of_fast (by decide +kernel)
theorem sk_5_0_0 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 5) ((leafBoxes (t3Of 5 0) (bTOf 5 0)).getD 0 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 5) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 5)).getD 0 ([], [])) ((leafBoxes (t3Of 5 0) (bTOf 5 0)).getD 0 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_5_0_0_56 : stage2Bq (hbOf ((leafBoxes (t3Of 5 0) (bTOf 5 0)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 5) (midS 5 0 ++ midL 5 0 56) (isRET (csOf 5 0))
    (env2ET 2 ((leafBoxes (t3Of 5 0) (bTOf 5 0)).getD 0 ([], [])) (csOf 5 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
theorem sk_5_0_1 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 5) ((leafBoxes (t3Of 5 0) (bTOf 5 0)).getD 1 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 5) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 5)).getD 0 ([], [])) ((leafBoxes (t3Of 5 0) (bTOf 5 0)).getD 1 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_5_0_1_56 : stage2Bq (hbOf ((leafBoxes (t3Of 5 0) (bTOf 5 0)).getD 1 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 5) (midS 5 0 ++ midL 5 0 56) (isRET (csOf 5 0))
    (env2ET 2 ((leafBoxes (t3Of 5 0) (bTOf 5 0)).getD 1 ([], [])) (csOf 5 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem sS_6_0 : stage2A (hbOf ((leafBoxes (t2Of 6) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 6)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 6) (isRE (csOf 6 0)) (env2E 2 ((leafBoxes (t2Of 6) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 6)).getD 0 ([], [])) (csOf 6 0)) 120 gS (midS 6 0) = true :=
  FastEval1.S2F3.stage2A_of_fast (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sL_6_0_56 : E1D.StageG.stage2A3 (hbOf ((leafBoxes (t2Of 6) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 6)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 6) (midS 6 0) (isRE (csOf 6 0)) (env2E 2 ((leafBoxes (t2Of 6) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 6)).getD 0 ([], [])) (csOf 6 0))
    (120 + gS.length) (gL 56) (midL 6 0 56) = true :=
  FastEval1.S2F3.stage2A3_of_fast (by decide +kernel)
theorem sk_6_0_0 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 6) ((leafBoxes (t3Of 6 0) (bTOf 6 0)).getD 0 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 6) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 6)).getD 0 ([], [])) ((leafBoxes (t3Of 6 0) (bTOf 6 0)).getD 0 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_6_0_0_56 : stage2Bq (hbOf ((leafBoxes (t3Of 6 0) (bTOf 6 0)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 6) (midS 6 0 ++ midL 6 0 56) (isRET (csOf 6 0))
    (env2ET 2 ((leafBoxes (t3Of 6 0) (bTOf 6 0)).getD 0 ([], [])) (csOf 6 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
theorem sk_6_0_1 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 6) ((leafBoxes (t3Of 6 0) (bTOf 6 0)).getD 1 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 6) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 6)).getD 0 ([], [])) ((leafBoxes (t3Of 6 0) (bTOf 6 0)).getD 1 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_6_0_1_56 : stage2Bq (hbOf ((leafBoxes (t3Of 6 0) (bTOf 6 0)).getD 1 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 6) (midS 6 0 ++ midL 6 0 56) (isRET (csOf 6 0))
    (env2ET 2 ((leafBoxes (t3Of 6 0) (bTOf 6 0)).getD 1 ([], [])) (csOf 6 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem sS_7_0 : stage2A (hbOf ((leafBoxes (t2Of 7) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 7)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 7) (isRE (csOf 7 0)) (env2E 2 ((leafBoxes (t2Of 7) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 7)).getD 0 ([], [])) (csOf 7 0)) 120 gS (midS 7 0) = true :=
  FastEval1.S2F3.stage2A_of_fast (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sL_7_0_56 : E1D.StageG.stage2A3 (hbOf ((leafBoxes (t2Of 7) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 7)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 7) (midS 7 0) (isRE (csOf 7 0)) (env2E 2 ((leafBoxes (t2Of 7) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 7)).getD 0 ([], [])) (csOf 7 0))
    (120 + gS.length) (gL 56) (midL 7 0 56) = true :=
  FastEval1.S2F3.stage2A3_of_fast (by decide +kernel)
theorem sk_7_0_0 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 7) ((leafBoxes (t3Of 7 0) (bTOf 7 0)).getD 0 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 7) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 7)).getD 0 ([], [])) ((leafBoxes (t3Of 7 0) (bTOf 7 0)).getD 0 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_7_0_0_56 : stage2Bq (hbOf ((leafBoxes (t3Of 7 0) (bTOf 7 0)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 7) (midS 7 0 ++ midL 7 0 56) (isRET (csOf 7 0))
    (env2ET 2 ((leafBoxes (t3Of 7 0) (bTOf 7 0)).getD 0 ([], [])) (csOf 7 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
theorem sk_7_0_1 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 7) ((leafBoxes (t3Of 7 0) (bTOf 7 0)).getD 1 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 7) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 7)).getD 0 ([], [])) ((leafBoxes (t3Of 7 0) (bTOf 7 0)).getD 1 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_7_0_1_56 : stage2Bq (hbOf ((leafBoxes (t3Of 7 0) (bTOf 7 0)).getD 1 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 7) (midS 7 0 ++ midL 7 0 56) (isRET (csOf 7 0))
    (env2ET 2 ((leafBoxes (t3Of 7 0) (bTOf 7 0)).getD 1 ([], [])) (csOf 7 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel

end RBCLEBP.W.PB00200.U4V8.EB
