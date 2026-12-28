import RBCLEBP.W.PB00200.U4V8.EB.Data
import FastEval1.S2A3Eq

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RBCLEBP.W.PB00200.U4V8.EB

open HA1.GK HA1.GK.TM2 L8B.F1.Iv MinkALeaf MinkALeaf.Rcp2 MinkA.CoreK1 MinkA.CoreK1.R5 RCF2.EC E1D.EBC

set_option maxHeartbeats 0 in
theorem sS_8_0 : stage2A (hbOf ((leafBoxes (t2Of 8) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 8)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 8) (isRE (csOf 8 0)) (env2E 2 ((leafBoxes (t2Of 8) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 8)).getD 0 ([], [])) (csOf 8 0)) 120 gS (midS 8 0) = true :=
  FastEval1.S2F3.stage2A_of_fast (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sL_8_0_56 : E1D.StageG.stage2A3 (hbOf ((leafBoxes (t2Of 8) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 8)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 8) (midS 8 0) (isRE (csOf 8 0)) (env2E 2 ((leafBoxes (t2Of 8) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 8)).getD 0 ([], [])) (csOf 8 0))
    (120 + gS.length) (gL 56) (midL 8 0 56) = true :=
  FastEval1.S2F3.stage2A3_of_fast (by decide +kernel)
theorem sk_8_0_0 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 8) ((leafBoxes (t3Of 8 0) (bTOf 8 0)).getD 0 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 8) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 8)).getD 0 ([], [])) ((leafBoxes (t3Of 8 0) (bTOf 8 0)).getD 0 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_8_0_0_56 : stage2Bq (hbOf ((leafBoxes (t3Of 8 0) (bTOf 8 0)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 8) (midS 8 0 ++ midL 8 0 56) (isRET (csOf 8 0))
    (env2ET 2 ((leafBoxes (t3Of 8 0) (bTOf 8 0)).getD 0 ([], [])) (csOf 8 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
theorem sk_8_0_1 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 8) ((leafBoxes (t3Of 8 0) (bTOf 8 0)).getD 1 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 8) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 8)).getD 0 ([], [])) ((leafBoxes (t3Of 8 0) (bTOf 8 0)).getD 1 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_8_0_1_56 : stage2Bq (hbOf ((leafBoxes (t3Of 8 0) (bTOf 8 0)).getD 1 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 8) (midS 8 0 ++ midL 8 0 56) (isRET (csOf 8 0))
    (env2ET 2 ((leafBoxes (t3Of 8 0) (bTOf 8 0)).getD 1 ([], [])) (csOf 8 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem sS_9_0 : stage2A (hbOf ((leafBoxes (t2Of 9) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 9)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 9) (isRE (csOf 9 0)) (env2E 2 ((leafBoxes (t2Of 9) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 9)).getD 0 ([], [])) (csOf 9 0)) 120 gS (midS 9 0) = true :=
  FastEval1.S2F3.stage2A_of_fast (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sL_9_0_56 : E1D.StageG.stage2A3 (hbOf ((leafBoxes (t2Of 9) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 9)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 9) (midS 9 0) (isRE (csOf 9 0)) (env2E 2 ((leafBoxes (t2Of 9) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 9)).getD 0 ([], [])) (csOf 9 0))
    (120 + gS.length) (gL 56) (midL 9 0 56) = true :=
  FastEval1.S2F3.stage2A3_of_fast (by decide +kernel)
theorem sk_9_0_0 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 9) ((leafBoxes (t3Of 9 0) (bTOf 9 0)).getD 0 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 9) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 9)).getD 0 ([], [])) ((leafBoxes (t3Of 9 0) (bTOf 9 0)).getD 0 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_9_0_0_56 : stage2Bq (hbOf ((leafBoxes (t3Of 9 0) (bTOf 9 0)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 9) (midS 9 0 ++ midL 9 0 56) (isRET (csOf 9 0))
    (env2ET 2 ((leafBoxes (t3Of 9 0) (bTOf 9 0)).getD 0 ([], [])) (csOf 9 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
theorem sk_9_0_1 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 9) ((leafBoxes (t3Of 9 0) (bTOf 9 0)).getD 1 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 9) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 9)).getD 0 ([], [])) ((leafBoxes (t3Of 9 0) (bTOf 9 0)).getD 1 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_9_0_1_56 : stage2Bq (hbOf ((leafBoxes (t3Of 9 0) (bTOf 9 0)).getD 1 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 9) (midS 9 0 ++ midL 9 0 56) (isRET (csOf 9 0))
    (env2ET 2 ((leafBoxes (t3Of 9 0) (bTOf 9 0)).getD 1 ([], [])) (csOf 9 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem sS_10_0 : stage2A (hbOf ((leafBoxes (t2Of 10) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 10)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 10) (isRE (csOf 10 0)) (env2E 2 ((leafBoxes (t2Of 10) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 10)).getD 0 ([], [])) (csOf 10 0)) 120 gS (midS 10 0) = true :=
  FastEval1.S2F3.stage2A_of_fast (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sL_10_0_56 : E1D.StageG.stage2A3 (hbOf ((leafBoxes (t2Of 10) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 10)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 10) (midS 10 0) (isRE (csOf 10 0)) (env2E 2 ((leafBoxes (t2Of 10) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 10)).getD 0 ([], [])) (csOf 10 0))
    (120 + gS.length) (gL 56) (midL 10 0 56) = true :=
  FastEval1.S2F3.stage2A3_of_fast (by decide +kernel)
theorem sk_10_0_0 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 10) ((leafBoxes (t3Of 10 0) (bTOf 10 0)).getD 0 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 10) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 10)).getD 0 ([], [])) ((leafBoxes (t3Of 10 0) (bTOf 10 0)).getD 0 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_10_0_0_56 : stage2Bq (hbOf ((leafBoxes (t3Of 10 0) (bTOf 10 0)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 10) (midS 10 0 ++ midL 10 0 56) (isRET (csOf 10 0))
    (env2ET 2 ((leafBoxes (t3Of 10 0) (bTOf 10 0)).getD 0 ([], [])) (csOf 10 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
theorem sk_10_0_1 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 10) ((leafBoxes (t3Of 10 0) (bTOf 10 0)).getD 1 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 10) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 10)).getD 0 ([], [])) ((leafBoxes (t3Of 10 0) (bTOf 10 0)).getD 1 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_10_0_1_56 : stage2Bq (hbOf ((leafBoxes (t3Of 10 0) (bTOf 10 0)).getD 1 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 10) (midS 10 0 ++ midL 10 0 56) (isRET (csOf 10 0))
    (env2ET 2 ((leafBoxes (t3Of 10 0) (bTOf 10 0)).getD 1 ([], [])) (csOf 10 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem sS_11_0 : stage2A (hbOf ((leafBoxes (t2Of 11) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 11)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 11) (isRE (csOf 11 0)) (env2E 2 ((leafBoxes (t2Of 11) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 11)).getD 0 ([], [])) (csOf 11 0)) 120 gS (midS 11 0) = true :=
  FastEval1.S2F3.stage2A_of_fast (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sL_11_0_56 : E1D.StageG.stage2A3 (hbOf ((leafBoxes (t2Of 11) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 11)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 11) (midS 11 0) (isRE (csOf 11 0)) (env2E 2 ((leafBoxes (t2Of 11) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 11)).getD 0 ([], [])) (csOf 11 0))
    (120 + gS.length) (gL 56) (midL 11 0 56) = true :=
  FastEval1.S2F3.stage2A3_of_fast (by decide +kernel)
theorem sk_11_0_0 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 11) ((leafBoxes (t3Of 11 0) (bTOf 11 0)).getD 0 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 11) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 11)).getD 0 ([], [])) ((leafBoxes (t3Of 11 0) (bTOf 11 0)).getD 0 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_11_0_0_56 : stage2Bq (hbOf ((leafBoxes (t3Of 11 0) (bTOf 11 0)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 11) (midS 11 0 ++ midL 11 0 56) (isRET (csOf 11 0))
    (env2ET 2 ((leafBoxes (t3Of 11 0) (bTOf 11 0)).getD 0 ([], [])) (csOf 11 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
theorem sk_11_0_1 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 11) ((leafBoxes (t3Of 11 0) (bTOf 11 0)).getD 1 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 11) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 11)).getD 0 ([], [])) ((leafBoxes (t3Of 11 0) (bTOf 11 0)).getD 1 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_11_0_1_56 : stage2Bq (hbOf ((leafBoxes (t3Of 11 0) (bTOf 11 0)).getD 1 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 11) (midS 11 0 ++ midL 11 0 56) (isRET (csOf 11 0))
    (env2ET 2 ((leafBoxes (t3Of 11 0) (bTOf 11 0)).getD 1 ([], [])) (csOf 11 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem sS_12_0 : stage2A (hbOf ((leafBoxes (t2Of 12) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 12)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 12) (isRE (csOf 12 0)) (env2E 2 ((leafBoxes (t2Of 12) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 12)).getD 0 ([], [])) (csOf 12 0)) 120 gS (midS 12 0) = true :=
  FastEval1.S2F3.stage2A_of_fast (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sL_12_0_56 : E1D.StageG.stage2A3 (hbOf ((leafBoxes (t2Of 12) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 12)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 12) (midS 12 0) (isRE (csOf 12 0)) (env2E 2 ((leafBoxes (t2Of 12) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 12)).getD 0 ([], [])) (csOf 12 0))
    (120 + gS.length) (gL 56) (midL 12 0 56) = true :=
  FastEval1.S2F3.stage2A3_of_fast (by decide +kernel)
theorem sk_12_0_0 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 12) ((leafBoxes (t3Of 12 0) (bTOf 12 0)).getD 0 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 12) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 12)).getD 0 ([], [])) ((leafBoxes (t3Of 12 0) (bTOf 12 0)).getD 0 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_12_0_0_56 : stage2Bq (hbOf ((leafBoxes (t3Of 12 0) (bTOf 12 0)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 12) (midS 12 0 ++ midL 12 0 56) (isRET (csOf 12 0))
    (env2ET 2 ((leafBoxes (t3Of 12 0) (bTOf 12 0)).getD 0 ([], [])) (csOf 12 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
theorem sk_12_0_1 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 12) ((leafBoxes (t3Of 12 0) (bTOf 12 0)).getD 1 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 12) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 12)).getD 0 ([], [])) ((leafBoxes (t3Of 12 0) (bTOf 12 0)).getD 1 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_12_0_1_56 : stage2Bq (hbOf ((leafBoxes (t3Of 12 0) (bTOf 12 0)).getD 1 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 12) (midS 12 0 ++ midL 12 0 56) (isRET (csOf 12 0))
    (env2ET 2 ((leafBoxes (t3Of 12 0) (bTOf 12 0)).getD 1 ([], [])) (csOf 12 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem sS_13_0 : stage2A (hbOf ((leafBoxes (t2Of 13) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 13)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 13) (isRE (csOf 13 0)) (env2E 2 ((leafBoxes (t2Of 13) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 13)).getD 0 ([], [])) (csOf 13 0)) 120 gS (midS 13 0) = true :=
  FastEval1.S2F3.stage2A_of_fast (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sL_13_0_56 : E1D.StageG.stage2A3 (hbOf ((leafBoxes (t2Of 13) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 13)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 13) (midS 13 0) (isRE (csOf 13 0)) (env2E 2 ((leafBoxes (t2Of 13) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 13)).getD 0 ([], [])) (csOf 13 0))
    (120 + gS.length) (gL 56) (midL 13 0 56) = true :=
  FastEval1.S2F3.stage2A3_of_fast (by decide +kernel)
theorem sk_13_0_0 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 13) ((leafBoxes (t3Of 13 0) (bTOf 13 0)).getD 0 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 13) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 13)).getD 0 ([], [])) ((leafBoxes (t3Of 13 0) (bTOf 13 0)).getD 0 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_13_0_0_56 : stage2Bq (hbOf ((leafBoxes (t3Of 13 0) (bTOf 13 0)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 13) (midS 13 0 ++ midL 13 0 56) (isRET (csOf 13 0))
    (env2ET 2 ((leafBoxes (t3Of 13 0) (bTOf 13 0)).getD 0 ([], [])) (csOf 13 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
theorem sk_13_0_1 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 13) ((leafBoxes (t3Of 13 0) (bTOf 13 0)).getD 1 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 13) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 13)).getD 0 ([], [])) ((leafBoxes (t3Of 13 0) (bTOf 13 0)).getD 1 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_13_0_1_56 : stage2Bq (hbOf ((leafBoxes (t3Of 13 0) (bTOf 13 0)).getD 1 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 13) (midS 13 0 ++ midL 13 0 56) (isRET (csOf 13 0))
    (env2ET 2 ((leafBoxes (t3Of 13 0) (bTOf 13 0)).getD 1 ([], [])) (csOf 13 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem sS_14_0 : stage2A (hbOf ((leafBoxes (t2Of 14) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 14)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 14) (isRE (csOf 14 0)) (env2E 2 ((leafBoxes (t2Of 14) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 14)).getD 0 ([], [])) (csOf 14 0)) 120 gS (midS 14 0) = true :=
  FastEval1.S2F3.stage2A_of_fast (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sL_14_0_56 : E1D.StageG.stage2A3 (hbOf ((leafBoxes (t2Of 14) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 14)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 14) (midS 14 0) (isRE (csOf 14 0)) (env2E 2 ((leafBoxes (t2Of 14) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 14)).getD 0 ([], [])) (csOf 14 0))
    (120 + gS.length) (gL 56) (midL 14 0 56) = true :=
  FastEval1.S2F3.stage2A3_of_fast (by decide +kernel)
theorem sk_14_0_0 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 14) ((leafBoxes (t3Of 14 0) (bTOf 14 0)).getD 0 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 14) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 14)).getD 0 ([], [])) ((leafBoxes (t3Of 14 0) (bTOf 14 0)).getD 0 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_14_0_0_56 : stage2Bq (hbOf ((leafBoxes (t3Of 14 0) (bTOf 14 0)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 14) (midS 14 0 ++ midL 14 0 56) (isRET (csOf 14 0))
    (env2ET 2 ((leafBoxes (t3Of 14 0) (bTOf 14 0)).getD 0 ([], [])) (csOf 14 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
theorem sk_14_0_1 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 14) ((leafBoxes (t3Of 14 0) (bTOf 14 0)).getD 1 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 14) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 14)).getD 0 ([], [])) ((leafBoxes (t3Of 14 0) (bTOf 14 0)).getD 1 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_14_0_1_56 : stage2Bq (hbOf ((leafBoxes (t3Of 14 0) (bTOf 14 0)).getD 1 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 14) (midS 14 0 ++ midL 14 0 56) (isRET (csOf 14 0))
    (env2ET 2 ((leafBoxes (t3Of 14 0) (bTOf 14 0)).getD 1 ([], [])) (csOf 14 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem sS_15_0 : stage2A (hbOf ((leafBoxes (t2Of 15) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 15)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 15) (isRE (csOf 15 0)) (env2E 2 ((leafBoxes (t2Of 15) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 15)).getD 0 ([], [])) (csOf 15 0)) 120 gS (midS 15 0) = true :=
  FastEval1.S2F3.stage2A_of_fast (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sL_15_0_56 : E1D.StageG.stage2A3 (hbOf ((leafBoxes (t2Of 15) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 15)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 15) (midS 15 0) (isRE (csOf 15 0)) (env2E 2 ((leafBoxes (t2Of 15) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 15)).getD 0 ([], [])) (csOf 15 0))
    (120 + gS.length) (gL 56) (midL 15 0 56) = true :=
  FastEval1.S2F3.stage2A3_of_fast (by decide +kernel)
theorem sk_15_0_0 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 15) ((leafBoxes (t3Of 15 0) (bTOf 15 0)).getD 0 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 15) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 15)).getD 0 ([], [])) ((leafBoxes (t3Of 15 0) (bTOf 15 0)).getD 0 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_15_0_0_56 : stage2Bq (hbOf ((leafBoxes (t3Of 15 0) (bTOf 15 0)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 15) (midS 15 0 ++ midL 15 0 56) (isRET (csOf 15 0))
    (env2ET 2 ((leafBoxes (t3Of 15 0) (bTOf 15 0)).getD 0 ([], [])) (csOf 15 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
theorem sk_15_0_1 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 15) ((leafBoxes (t3Of 15 0) (bTOf 15 0)).getD 1 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 15) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 15)).getD 0 ([], [])) ((leafBoxes (t3Of 15 0) (bTOf 15 0)).getD 1 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_15_0_1_56 : stage2Bq (hbOf ((leafBoxes (t3Of 15 0) (bTOf 15 0)).getD 1 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 15) (midS 15 0 ++ midL 15 0 56) (isRET (csOf 15 0))
    (env2ET 2 ((leafBoxes (t3Of 15 0) (bTOf 15 0)).getD 1 ([], [])) (csOf 15 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel

end RBCLEBP.W.PB00200.U4V8.EB
