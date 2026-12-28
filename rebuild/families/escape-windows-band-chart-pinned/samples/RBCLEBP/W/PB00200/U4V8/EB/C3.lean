import RBCLEBP.W.PB00200.U4V8.EB.Data
import FastEval1.S2A3Eq

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RBCLEBP.W.PB00200.U4V8.EB

open HA1.GK HA1.GK.TM2 L8B.F1.Iv MinkALeaf MinkALeaf.Rcp2 MinkA.CoreK1 MinkA.CoreK1.R5 RCF2.EC E1D.EBC

set_option maxHeartbeats 0 in
theorem sS_24_0 : stage2A (hbOf ((leafBoxes (t2Of 24) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 24)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 24) (isRE (csOf 24 0)) (env2E 2 ((leafBoxes (t2Of 24) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 24)).getD 0 ([], [])) (csOf 24 0)) 120 gS (midS 24 0) = true :=
  FastEval1.S2F3.stage2A_of_fast (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sL_24_0_56 : E1D.StageG.stage2A3 (hbOf ((leafBoxes (t2Of 24) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 24)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 24) (midS 24 0) (isRE (csOf 24 0)) (env2E 2 ((leafBoxes (t2Of 24) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 24)).getD 0 ([], [])) (csOf 24 0))
    (120 + gS.length) (gL 56) (midL 24 0 56) = true :=
  FastEval1.S2F3.stage2A3_of_fast (by decide +kernel)
theorem sk_24_0_0 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 24) ((leafBoxes (t3Of 24 0) (bTOf 24 0)).getD 0 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 24) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 24)).getD 0 ([], [])) ((leafBoxes (t3Of 24 0) (bTOf 24 0)).getD 0 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_24_0_0_56 : stage2Bq (hbOf ((leafBoxes (t3Of 24 0) (bTOf 24 0)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 24) (midS 24 0 ++ midL 24 0 56) (isRET (csOf 24 0))
    (env2ET 2 ((leafBoxes (t3Of 24 0) (bTOf 24 0)).getD 0 ([], [])) (csOf 24 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
theorem sk_24_0_1 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 24) ((leafBoxes (t3Of 24 0) (bTOf 24 0)).getD 1 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 24) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 24)).getD 0 ([], [])) ((leafBoxes (t3Of 24 0) (bTOf 24 0)).getD 1 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_24_0_1_56 : stage2Bq (hbOf ((leafBoxes (t3Of 24 0) (bTOf 24 0)).getD 1 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 24) (midS 24 0 ++ midL 24 0 56) (isRET (csOf 24 0))
    (env2ET 2 ((leafBoxes (t3Of 24 0) (bTOf 24 0)).getD 1 ([], [])) (csOf 24 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem sS_25_0 : stage2A (hbOf ((leafBoxes (t2Of 25) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 25)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 25) (isRE (csOf 25 0)) (env2E 2 ((leafBoxes (t2Of 25) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 25)).getD 0 ([], [])) (csOf 25 0)) 120 gS (midS 25 0) = true :=
  FastEval1.S2F3.stage2A_of_fast (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sL_25_0_56 : E1D.StageG.stage2A3 (hbOf ((leafBoxes (t2Of 25) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 25)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 25) (midS 25 0) (isRE (csOf 25 0)) (env2E 2 ((leafBoxes (t2Of 25) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 25)).getD 0 ([], [])) (csOf 25 0))
    (120 + gS.length) (gL 56) (midL 25 0 56) = true :=
  FastEval1.S2F3.stage2A3_of_fast (by decide +kernel)
theorem sk_25_0_0 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 25) ((leafBoxes (t3Of 25 0) (bTOf 25 0)).getD 0 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 25) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 25)).getD 0 ([], [])) ((leafBoxes (t3Of 25 0) (bTOf 25 0)).getD 0 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_25_0_0_56 : stage2Bq (hbOf ((leafBoxes (t3Of 25 0) (bTOf 25 0)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 25) (midS 25 0 ++ midL 25 0 56) (isRET (csOf 25 0))
    (env2ET 2 ((leafBoxes (t3Of 25 0) (bTOf 25 0)).getD 0 ([], [])) (csOf 25 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
theorem sk_25_0_1 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 25) ((leafBoxes (t3Of 25 0) (bTOf 25 0)).getD 1 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 25) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 25)).getD 0 ([], [])) ((leafBoxes (t3Of 25 0) (bTOf 25 0)).getD 1 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_25_0_1_56 : stage2Bq (hbOf ((leafBoxes (t3Of 25 0) (bTOf 25 0)).getD 1 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 25) (midS 25 0 ++ midL 25 0 56) (isRET (csOf 25 0))
    (env2ET 2 ((leafBoxes (t3Of 25 0) (bTOf 25 0)).getD 1 ([], [])) (csOf 25 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem sS_26_0 : stage2A (hbOf ((leafBoxes (t2Of 26) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 26)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 26) (isRE (csOf 26 0)) (env2E 2 ((leafBoxes (t2Of 26) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 26)).getD 0 ([], [])) (csOf 26 0)) 120 gS (midS 26 0) = true :=
  FastEval1.S2F3.stage2A_of_fast (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sL_26_0_56 : E1D.StageG.stage2A3 (hbOf ((leafBoxes (t2Of 26) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 26)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 26) (midS 26 0) (isRE (csOf 26 0)) (env2E 2 ((leafBoxes (t2Of 26) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 26)).getD 0 ([], [])) (csOf 26 0))
    (120 + gS.length) (gL 56) (midL 26 0 56) = true :=
  FastEval1.S2F3.stage2A3_of_fast (by decide +kernel)
theorem sk_26_0_0 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 26) ((leafBoxes (t3Of 26 0) (bTOf 26 0)).getD 0 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 26) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 26)).getD 0 ([], [])) ((leafBoxes (t3Of 26 0) (bTOf 26 0)).getD 0 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_26_0_0_56 : stage2Bq (hbOf ((leafBoxes (t3Of 26 0) (bTOf 26 0)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 26) (midS 26 0 ++ midL 26 0 56) (isRET (csOf 26 0))
    (env2ET 2 ((leafBoxes (t3Of 26 0) (bTOf 26 0)).getD 0 ([], [])) (csOf 26 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
theorem sk_26_0_1 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 26) ((leafBoxes (t3Of 26 0) (bTOf 26 0)).getD 1 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 26) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 26)).getD 0 ([], [])) ((leafBoxes (t3Of 26 0) (bTOf 26 0)).getD 1 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_26_0_1_56 : stage2Bq (hbOf ((leafBoxes (t3Of 26 0) (bTOf 26 0)).getD 1 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 26) (midS 26 0 ++ midL 26 0 56) (isRET (csOf 26 0))
    (env2ET 2 ((leafBoxes (t3Of 26 0) (bTOf 26 0)).getD 1 ([], [])) (csOf 26 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem sS_27_0 : stage2A (hbOf ((leafBoxes (t2Of 27) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 27)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 27) (isRE (csOf 27 0)) (env2E 2 ((leafBoxes (t2Of 27) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 27)).getD 0 ([], [])) (csOf 27 0)) 120 gS (midS 27 0) = true :=
  FastEval1.S2F3.stage2A_of_fast (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sL_27_0_56 : E1D.StageG.stage2A3 (hbOf ((leafBoxes (t2Of 27) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 27)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 27) (midS 27 0) (isRE (csOf 27 0)) (env2E 2 ((leafBoxes (t2Of 27) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 27)).getD 0 ([], [])) (csOf 27 0))
    (120 + gS.length) (gL 56) (midL 27 0 56) = true :=
  FastEval1.S2F3.stage2A3_of_fast (by decide +kernel)
theorem sk_27_0_0 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 27) ((leafBoxes (t3Of 27 0) (bTOf 27 0)).getD 0 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 27) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 27)).getD 0 ([], [])) ((leafBoxes (t3Of 27 0) (bTOf 27 0)).getD 0 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_27_0_0_56 : stage2Bq (hbOf ((leafBoxes (t3Of 27 0) (bTOf 27 0)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 27) (midS 27 0 ++ midL 27 0 56) (isRET (csOf 27 0))
    (env2ET 2 ((leafBoxes (t3Of 27 0) (bTOf 27 0)).getD 0 ([], [])) (csOf 27 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
theorem sk_27_0_1 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 27) ((leafBoxes (t3Of 27 0) (bTOf 27 0)).getD 1 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 27) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 27)).getD 0 ([], [])) ((leafBoxes (t3Of 27 0) (bTOf 27 0)).getD 1 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_27_0_1_56 : stage2Bq (hbOf ((leafBoxes (t3Of 27 0) (bTOf 27 0)).getD 1 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 27) (midS 27 0 ++ midL 27 0 56) (isRET (csOf 27 0))
    (env2ET 2 ((leafBoxes (t3Of 27 0) (bTOf 27 0)).getD 1 ([], [])) (csOf 27 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem sS_28_0 : stage2A (hbOf ((leafBoxes (t2Of 28) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 28)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 28) (isRE (csOf 28 0)) (env2E 2 ((leafBoxes (t2Of 28) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 28)).getD 0 ([], [])) (csOf 28 0)) 120 gS (midS 28 0) = true :=
  FastEval1.S2F3.stage2A_of_fast (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sL_28_0_56 : E1D.StageG.stage2A3 (hbOf ((leafBoxes (t2Of 28) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 28)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 28) (midS 28 0) (isRE (csOf 28 0)) (env2E 2 ((leafBoxes (t2Of 28) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 28)).getD 0 ([], [])) (csOf 28 0))
    (120 + gS.length) (gL 56) (midL 28 0 56) = true :=
  FastEval1.S2F3.stage2A3_of_fast (by decide +kernel)
theorem sk_28_0_0 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 28) ((leafBoxes (t3Of 28 0) (bTOf 28 0)).getD 0 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 28) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 28)).getD 0 ([], [])) ((leafBoxes (t3Of 28 0) (bTOf 28 0)).getD 0 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_28_0_0_56 : stage2Bq (hbOf ((leafBoxes (t3Of 28 0) (bTOf 28 0)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 28) (midS 28 0 ++ midL 28 0 56) (isRET (csOf 28 0))
    (env2ET 2 ((leafBoxes (t3Of 28 0) (bTOf 28 0)).getD 0 ([], [])) (csOf 28 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
theorem sk_28_0_1 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 28) ((leafBoxes (t3Of 28 0) (bTOf 28 0)).getD 1 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 28) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 28)).getD 0 ([], [])) ((leafBoxes (t3Of 28 0) (bTOf 28 0)).getD 1 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_28_0_1_56 : stage2Bq (hbOf ((leafBoxes (t3Of 28 0) (bTOf 28 0)).getD 1 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 28) (midS 28 0 ++ midL 28 0 56) (isRET (csOf 28 0))
    (env2ET 2 ((leafBoxes (t3Of 28 0) (bTOf 28 0)).getD 1 ([], [])) (csOf 28 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem sS_29_0 : stage2A (hbOf ((leafBoxes (t2Of 29) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 29)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 29) (isRE (csOf 29 0)) (env2E 2 ((leafBoxes (t2Of 29) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 29)).getD 0 ([], [])) (csOf 29 0)) 120 gS (midS 29 0) = true :=
  FastEval1.S2F3.stage2A_of_fast (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sL_29_0_56 : E1D.StageG.stage2A3 (hbOf ((leafBoxes (t2Of 29) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 29)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 29) (midS 29 0) (isRE (csOf 29 0)) (env2E 2 ((leafBoxes (t2Of 29) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 29)).getD 0 ([], [])) (csOf 29 0))
    (120 + gS.length) (gL 56) (midL 29 0 56) = true :=
  FastEval1.S2F3.stage2A3_of_fast (by decide +kernel)
theorem sk_29_0_0 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 29) ((leafBoxes (t3Of 29 0) (bTOf 29 0)).getD 0 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 29) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 29)).getD 0 ([], [])) ((leafBoxes (t3Of 29 0) (bTOf 29 0)).getD 0 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_29_0_0_56 : stage2Bq (hbOf ((leafBoxes (t3Of 29 0) (bTOf 29 0)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 29) (midS 29 0 ++ midL 29 0 56) (isRET (csOf 29 0))
    (env2ET 2 ((leafBoxes (t3Of 29 0) (bTOf 29 0)).getD 0 ([], [])) (csOf 29 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
theorem sk_29_0_1 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 29) ((leafBoxes (t3Of 29 0) (bTOf 29 0)).getD 1 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 29) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 29)).getD 0 ([], [])) ((leafBoxes (t3Of 29 0) (bTOf 29 0)).getD 1 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_29_0_1_56 : stage2Bq (hbOf ((leafBoxes (t3Of 29 0) (bTOf 29 0)).getD 1 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 29) (midS 29 0 ++ midL 29 0 56) (isRET (csOf 29 0))
    (env2ET 2 ((leafBoxes (t3Of 29 0) (bTOf 29 0)).getD 1 ([], [])) (csOf 29 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem sS_30_0 : stage2A (hbOf ((leafBoxes (t2Of 30) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 30)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 30) (isRE (csOf 30 0)) (env2E 2 ((leafBoxes (t2Of 30) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 30)).getD 0 ([], [])) (csOf 30 0)) 120 gS (midS 30 0) = true :=
  FastEval1.S2F3.stage2A_of_fast (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sL_30_0_56 : E1D.StageG.stage2A3 (hbOf ((leafBoxes (t2Of 30) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 30)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 30) (midS 30 0) (isRE (csOf 30 0)) (env2E 2 ((leafBoxes (t2Of 30) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 30)).getD 0 ([], [])) (csOf 30 0))
    (120 + gS.length) (gL 56) (midL 30 0 56) = true :=
  FastEval1.S2F3.stage2A3_of_fast (by decide +kernel)
theorem sk_30_0_0 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 30) ((leafBoxes (t3Of 30 0) (bTOf 30 0)).getD 0 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 30) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 30)).getD 0 ([], [])) ((leafBoxes (t3Of 30 0) (bTOf 30 0)).getD 0 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_30_0_0_56 : stage2Bq (hbOf ((leafBoxes (t3Of 30 0) (bTOf 30 0)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 30) (midS 30 0 ++ midL 30 0 56) (isRET (csOf 30 0))
    (env2ET 2 ((leafBoxes (t3Of 30 0) (bTOf 30 0)).getD 0 ([], [])) (csOf 30 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
theorem sk_30_0_1 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 30) ((leafBoxes (t3Of 30 0) (bTOf 30 0)).getD 1 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 30) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 30)).getD 0 ([], [])) ((leafBoxes (t3Of 30 0) (bTOf 30 0)).getD 1 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_30_0_1_56 : stage2Bq (hbOf ((leafBoxes (t3Of 30 0) (bTOf 30 0)).getD 1 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 30) (midS 30 0 ++ midL 30 0 56) (isRET (csOf 30 0))
    (env2ET 2 ((leafBoxes (t3Of 30 0) (bTOf 30 0)).getD 1 ([], [])) (csOf 30 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem sS_31_0 : stage2A (hbOf ((leafBoxes (t2Of 31) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 31)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 31) (isRE (csOf 31 0)) (env2E 2 ((leafBoxes (t2Of 31) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 31)).getD 0 ([], [])) (csOf 31 0)) 120 gS (midS 31 0) = true :=
  FastEval1.S2F3.stage2A_of_fast (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sL_31_0_56 : E1D.StageG.stage2A3 (hbOf ((leafBoxes (t2Of 31) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 31)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 31) (midS 31 0) (isRE (csOf 31 0)) (env2E 2 ((leafBoxes (t2Of 31) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 31)).getD 0 ([], [])) (csOf 31 0))
    (120 + gS.length) (gL 56) (midL 31 0 56) = true :=
  FastEval1.S2F3.stage2A3_of_fast (by decide +kernel)
theorem sk_31_0_0 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 31) ((leafBoxes (t3Of 31 0) (bTOf 31 0)).getD 0 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 31) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 31)).getD 0 ([], [])) ((leafBoxes (t3Of 31 0) (bTOf 31 0)).getD 0 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_31_0_0_56 : stage2Bq (hbOf ((leafBoxes (t3Of 31 0) (bTOf 31 0)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 31) (midS 31 0 ++ midL 31 0 56) (isRET (csOf 31 0))
    (env2ET 2 ((leafBoxes (t3Of 31 0) (bTOf 31 0)).getD 0 ([], [])) (csOf 31 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
theorem sk_31_0_1 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 31) ((leafBoxes (t3Of 31 0) (bTOf 31 0)).getD 1 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 31) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 31)).getD 0 ([], [])) ((leafBoxes (t3Of 31 0) (bTOf 31 0)).getD 1 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_31_0_1_56 : stage2Bq (hbOf ((leafBoxes (t3Of 31 0) (bTOf 31 0)).getD 1 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 31) (midS 31 0 ++ midL 31 0 56) (isRET (csOf 31 0))
    (env2ET 2 ((leafBoxes (t3Of 31 0) (bTOf 31 0)).getD 1 ([], [])) (csOf 31 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel

end RBCLEBP.W.PB00200.U4V8.EB
