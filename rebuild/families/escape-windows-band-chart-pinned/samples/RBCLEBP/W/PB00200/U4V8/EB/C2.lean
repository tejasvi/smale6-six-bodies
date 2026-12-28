import RBCLEBP.W.PB00200.U4V8.EB.Data
import FastEval1.S2A3Eq

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RBCLEBP.W.PB00200.U4V8.EB

open HA1.GK HA1.GK.TM2 L8B.F1.Iv MinkALeaf MinkALeaf.Rcp2 MinkA.CoreK1 MinkA.CoreK1.R5 RCF2.EC E1D.EBC

set_option maxHeartbeats 0 in
theorem sS_16_0 : stage2A (hbOf ((leafBoxes (t2Of 16) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 16)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 16) (isRE (csOf 16 0)) (env2E 2 ((leafBoxes (t2Of 16) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 16)).getD 0 ([], [])) (csOf 16 0)) 120 gS (midS 16 0) = true :=
  FastEval1.S2F3.stage2A_of_fast (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sL_16_0_56 : E1D.StageG.stage2A3 (hbOf ((leafBoxes (t2Of 16) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 16)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 16) (midS 16 0) (isRE (csOf 16 0)) (env2E 2 ((leafBoxes (t2Of 16) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 16)).getD 0 ([], [])) (csOf 16 0))
    (120 + gS.length) (gL 56) (midL 16 0 56) = true :=
  FastEval1.S2F3.stage2A3_of_fast (by decide +kernel)
theorem sk_16_0_0 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 16) ((leafBoxes (t3Of 16 0) (bTOf 16 0)).getD 0 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 16) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 16)).getD 0 ([], [])) ((leafBoxes (t3Of 16 0) (bTOf 16 0)).getD 0 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_16_0_0_56 : stage2Bq (hbOf ((leafBoxes (t3Of 16 0) (bTOf 16 0)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 16) (midS 16 0 ++ midL 16 0 56) (isRET (csOf 16 0))
    (env2ET 2 ((leafBoxes (t3Of 16 0) (bTOf 16 0)).getD 0 ([], [])) (csOf 16 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
theorem sk_16_0_1 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 16) ((leafBoxes (t3Of 16 0) (bTOf 16 0)).getD 1 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 16) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 16)).getD 0 ([], [])) ((leafBoxes (t3Of 16 0) (bTOf 16 0)).getD 1 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_16_0_1_56 : stage2Bq (hbOf ((leafBoxes (t3Of 16 0) (bTOf 16 0)).getD 1 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 16) (midS 16 0 ++ midL 16 0 56) (isRET (csOf 16 0))
    (env2ET 2 ((leafBoxes (t3Of 16 0) (bTOf 16 0)).getD 1 ([], [])) (csOf 16 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem sS_17_0 : stage2A (hbOf ((leafBoxes (t2Of 17) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 17)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 17) (isRE (csOf 17 0)) (env2E 2 ((leafBoxes (t2Of 17) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 17)).getD 0 ([], [])) (csOf 17 0)) 120 gS (midS 17 0) = true :=
  FastEval1.S2F3.stage2A_of_fast (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sL_17_0_56 : E1D.StageG.stage2A3 (hbOf ((leafBoxes (t2Of 17) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 17)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 17) (midS 17 0) (isRE (csOf 17 0)) (env2E 2 ((leafBoxes (t2Of 17) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 17)).getD 0 ([], [])) (csOf 17 0))
    (120 + gS.length) (gL 56) (midL 17 0 56) = true :=
  FastEval1.S2F3.stage2A3_of_fast (by decide +kernel)
theorem sk_17_0_0 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 17) ((leafBoxes (t3Of 17 0) (bTOf 17 0)).getD 0 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 17) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 17)).getD 0 ([], [])) ((leafBoxes (t3Of 17 0) (bTOf 17 0)).getD 0 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_17_0_0_56 : stage2Bq (hbOf ((leafBoxes (t3Of 17 0) (bTOf 17 0)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 17) (midS 17 0 ++ midL 17 0 56) (isRET (csOf 17 0))
    (env2ET 2 ((leafBoxes (t3Of 17 0) (bTOf 17 0)).getD 0 ([], [])) (csOf 17 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
theorem sk_17_0_1 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 17) ((leafBoxes (t3Of 17 0) (bTOf 17 0)).getD 1 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 17) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 17)).getD 0 ([], [])) ((leafBoxes (t3Of 17 0) (bTOf 17 0)).getD 1 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_17_0_1_56 : stage2Bq (hbOf ((leafBoxes (t3Of 17 0) (bTOf 17 0)).getD 1 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 17) (midS 17 0 ++ midL 17 0 56) (isRET (csOf 17 0))
    (env2ET 2 ((leafBoxes (t3Of 17 0) (bTOf 17 0)).getD 1 ([], [])) (csOf 17 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem sS_18_0 : stage2A (hbOf ((leafBoxes (t2Of 18) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 18)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 18) (isRE (csOf 18 0)) (env2E 2 ((leafBoxes (t2Of 18) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 18)).getD 0 ([], [])) (csOf 18 0)) 120 gS (midS 18 0) = true :=
  FastEval1.S2F3.stage2A_of_fast (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sL_18_0_56 : E1D.StageG.stage2A3 (hbOf ((leafBoxes (t2Of 18) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 18)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 18) (midS 18 0) (isRE (csOf 18 0)) (env2E 2 ((leafBoxes (t2Of 18) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 18)).getD 0 ([], [])) (csOf 18 0))
    (120 + gS.length) (gL 56) (midL 18 0 56) = true :=
  FastEval1.S2F3.stage2A3_of_fast (by decide +kernel)
theorem sk_18_0_0 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 18) ((leafBoxes (t3Of 18 0) (bTOf 18 0)).getD 0 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 18) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 18)).getD 0 ([], [])) ((leafBoxes (t3Of 18 0) (bTOf 18 0)).getD 0 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_18_0_0_56 : stage2Bq (hbOf ((leafBoxes (t3Of 18 0) (bTOf 18 0)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 18) (midS 18 0 ++ midL 18 0 56) (isRET (csOf 18 0))
    (env2ET 2 ((leafBoxes (t3Of 18 0) (bTOf 18 0)).getD 0 ([], [])) (csOf 18 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
theorem sk_18_0_1 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 18) ((leafBoxes (t3Of 18 0) (bTOf 18 0)).getD 1 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 18) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 18)).getD 0 ([], [])) ((leafBoxes (t3Of 18 0) (bTOf 18 0)).getD 1 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_18_0_1_56 : stage2Bq (hbOf ((leafBoxes (t3Of 18 0) (bTOf 18 0)).getD 1 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 18) (midS 18 0 ++ midL 18 0 56) (isRET (csOf 18 0))
    (env2ET 2 ((leafBoxes (t3Of 18 0) (bTOf 18 0)).getD 1 ([], [])) (csOf 18 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem sS_19_0 : stage2A (hbOf ((leafBoxes (t2Of 19) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 19)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 19) (isRE (csOf 19 0)) (env2E 2 ((leafBoxes (t2Of 19) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 19)).getD 0 ([], [])) (csOf 19 0)) 120 gS (midS 19 0) = true :=
  FastEval1.S2F3.stage2A_of_fast (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sL_19_0_56 : E1D.StageG.stage2A3 (hbOf ((leafBoxes (t2Of 19) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 19)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 19) (midS 19 0) (isRE (csOf 19 0)) (env2E 2 ((leafBoxes (t2Of 19) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 19)).getD 0 ([], [])) (csOf 19 0))
    (120 + gS.length) (gL 56) (midL 19 0 56) = true :=
  FastEval1.S2F3.stage2A3_of_fast (by decide +kernel)
theorem sk_19_0_0 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 19) ((leafBoxes (t3Of 19 0) (bTOf 19 0)).getD 0 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 19) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 19)).getD 0 ([], [])) ((leafBoxes (t3Of 19 0) (bTOf 19 0)).getD 0 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_19_0_0_56 : stage2Bq (hbOf ((leafBoxes (t3Of 19 0) (bTOf 19 0)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 19) (midS 19 0 ++ midL 19 0 56) (isRET (csOf 19 0))
    (env2ET 2 ((leafBoxes (t3Of 19 0) (bTOf 19 0)).getD 0 ([], [])) (csOf 19 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
theorem sk_19_0_1 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 19) ((leafBoxes (t3Of 19 0) (bTOf 19 0)).getD 1 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 19) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 19)).getD 0 ([], [])) ((leafBoxes (t3Of 19 0) (bTOf 19 0)).getD 1 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_19_0_1_56 : stage2Bq (hbOf ((leafBoxes (t3Of 19 0) (bTOf 19 0)).getD 1 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 19) (midS 19 0 ++ midL 19 0 56) (isRET (csOf 19 0))
    (env2ET 2 ((leafBoxes (t3Of 19 0) (bTOf 19 0)).getD 1 ([], [])) (csOf 19 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem sS_20_0 : stage2A (hbOf ((leafBoxes (t2Of 20) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 20)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 20) (isRE (csOf 20 0)) (env2E 2 ((leafBoxes (t2Of 20) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 20)).getD 0 ([], [])) (csOf 20 0)) 120 gS (midS 20 0) = true :=
  FastEval1.S2F3.stage2A_of_fast (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sL_20_0_56 : E1D.StageG.stage2A3 (hbOf ((leafBoxes (t2Of 20) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 20)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 20) (midS 20 0) (isRE (csOf 20 0)) (env2E 2 ((leafBoxes (t2Of 20) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 20)).getD 0 ([], [])) (csOf 20 0))
    (120 + gS.length) (gL 56) (midL 20 0 56) = true :=
  FastEval1.S2F3.stage2A3_of_fast (by decide +kernel)
theorem sk_20_0_0 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 20) ((leafBoxes (t3Of 20 0) (bTOf 20 0)).getD 0 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 20) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 20)).getD 0 ([], [])) ((leafBoxes (t3Of 20 0) (bTOf 20 0)).getD 0 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_20_0_0_56 : stage2Bq (hbOf ((leafBoxes (t3Of 20 0) (bTOf 20 0)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 20) (midS 20 0 ++ midL 20 0 56) (isRET (csOf 20 0))
    (env2ET 2 ((leafBoxes (t3Of 20 0) (bTOf 20 0)).getD 0 ([], [])) (csOf 20 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
theorem sk_20_0_1 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 20) ((leafBoxes (t3Of 20 0) (bTOf 20 0)).getD 1 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 20) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 20)).getD 0 ([], [])) ((leafBoxes (t3Of 20 0) (bTOf 20 0)).getD 1 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_20_0_1_56 : stage2Bq (hbOf ((leafBoxes (t3Of 20 0) (bTOf 20 0)).getD 1 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 20) (midS 20 0 ++ midL 20 0 56) (isRET (csOf 20 0))
    (env2ET 2 ((leafBoxes (t3Of 20 0) (bTOf 20 0)).getD 1 ([], [])) (csOf 20 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem sS_21_0 : stage2A (hbOf ((leafBoxes (t2Of 21) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 21)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 21) (isRE (csOf 21 0)) (env2E 2 ((leafBoxes (t2Of 21) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 21)).getD 0 ([], [])) (csOf 21 0)) 120 gS (midS 21 0) = true :=
  FastEval1.S2F3.stage2A_of_fast (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sL_21_0_56 : E1D.StageG.stage2A3 (hbOf ((leafBoxes (t2Of 21) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 21)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 21) (midS 21 0) (isRE (csOf 21 0)) (env2E 2 ((leafBoxes (t2Of 21) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 21)).getD 0 ([], [])) (csOf 21 0))
    (120 + gS.length) (gL 56) (midL 21 0 56) = true :=
  FastEval1.S2F3.stage2A3_of_fast (by decide +kernel)
theorem sk_21_0_0 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 21) ((leafBoxes (t3Of 21 0) (bTOf 21 0)).getD 0 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 21) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 21)).getD 0 ([], [])) ((leafBoxes (t3Of 21 0) (bTOf 21 0)).getD 0 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_21_0_0_56 : stage2Bq (hbOf ((leafBoxes (t3Of 21 0) (bTOf 21 0)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 21) (midS 21 0 ++ midL 21 0 56) (isRET (csOf 21 0))
    (env2ET 2 ((leafBoxes (t3Of 21 0) (bTOf 21 0)).getD 0 ([], [])) (csOf 21 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
theorem sk_21_0_1 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 21) ((leafBoxes (t3Of 21 0) (bTOf 21 0)).getD 1 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 21) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 21)).getD 0 ([], [])) ((leafBoxes (t3Of 21 0) (bTOf 21 0)).getD 1 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_21_0_1_56 : stage2Bq (hbOf ((leafBoxes (t3Of 21 0) (bTOf 21 0)).getD 1 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 21) (midS 21 0 ++ midL 21 0 56) (isRET (csOf 21 0))
    (env2ET 2 ((leafBoxes (t3Of 21 0) (bTOf 21 0)).getD 1 ([], [])) (csOf 21 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem sS_22_0 : stage2A (hbOf ((leafBoxes (t2Of 22) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 22)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 22) (isRE (csOf 22 0)) (env2E 2 ((leafBoxes (t2Of 22) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 22)).getD 0 ([], [])) (csOf 22 0)) 120 gS (midS 22 0) = true :=
  FastEval1.S2F3.stage2A_of_fast (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sL_22_0_56 : E1D.StageG.stage2A3 (hbOf ((leafBoxes (t2Of 22) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 22)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 22) (midS 22 0) (isRE (csOf 22 0)) (env2E 2 ((leafBoxes (t2Of 22) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 22)).getD 0 ([], [])) (csOf 22 0))
    (120 + gS.length) (gL 56) (midL 22 0 56) = true :=
  FastEval1.S2F3.stage2A3_of_fast (by decide +kernel)
theorem sk_22_0_0 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 22) ((leafBoxes (t3Of 22 0) (bTOf 22 0)).getD 0 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 22) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 22)).getD 0 ([], [])) ((leafBoxes (t3Of 22 0) (bTOf 22 0)).getD 0 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_22_0_0_56 : stage2Bq (hbOf ((leafBoxes (t3Of 22 0) (bTOf 22 0)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 22) (midS 22 0 ++ midL 22 0 56) (isRET (csOf 22 0))
    (env2ET 2 ((leafBoxes (t3Of 22 0) (bTOf 22 0)).getD 0 ([], [])) (csOf 22 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
theorem sk_22_0_1 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 22) ((leafBoxes (t3Of 22 0) (bTOf 22 0)).getD 1 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 22) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 22)).getD 0 ([], [])) ((leafBoxes (t3Of 22 0) (bTOf 22 0)).getD 1 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_22_0_1_56 : stage2Bq (hbOf ((leafBoxes (t3Of 22 0) (bTOf 22 0)).getD 1 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 22) (midS 22 0 ++ midL 22 0 56) (isRET (csOf 22 0))
    (env2ET 2 ((leafBoxes (t3Of 22 0) (bTOf 22 0)).getD 1 ([], [])) (csOf 22 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem sS_23_0 : stage2A (hbOf ((leafBoxes (t2Of 23) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 23)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 23) (isRE (csOf 23 0)) (env2E 2 ((leafBoxes (t2Of 23) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 23)).getD 0 ([], [])) (csOf 23 0)) 120 gS (midS 23 0) = true :=
  FastEval1.S2F3.stage2A_of_fast (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sL_23_0_56 : E1D.StageG.stage2A3 (hbOf ((leafBoxes (t2Of 23) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 23)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 23) (midS 23 0) (isRE (csOf 23 0)) (env2E 2 ((leafBoxes (t2Of 23) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 23)).getD 0 ([], [])) (csOf 23 0))
    (120 + gS.length) (gL 56) (midL 23 0 56) = true :=
  FastEval1.S2F3.stage2A3_of_fast (by decide +kernel)
theorem sk_23_0_0 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 23) ((leafBoxes (t3Of 23 0) (bTOf 23 0)).getD 0 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 23) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 23)).getD 0 ([], [])) ((leafBoxes (t3Of 23 0) (bTOf 23 0)).getD 0 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_23_0_0_56 : stage2Bq (hbOf ((leafBoxes (t3Of 23 0) (bTOf 23 0)).getD 0 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 23) (midS 23 0 ++ midL 23 0 56) (isRET (csOf 23 0))
    (env2ET 2 ((leafBoxes (t3Of 23 0) (bTOf 23 0)).getD 0 ([], [])) (csOf 23 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel
theorem sk_23_0_1 : sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 23) ((leafBoxes (t3Of 23 0) (bTOf 23 0)).getD 1 ([], [])) = true ∧ sameK (2 + 1) ((leafBoxes (t2Of 23) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 23)).getD 0 ([], [])) ((leafBoxes (t3Of 23 0) (bTOf 23 0)).getD 1 ([], [])) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sb_23_0_1_56 : stage2Bq (hbOf ((leafBoxes (t3Of 23 0) (bTOf 23 0)).getD 1 ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 23) (midS 23 0 ++ midL 23 0 56) (isRET (csOf 23 0))
    (env2ET 2 ((leafBoxes (t3Of 23 0) (bTOf 23 0)).getD 1 ([], [])) (csOf 23 0)) (120 + gS.length + (gL 56).length) (gB 56) (fsE 56) = true := by
  decide +kernel

end RBCLEBP.W.PB00200.U4V8.EB
