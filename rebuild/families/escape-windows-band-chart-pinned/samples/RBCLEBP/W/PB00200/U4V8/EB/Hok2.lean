import RBCLEBP.W.PB00200.U4V8.EB.C0
import RBCLEBP.W.PB00200.U4V8.EB.C1
import RBCLEBP.W.PB00200.U4V8.EB.C2
import RBCLEBP.W.PB00200.U4V8.EB.C3

set_option autoImplicit false
set_option maxRecDepth 100000

set_option maxHeartbeats 0

namespace RBCLEBP.W.PB00200.U4V8.EB

open HA1.GK HA1.GK.TM2 L8B.F1.Iv MinkALeaf MinkALeaf.Rcp2 MinkA.CoreK1 MinkA.CoreK1.R5 RCF2.EC E1D.EBC

theorem len2_0 : (leafBoxes (t2Of 0) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 0)).length = 1 := by decide +kernel
theorem s1_0_0 : csOK (csOf 0 0) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 0) = true ∧ ((csOf 0 0).lookup 12).isNone = true ∧
    (csOf 0 0).all (fun e => decide (e.1 < 120)) = true ∧ sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 0) ((leafBoxes (t2Of 0) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 0)).getD 0 ([], [])) = true ∧
    coverTK 2 ((leafBoxes (t2Of 0) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 0)).getD 0 ([], [])) (bTOf 0 0) 0 (TnOf 0 0) = true := by decide +kernel
theorem len3_0_0 : (leafBoxes (t3Of 0 0) (bTOf 0 0)).length = 2 := by decide +kernel
theorem len2_1 : (leafBoxes (t2Of 1) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 1)).length = 1 := by decide +kernel
theorem s1_1_0 : csOK (csOf 1 0) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 1) = true ∧ ((csOf 1 0).lookup 12).isNone = true ∧
    (csOf 1 0).all (fun e => decide (e.1 < 120)) = true ∧ sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 1) ((leafBoxes (t2Of 1) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 1)).getD 0 ([], [])) = true ∧
    coverTK 2 ((leafBoxes (t2Of 1) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 1)).getD 0 ([], [])) (bTOf 1 0) 0 (TnOf 1 0) = true := by decide +kernel
theorem len3_1_0 : (leafBoxes (t3Of 1 0) (bTOf 1 0)).length = 2 := by decide +kernel
theorem len2_2 : (leafBoxes (t2Of 2) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 2)).length = 1 := by decide +kernel
theorem s1_2_0 : csOK (csOf 2 0) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 2) = true ∧ ((csOf 2 0).lookup 12).isNone = true ∧
    (csOf 2 0).all (fun e => decide (e.1 < 120)) = true ∧ sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 2) ((leafBoxes (t2Of 2) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 2)).getD 0 ([], [])) = true ∧
    coverTK 2 ((leafBoxes (t2Of 2) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 2)).getD 0 ([], [])) (bTOf 2 0) 0 (TnOf 2 0) = true := by decide +kernel
theorem len3_2_0 : (leafBoxes (t3Of 2 0) (bTOf 2 0)).length = 2 := by decide +kernel
theorem len2_3 : (leafBoxes (t2Of 3) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 3)).length = 1 := by decide +kernel
theorem s1_3_0 : csOK (csOf 3 0) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 3) = true ∧ ((csOf 3 0).lookup 12).isNone = true ∧
    (csOf 3 0).all (fun e => decide (e.1 < 120)) = true ∧ sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 3) ((leafBoxes (t2Of 3) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 3)).getD 0 ([], [])) = true ∧
    coverTK 2 ((leafBoxes (t2Of 3) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 3)).getD 0 ([], [])) (bTOf 3 0) 0 (TnOf 3 0) = true := by decide +kernel
theorem len3_3_0 : (leafBoxes (t3Of 3 0) (bTOf 3 0)).length = 2 := by decide +kernel
theorem len2_4 : (leafBoxes (t2Of 4) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 4)).length = 1 := by decide +kernel
theorem s1_4_0 : csOK (csOf 4 0) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 4) = true ∧ ((csOf 4 0).lookup 12).isNone = true ∧
    (csOf 4 0).all (fun e => decide (e.1 < 120)) = true ∧ sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 4) ((leafBoxes (t2Of 4) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 4)).getD 0 ([], [])) = true ∧
    coverTK 2 ((leafBoxes (t2Of 4) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 4)).getD 0 ([], [])) (bTOf 4 0) 0 (TnOf 4 0) = true := by decide +kernel
theorem len3_4_0 : (leafBoxes (t3Of 4 0) (bTOf 4 0)).length = 2 := by decide +kernel
theorem len2_5 : (leafBoxes (t2Of 5) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 5)).length = 1 := by decide +kernel
theorem s1_5_0 : csOK (csOf 5 0) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 5) = true ∧ ((csOf 5 0).lookup 12).isNone = true ∧
    (csOf 5 0).all (fun e => decide (e.1 < 120)) = true ∧ sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 5) ((leafBoxes (t2Of 5) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 5)).getD 0 ([], [])) = true ∧
    coverTK 2 ((leafBoxes (t2Of 5) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 5)).getD 0 ([], [])) (bTOf 5 0) 0 (TnOf 5 0) = true := by decide +kernel
theorem len3_5_0 : (leafBoxes (t3Of 5 0) (bTOf 5 0)).length = 2 := by decide +kernel
theorem len2_6 : (leafBoxes (t2Of 6) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 6)).length = 1 := by decide +kernel
theorem s1_6_0 : csOK (csOf 6 0) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 6) = true ∧ ((csOf 6 0).lookup 12).isNone = true ∧
    (csOf 6 0).all (fun e => decide (e.1 < 120)) = true ∧ sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 6) ((leafBoxes (t2Of 6) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 6)).getD 0 ([], [])) = true ∧
    coverTK 2 ((leafBoxes (t2Of 6) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 6)).getD 0 ([], [])) (bTOf 6 0) 0 (TnOf 6 0) = true := by decide +kernel
theorem len3_6_0 : (leafBoxes (t3Of 6 0) (bTOf 6 0)).length = 2 := by decide +kernel
theorem len2_7 : (leafBoxes (t2Of 7) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 7)).length = 1 := by decide +kernel
theorem s1_7_0 : csOK (csOf 7 0) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 7) = true ∧ ((csOf 7 0).lookup 12).isNone = true ∧
    (csOf 7 0).all (fun e => decide (e.1 < 120)) = true ∧ sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 7) ((leafBoxes (t2Of 7) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 7)).getD 0 ([], [])) = true ∧
    coverTK 2 ((leafBoxes (t2Of 7) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 7)).getD 0 ([], [])) (bTOf 7 0) 0 (TnOf 7 0) = true := by decide +kernel
theorem len3_7_0 : (leafBoxes (t3Of 7 0) (bTOf 7 0)).length = 2 := by decide +kernel
theorem len2_8 : (leafBoxes (t2Of 8) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 8)).length = 1 := by decide +kernel
theorem s1_8_0 : csOK (csOf 8 0) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 8) = true ∧ ((csOf 8 0).lookup 12).isNone = true ∧
    (csOf 8 0).all (fun e => decide (e.1 < 120)) = true ∧ sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 8) ((leafBoxes (t2Of 8) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 8)).getD 0 ([], [])) = true ∧
    coverTK 2 ((leafBoxes (t2Of 8) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 8)).getD 0 ([], [])) (bTOf 8 0) 0 (TnOf 8 0) = true := by decide +kernel
theorem len3_8_0 : (leafBoxes (t3Of 8 0) (bTOf 8 0)).length = 2 := by decide +kernel
theorem len2_9 : (leafBoxes (t2Of 9) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 9)).length = 1 := by decide +kernel
theorem s1_9_0 : csOK (csOf 9 0) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 9) = true ∧ ((csOf 9 0).lookup 12).isNone = true ∧
    (csOf 9 0).all (fun e => decide (e.1 < 120)) = true ∧ sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 9) ((leafBoxes (t2Of 9) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 9)).getD 0 ([], [])) = true ∧
    coverTK 2 ((leafBoxes (t2Of 9) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 9)).getD 0 ([], [])) (bTOf 9 0) 0 (TnOf 9 0) = true := by decide +kernel
theorem len3_9_0 : (leafBoxes (t3Of 9 0) (bTOf 9 0)).length = 2 := by decide +kernel
theorem len2_10 : (leafBoxes (t2Of 10) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 10)).length = 1 := by decide +kernel
theorem s1_10_0 : csOK (csOf 10 0) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 10) = true ∧ ((csOf 10 0).lookup 12).isNone = true ∧
    (csOf 10 0).all (fun e => decide (e.1 < 120)) = true ∧ sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 10) ((leafBoxes (t2Of 10) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 10)).getD 0 ([], [])) = true ∧
    coverTK 2 ((leafBoxes (t2Of 10) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 10)).getD 0 ([], [])) (bTOf 10 0) 0 (TnOf 10 0) = true := by decide +kernel
theorem len3_10_0 : (leafBoxes (t3Of 10 0) (bTOf 10 0)).length = 2 := by decide +kernel
theorem len2_11 : (leafBoxes (t2Of 11) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 11)).length = 1 := by decide +kernel
theorem s1_11_0 : csOK (csOf 11 0) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 11) = true ∧ ((csOf 11 0).lookup 12).isNone = true ∧
    (csOf 11 0).all (fun e => decide (e.1 < 120)) = true ∧ sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 11) ((leafBoxes (t2Of 11) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 11)).getD 0 ([], [])) = true ∧
    coverTK 2 ((leafBoxes (t2Of 11) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 11)).getD 0 ([], [])) (bTOf 11 0) 0 (TnOf 11 0) = true := by decide +kernel
theorem len3_11_0 : (leafBoxes (t3Of 11 0) (bTOf 11 0)).length = 2 := by decide +kernel
theorem len2_12 : (leafBoxes (t2Of 12) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 12)).length = 1 := by decide +kernel
theorem s1_12_0 : csOK (csOf 12 0) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 12) = true ∧ ((csOf 12 0).lookup 12).isNone = true ∧
    (csOf 12 0).all (fun e => decide (e.1 < 120)) = true ∧ sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 12) ((leafBoxes (t2Of 12) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 12)).getD 0 ([], [])) = true ∧
    coverTK 2 ((leafBoxes (t2Of 12) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 12)).getD 0 ([], [])) (bTOf 12 0) 0 (TnOf 12 0) = true := by decide +kernel
theorem len3_12_0 : (leafBoxes (t3Of 12 0) (bTOf 12 0)).length = 2 := by decide +kernel
theorem len2_13 : (leafBoxes (t2Of 13) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 13)).length = 1 := by decide +kernel
theorem s1_13_0 : csOK (csOf 13 0) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 13) = true ∧ ((csOf 13 0).lookup 12).isNone = true ∧
    (csOf 13 0).all (fun e => decide (e.1 < 120)) = true ∧ sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 13) ((leafBoxes (t2Of 13) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 13)).getD 0 ([], [])) = true ∧
    coverTK 2 ((leafBoxes (t2Of 13) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 13)).getD 0 ([], [])) (bTOf 13 0) 0 (TnOf 13 0) = true := by decide +kernel
theorem len3_13_0 : (leafBoxes (t3Of 13 0) (bTOf 13 0)).length = 2 := by decide +kernel
theorem len2_14 : (leafBoxes (t2Of 14) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 14)).length = 1 := by decide +kernel
theorem s1_14_0 : csOK (csOf 14 0) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 14) = true ∧ ((csOf 14 0).lookup 12).isNone = true ∧
    (csOf 14 0).all (fun e => decide (e.1 < 120)) = true ∧ sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 14) ((leafBoxes (t2Of 14) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 14)).getD 0 ([], [])) = true ∧
    coverTK 2 ((leafBoxes (t2Of 14) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 14)).getD 0 ([], [])) (bTOf 14 0) 0 (TnOf 14 0) = true := by decide +kernel
theorem len3_14_0 : (leafBoxes (t3Of 14 0) (bTOf 14 0)).length = 2 := by decide +kernel
theorem len2_15 : (leafBoxes (t2Of 15) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 15)).length = 1 := by decide +kernel
theorem s1_15_0 : csOK (csOf 15 0) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 15) = true ∧ ((csOf 15 0).lookup 12).isNone = true ∧
    (csOf 15 0).all (fun e => decide (e.1 < 120)) = true ∧ sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 15) ((leafBoxes (t2Of 15) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 15)).getD 0 ([], [])) = true ∧
    coverTK 2 ((leafBoxes (t2Of 15) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 15)).getD 0 ([], [])) (bTOf 15 0) 0 (TnOf 15 0) = true := by decide +kernel
theorem len3_15_0 : (leafBoxes (t3Of 15 0) (bTOf 15 0)).length = 2 := by decide +kernel
theorem len2_16 : (leafBoxes (t2Of 16) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 16)).length = 1 := by decide +kernel
theorem s1_16_0 : csOK (csOf 16 0) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 16) = true ∧ ((csOf 16 0).lookup 12).isNone = true ∧
    (csOf 16 0).all (fun e => decide (e.1 < 120)) = true ∧ sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 16) ((leafBoxes (t2Of 16) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 16)).getD 0 ([], [])) = true ∧
    coverTK 2 ((leafBoxes (t2Of 16) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 16)).getD 0 ([], [])) (bTOf 16 0) 0 (TnOf 16 0) = true := by decide +kernel
theorem len3_16_0 : (leafBoxes (t3Of 16 0) (bTOf 16 0)).length = 2 := by decide +kernel
theorem len2_17 : (leafBoxes (t2Of 17) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 17)).length = 1 := by decide +kernel
theorem s1_17_0 : csOK (csOf 17 0) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 17) = true ∧ ((csOf 17 0).lookup 12).isNone = true ∧
    (csOf 17 0).all (fun e => decide (e.1 < 120)) = true ∧ sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 17) ((leafBoxes (t2Of 17) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 17)).getD 0 ([], [])) = true ∧
    coverTK 2 ((leafBoxes (t2Of 17) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 17)).getD 0 ([], [])) (bTOf 17 0) 0 (TnOf 17 0) = true := by decide +kernel
theorem len3_17_0 : (leafBoxes (t3Of 17 0) (bTOf 17 0)).length = 2 := by decide +kernel
theorem len2_18 : (leafBoxes (t2Of 18) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 18)).length = 1 := by decide +kernel
theorem s1_18_0 : csOK (csOf 18 0) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 18) = true ∧ ((csOf 18 0).lookup 12).isNone = true ∧
    (csOf 18 0).all (fun e => decide (e.1 < 120)) = true ∧ sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 18) ((leafBoxes (t2Of 18) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 18)).getD 0 ([], [])) = true ∧
    coverTK 2 ((leafBoxes (t2Of 18) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 18)).getD 0 ([], [])) (bTOf 18 0) 0 (TnOf 18 0) = true := by decide +kernel
theorem len3_18_0 : (leafBoxes (t3Of 18 0) (bTOf 18 0)).length = 2 := by decide +kernel
theorem len2_19 : (leafBoxes (t2Of 19) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 19)).length = 1 := by decide +kernel
theorem s1_19_0 : csOK (csOf 19 0) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 19) = true ∧ ((csOf 19 0).lookup 12).isNone = true ∧
    (csOf 19 0).all (fun e => decide (e.1 < 120)) = true ∧ sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 19) ((leafBoxes (t2Of 19) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 19)).getD 0 ([], [])) = true ∧
    coverTK 2 ((leafBoxes (t2Of 19) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 19)).getD 0 ([], [])) (bTOf 19 0) 0 (TnOf 19 0) = true := by decide +kernel
theorem len3_19_0 : (leafBoxes (t3Of 19 0) (bTOf 19 0)).length = 2 := by decide +kernel
theorem len2_20 : (leafBoxes (t2Of 20) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 20)).length = 1 := by decide +kernel
theorem s1_20_0 : csOK (csOf 20 0) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 20) = true ∧ ((csOf 20 0).lookup 12).isNone = true ∧
    (csOf 20 0).all (fun e => decide (e.1 < 120)) = true ∧ sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 20) ((leafBoxes (t2Of 20) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 20)).getD 0 ([], [])) = true ∧
    coverTK 2 ((leafBoxes (t2Of 20) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 20)).getD 0 ([], [])) (bTOf 20 0) 0 (TnOf 20 0) = true := by decide +kernel
theorem len3_20_0 : (leafBoxes (t3Of 20 0) (bTOf 20 0)).length = 2 := by decide +kernel
theorem len2_21 : (leafBoxes (t2Of 21) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 21)).length = 1 := by decide +kernel
theorem s1_21_0 : csOK (csOf 21 0) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 21) = true ∧ ((csOf 21 0).lookup 12).isNone = true ∧
    (csOf 21 0).all (fun e => decide (e.1 < 120)) = true ∧ sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 21) ((leafBoxes (t2Of 21) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 21)).getD 0 ([], [])) = true ∧
    coverTK 2 ((leafBoxes (t2Of 21) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 21)).getD 0 ([], [])) (bTOf 21 0) 0 (TnOf 21 0) = true := by decide +kernel
theorem len3_21_0 : (leafBoxes (t3Of 21 0) (bTOf 21 0)).length = 2 := by decide +kernel
theorem len2_22 : (leafBoxes (t2Of 22) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 22)).length = 1 := by decide +kernel
theorem s1_22_0 : csOK (csOf 22 0) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 22) = true ∧ ((csOf 22 0).lookup 12).isNone = true ∧
    (csOf 22 0).all (fun e => decide (e.1 < 120)) = true ∧ sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 22) ((leafBoxes (t2Of 22) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 22)).getD 0 ([], [])) = true ∧
    coverTK 2 ((leafBoxes (t2Of 22) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 22)).getD 0 ([], [])) (bTOf 22 0) 0 (TnOf 22 0) = true := by decide +kernel
theorem len3_22_0 : (leafBoxes (t3Of 22 0) (bTOf 22 0)).length = 2 := by decide +kernel
theorem len2_23 : (leafBoxes (t2Of 23) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 23)).length = 1 := by decide +kernel
theorem s1_23_0 : csOK (csOf 23 0) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 23) = true ∧ ((csOf 23 0).lookup 12).isNone = true ∧
    (csOf 23 0).all (fun e => decide (e.1 < 120)) = true ∧ sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 23) ((leafBoxes (t2Of 23) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 23)).getD 0 ([], [])) = true ∧
    coverTK 2 ((leafBoxes (t2Of 23) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 23)).getD 0 ([], [])) (bTOf 23 0) 0 (TnOf 23 0) = true := by decide +kernel
theorem len3_23_0 : (leafBoxes (t3Of 23 0) (bTOf 23 0)).length = 2 := by decide +kernel
theorem len2_24 : (leafBoxes (t2Of 24) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 24)).length = 1 := by decide +kernel
theorem s1_24_0 : csOK (csOf 24 0) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 24) = true ∧ ((csOf 24 0).lookup 12).isNone = true ∧
    (csOf 24 0).all (fun e => decide (e.1 < 120)) = true ∧ sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 24) ((leafBoxes (t2Of 24) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 24)).getD 0 ([], [])) = true ∧
    coverTK 2 ((leafBoxes (t2Of 24) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 24)).getD 0 ([], [])) (bTOf 24 0) 0 (TnOf 24 0) = true := by decide +kernel
theorem len3_24_0 : (leafBoxes (t3Of 24 0) (bTOf 24 0)).length = 2 := by decide +kernel
theorem len2_25 : (leafBoxes (t2Of 25) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 25)).length = 1 := by decide +kernel
theorem s1_25_0 : csOK (csOf 25 0) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 25) = true ∧ ((csOf 25 0).lookup 12).isNone = true ∧
    (csOf 25 0).all (fun e => decide (e.1 < 120)) = true ∧ sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 25) ((leafBoxes (t2Of 25) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 25)).getD 0 ([], [])) = true ∧
    coverTK 2 ((leafBoxes (t2Of 25) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 25)).getD 0 ([], [])) (bTOf 25 0) 0 (TnOf 25 0) = true := by decide +kernel
theorem len3_25_0 : (leafBoxes (t3Of 25 0) (bTOf 25 0)).length = 2 := by decide +kernel
theorem len2_26 : (leafBoxes (t2Of 26) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 26)).length = 1 := by decide +kernel
theorem s1_26_0 : csOK (csOf 26 0) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 26) = true ∧ ((csOf 26 0).lookup 12).isNone = true ∧
    (csOf 26 0).all (fun e => decide (e.1 < 120)) = true ∧ sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 26) ((leafBoxes (t2Of 26) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 26)).getD 0 ([], [])) = true ∧
    coverTK 2 ((leafBoxes (t2Of 26) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 26)).getD 0 ([], [])) (bTOf 26 0) 0 (TnOf 26 0) = true := by decide +kernel
theorem len3_26_0 : (leafBoxes (t3Of 26 0) (bTOf 26 0)).length = 2 := by decide +kernel
theorem len2_27 : (leafBoxes (t2Of 27) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 27)).length = 1 := by decide +kernel
theorem s1_27_0 : csOK (csOf 27 0) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 27) = true ∧ ((csOf 27 0).lookup 12).isNone = true ∧
    (csOf 27 0).all (fun e => decide (e.1 < 120)) = true ∧ sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 27) ((leafBoxes (t2Of 27) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 27)).getD 0 ([], [])) = true ∧
    coverTK 2 ((leafBoxes (t2Of 27) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 27)).getD 0 ([], [])) (bTOf 27 0) 0 (TnOf 27 0) = true := by decide +kernel
theorem len3_27_0 : (leafBoxes (t3Of 27 0) (bTOf 27 0)).length = 2 := by decide +kernel
theorem len2_28 : (leafBoxes (t2Of 28) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 28)).length = 1 := by decide +kernel
theorem s1_28_0 : csOK (csOf 28 0) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 28) = true ∧ ((csOf 28 0).lookup 12).isNone = true ∧
    (csOf 28 0).all (fun e => decide (e.1 < 120)) = true ∧ sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 28) ((leafBoxes (t2Of 28) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 28)).getD 0 ([], [])) = true ∧
    coverTK 2 ((leafBoxes (t2Of 28) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 28)).getD 0 ([], [])) (bTOf 28 0) 0 (TnOf 28 0) = true := by decide +kernel
theorem len3_28_0 : (leafBoxes (t3Of 28 0) (bTOf 28 0)).length = 2 := by decide +kernel
theorem len2_29 : (leafBoxes (t2Of 29) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 29)).length = 1 := by decide +kernel
theorem s1_29_0 : csOK (csOf 29 0) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 29) = true ∧ ((csOf 29 0).lookup 12).isNone = true ∧
    (csOf 29 0).all (fun e => decide (e.1 < 120)) = true ∧ sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 29) ((leafBoxes (t2Of 29) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 29)).getD 0 ([], [])) = true ∧
    coverTK 2 ((leafBoxes (t2Of 29) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 29)).getD 0 ([], [])) (bTOf 29 0) 0 (TnOf 29 0) = true := by decide +kernel
theorem len3_29_0 : (leafBoxes (t3Of 29 0) (bTOf 29 0)).length = 2 := by decide +kernel
theorem len2_30 : (leafBoxes (t2Of 30) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 30)).length = 1 := by decide +kernel
theorem s1_30_0 : csOK (csOf 30 0) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 30) = true ∧ ((csOf 30 0).lookup 12).isNone = true ∧
    (csOf 30 0).all (fun e => decide (e.1 < 120)) = true ∧ sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 30) ((leafBoxes (t2Of 30) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 30)).getD 0 ([], [])) = true ∧
    coverTK 2 ((leafBoxes (t2Of 30) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 30)).getD 0 ([], [])) (bTOf 30 0) 0 (TnOf 30 0) = true := by decide +kernel
theorem len3_30_0 : (leafBoxes (t3Of 30 0) (bTOf 30 0)).length = 2 := by decide +kernel
theorem len2_31 : (leafBoxes (t2Of 31) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 31)).length = 1 := by decide +kernel
theorem s1_31_0 : csOK (csOf 31 0) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) 31) = true ∧ ((csOf 31 0).lookup 12).isNone = true ∧
    (csOf 31 0).all (fun e => decide (e.1 < 120)) = true ∧ sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 31) ((leafBoxes (t2Of 31) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 31)).getD 0 ([], [])) = true ∧
    coverTK 2 ((leafBoxes (t2Of 31) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) 31)).getD 0 ([], [])) (bTOf 31 0) 0 (TnOf 31 0) = true := by decide +kernel
theorem len3_31_0 : (leafBoxes (t3Of 31 0) (bTOf 31 0)).length = 2 := by decide +kernel

theorem hok2 : ∀ i < 32, ∀ j < (leafBoxes (t2Of i) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) i)).length,
    csOK (csOf i j) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) i) = true ∧ ((csOf i j).lookup 12).isNone = true ∧
    (csOf i j).all (fun e => decide (e.1 < 120)) = true ∧
    sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) i) ((leafBoxes (t2Of i) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) i)).getD j ([], [])) = true ∧
    coverTK 2 ((leafBoxes (t2Of i) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) i)).getD j ([], [])) (bTOf i j) 0 (TnOf i j) = true ∧
    stage2A (hbOf ((leafBoxes (t2Of i) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) i)).getD j ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) i) (isRE (csOf i j)) (env2E 2 ((leafBoxes (t2Of i) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) i)).getD j ([], [])) (csOf i j)) 120 gS (midS i j) = true ∧
    (∀ c ∈ SL, ∀ pk ∈ partsF c,
      E1D.StageG.stage2A3 (hbOf ((leafBoxes (t2Of i) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) i)).getD j ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) i) (midS i j) (isRE (csOf i j)) (env2E 2 ((leafBoxes (t2Of i) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) i)).getD j ([], [])) (csOf i j))
        (120 + gS.length) (gL pk) (midL i j pk) = true) ∧
    ∀ k < (leafBoxes (t3Of i j) (bTOf i j)).length,
      sameK 2 ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) i) ((leafBoxes (t3Of i j) (bTOf i j)).getD k ([], [])) = true ∧
      sameK (2 + 1) ((leafBoxes (t2Of i) ((RBCLEBP.W.PB00200.U4V8.S1.b1Of) i)).getD j ([], []))
        ((leafBoxes (t3Of i j) (bTOf i j)).getD k ([], [])) = true ∧
      ∀ c ∈ SL, ∀ pk ∈ partsF c,
      stage2Bq (hbOf ((leafBoxes (t3Of i j) (bTOf i j)).getD k ([], []))) ((RBCLEBP.W.PB00200.U4V8.S1.outsOf) i) (midS i j ++ midL i j pk)
        (isRET (csOf i j)) (env2ET 2 ((leafBoxes (t3Of i j) (bTOf i j)).getD k ([], [])) (csOf i j))
        (120 + gS.length + (gL pk).length) (gB pk) (fsE pk) = true := by
  intro i hi
  interval_cases i
  · intro j hj
    rw [len2_0] at hj
    interval_cases j
    · obtain ⟨h1, h2, h3, h4, h5⟩ := s1_0_0
      refine ⟨h1, h2, h3, h4, h5, sS_0_0, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          rcases List.mem_cons.mp hpk with rfl | hpk
          · exact sL_0_0_56
          exact absurd hpk (by simp [partsF])
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          exact absurd hpk (by simp [partsF])
        exact absurd hc (by simp)
      · intro k hk
        rw [len3_0_0] at hk
        interval_cases k
        · refine ⟨(sk_0_0_0).1, (sk_0_0_0).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_0_0_0_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
        · refine ⟨(sk_0_0_1).1, (sk_0_0_1).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_0_0_1_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
  · intro j hj
    rw [len2_1] at hj
    interval_cases j
    · obtain ⟨h1, h2, h3, h4, h5⟩ := s1_1_0
      refine ⟨h1, h2, h3, h4, h5, sS_1_0, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          rcases List.mem_cons.mp hpk with rfl | hpk
          · exact sL_1_0_56
          exact absurd hpk (by simp [partsF])
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          exact absurd hpk (by simp [partsF])
        exact absurd hc (by simp)
      · intro k hk
        rw [len3_1_0] at hk
        interval_cases k
        · refine ⟨(sk_1_0_0).1, (sk_1_0_0).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_1_0_0_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
        · refine ⟨(sk_1_0_1).1, (sk_1_0_1).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_1_0_1_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
  · intro j hj
    rw [len2_2] at hj
    interval_cases j
    · obtain ⟨h1, h2, h3, h4, h5⟩ := s1_2_0
      refine ⟨h1, h2, h3, h4, h5, sS_2_0, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          rcases List.mem_cons.mp hpk with rfl | hpk
          · exact sL_2_0_56
          exact absurd hpk (by simp [partsF])
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          exact absurd hpk (by simp [partsF])
        exact absurd hc (by simp)
      · intro k hk
        rw [len3_2_0] at hk
        interval_cases k
        · refine ⟨(sk_2_0_0).1, (sk_2_0_0).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_2_0_0_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
        · refine ⟨(sk_2_0_1).1, (sk_2_0_1).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_2_0_1_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
  · intro j hj
    rw [len2_3] at hj
    interval_cases j
    · obtain ⟨h1, h2, h3, h4, h5⟩ := s1_3_0
      refine ⟨h1, h2, h3, h4, h5, sS_3_0, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          rcases List.mem_cons.mp hpk with rfl | hpk
          · exact sL_3_0_56
          exact absurd hpk (by simp [partsF])
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          exact absurd hpk (by simp [partsF])
        exact absurd hc (by simp)
      · intro k hk
        rw [len3_3_0] at hk
        interval_cases k
        · refine ⟨(sk_3_0_0).1, (sk_3_0_0).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_3_0_0_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
        · refine ⟨(sk_3_0_1).1, (sk_3_0_1).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_3_0_1_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
  · intro j hj
    rw [len2_4] at hj
    interval_cases j
    · obtain ⟨h1, h2, h3, h4, h5⟩ := s1_4_0
      refine ⟨h1, h2, h3, h4, h5, sS_4_0, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          rcases List.mem_cons.mp hpk with rfl | hpk
          · exact sL_4_0_56
          exact absurd hpk (by simp [partsF])
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          exact absurd hpk (by simp [partsF])
        exact absurd hc (by simp)
      · intro k hk
        rw [len3_4_0] at hk
        interval_cases k
        · refine ⟨(sk_4_0_0).1, (sk_4_0_0).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_4_0_0_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
        · refine ⟨(sk_4_0_1).1, (sk_4_0_1).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_4_0_1_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
  · intro j hj
    rw [len2_5] at hj
    interval_cases j
    · obtain ⟨h1, h2, h3, h4, h5⟩ := s1_5_0
      refine ⟨h1, h2, h3, h4, h5, sS_5_0, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          rcases List.mem_cons.mp hpk with rfl | hpk
          · exact sL_5_0_56
          exact absurd hpk (by simp [partsF])
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          exact absurd hpk (by simp [partsF])
        exact absurd hc (by simp)
      · intro k hk
        rw [len3_5_0] at hk
        interval_cases k
        · refine ⟨(sk_5_0_0).1, (sk_5_0_0).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_5_0_0_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
        · refine ⟨(sk_5_0_1).1, (sk_5_0_1).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_5_0_1_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
  · intro j hj
    rw [len2_6] at hj
    interval_cases j
    · obtain ⟨h1, h2, h3, h4, h5⟩ := s1_6_0
      refine ⟨h1, h2, h3, h4, h5, sS_6_0, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          rcases List.mem_cons.mp hpk with rfl | hpk
          · exact sL_6_0_56
          exact absurd hpk (by simp [partsF])
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          exact absurd hpk (by simp [partsF])
        exact absurd hc (by simp)
      · intro k hk
        rw [len3_6_0] at hk
        interval_cases k
        · refine ⟨(sk_6_0_0).1, (sk_6_0_0).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_6_0_0_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
        · refine ⟨(sk_6_0_1).1, (sk_6_0_1).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_6_0_1_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
  · intro j hj
    rw [len2_7] at hj
    interval_cases j
    · obtain ⟨h1, h2, h3, h4, h5⟩ := s1_7_0
      refine ⟨h1, h2, h3, h4, h5, sS_7_0, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          rcases List.mem_cons.mp hpk with rfl | hpk
          · exact sL_7_0_56
          exact absurd hpk (by simp [partsF])
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          exact absurd hpk (by simp [partsF])
        exact absurd hc (by simp)
      · intro k hk
        rw [len3_7_0] at hk
        interval_cases k
        · refine ⟨(sk_7_0_0).1, (sk_7_0_0).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_7_0_0_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
        · refine ⟨(sk_7_0_1).1, (sk_7_0_1).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_7_0_1_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
  · intro j hj
    rw [len2_8] at hj
    interval_cases j
    · obtain ⟨h1, h2, h3, h4, h5⟩ := s1_8_0
      refine ⟨h1, h2, h3, h4, h5, sS_8_0, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          rcases List.mem_cons.mp hpk with rfl | hpk
          · exact sL_8_0_56
          exact absurd hpk (by simp [partsF])
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          exact absurd hpk (by simp [partsF])
        exact absurd hc (by simp)
      · intro k hk
        rw [len3_8_0] at hk
        interval_cases k
        · refine ⟨(sk_8_0_0).1, (sk_8_0_0).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_8_0_0_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
        · refine ⟨(sk_8_0_1).1, (sk_8_0_1).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_8_0_1_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
  · intro j hj
    rw [len2_9] at hj
    interval_cases j
    · obtain ⟨h1, h2, h3, h4, h5⟩ := s1_9_0
      refine ⟨h1, h2, h3, h4, h5, sS_9_0, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          rcases List.mem_cons.mp hpk with rfl | hpk
          · exact sL_9_0_56
          exact absurd hpk (by simp [partsF])
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          exact absurd hpk (by simp [partsF])
        exact absurd hc (by simp)
      · intro k hk
        rw [len3_9_0] at hk
        interval_cases k
        · refine ⟨(sk_9_0_0).1, (sk_9_0_0).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_9_0_0_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
        · refine ⟨(sk_9_0_1).1, (sk_9_0_1).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_9_0_1_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
  · intro j hj
    rw [len2_10] at hj
    interval_cases j
    · obtain ⟨h1, h2, h3, h4, h5⟩ := s1_10_0
      refine ⟨h1, h2, h3, h4, h5, sS_10_0, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          rcases List.mem_cons.mp hpk with rfl | hpk
          · exact sL_10_0_56
          exact absurd hpk (by simp [partsF])
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          exact absurd hpk (by simp [partsF])
        exact absurd hc (by simp)
      · intro k hk
        rw [len3_10_0] at hk
        interval_cases k
        · refine ⟨(sk_10_0_0).1, (sk_10_0_0).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_10_0_0_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
        · refine ⟨(sk_10_0_1).1, (sk_10_0_1).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_10_0_1_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
  · intro j hj
    rw [len2_11] at hj
    interval_cases j
    · obtain ⟨h1, h2, h3, h4, h5⟩ := s1_11_0
      refine ⟨h1, h2, h3, h4, h5, sS_11_0, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          rcases List.mem_cons.mp hpk with rfl | hpk
          · exact sL_11_0_56
          exact absurd hpk (by simp [partsF])
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          exact absurd hpk (by simp [partsF])
        exact absurd hc (by simp)
      · intro k hk
        rw [len3_11_0] at hk
        interval_cases k
        · refine ⟨(sk_11_0_0).1, (sk_11_0_0).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_11_0_0_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
        · refine ⟨(sk_11_0_1).1, (sk_11_0_1).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_11_0_1_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
  · intro j hj
    rw [len2_12] at hj
    interval_cases j
    · obtain ⟨h1, h2, h3, h4, h5⟩ := s1_12_0
      refine ⟨h1, h2, h3, h4, h5, sS_12_0, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          rcases List.mem_cons.mp hpk with rfl | hpk
          · exact sL_12_0_56
          exact absurd hpk (by simp [partsF])
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          exact absurd hpk (by simp [partsF])
        exact absurd hc (by simp)
      · intro k hk
        rw [len3_12_0] at hk
        interval_cases k
        · refine ⟨(sk_12_0_0).1, (sk_12_0_0).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_12_0_0_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
        · refine ⟨(sk_12_0_1).1, (sk_12_0_1).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_12_0_1_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
  · intro j hj
    rw [len2_13] at hj
    interval_cases j
    · obtain ⟨h1, h2, h3, h4, h5⟩ := s1_13_0
      refine ⟨h1, h2, h3, h4, h5, sS_13_0, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          rcases List.mem_cons.mp hpk with rfl | hpk
          · exact sL_13_0_56
          exact absurd hpk (by simp [partsF])
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          exact absurd hpk (by simp [partsF])
        exact absurd hc (by simp)
      · intro k hk
        rw [len3_13_0] at hk
        interval_cases k
        · refine ⟨(sk_13_0_0).1, (sk_13_0_0).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_13_0_0_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
        · refine ⟨(sk_13_0_1).1, (sk_13_0_1).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_13_0_1_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
  · intro j hj
    rw [len2_14] at hj
    interval_cases j
    · obtain ⟨h1, h2, h3, h4, h5⟩ := s1_14_0
      refine ⟨h1, h2, h3, h4, h5, sS_14_0, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          rcases List.mem_cons.mp hpk with rfl | hpk
          · exact sL_14_0_56
          exact absurd hpk (by simp [partsF])
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          exact absurd hpk (by simp [partsF])
        exact absurd hc (by simp)
      · intro k hk
        rw [len3_14_0] at hk
        interval_cases k
        · refine ⟨(sk_14_0_0).1, (sk_14_0_0).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_14_0_0_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
        · refine ⟨(sk_14_0_1).1, (sk_14_0_1).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_14_0_1_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
  · intro j hj
    rw [len2_15] at hj
    interval_cases j
    · obtain ⟨h1, h2, h3, h4, h5⟩ := s1_15_0
      refine ⟨h1, h2, h3, h4, h5, sS_15_0, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          rcases List.mem_cons.mp hpk with rfl | hpk
          · exact sL_15_0_56
          exact absurd hpk (by simp [partsF])
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          exact absurd hpk (by simp [partsF])
        exact absurd hc (by simp)
      · intro k hk
        rw [len3_15_0] at hk
        interval_cases k
        · refine ⟨(sk_15_0_0).1, (sk_15_0_0).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_15_0_0_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
        · refine ⟨(sk_15_0_1).1, (sk_15_0_1).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_15_0_1_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
  · intro j hj
    rw [len2_16] at hj
    interval_cases j
    · obtain ⟨h1, h2, h3, h4, h5⟩ := s1_16_0
      refine ⟨h1, h2, h3, h4, h5, sS_16_0, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          rcases List.mem_cons.mp hpk with rfl | hpk
          · exact sL_16_0_56
          exact absurd hpk (by simp [partsF])
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          exact absurd hpk (by simp [partsF])
        exact absurd hc (by simp)
      · intro k hk
        rw [len3_16_0] at hk
        interval_cases k
        · refine ⟨(sk_16_0_0).1, (sk_16_0_0).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_16_0_0_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
        · refine ⟨(sk_16_0_1).1, (sk_16_0_1).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_16_0_1_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
  · intro j hj
    rw [len2_17] at hj
    interval_cases j
    · obtain ⟨h1, h2, h3, h4, h5⟩ := s1_17_0
      refine ⟨h1, h2, h3, h4, h5, sS_17_0, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          rcases List.mem_cons.mp hpk with rfl | hpk
          · exact sL_17_0_56
          exact absurd hpk (by simp [partsF])
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          exact absurd hpk (by simp [partsF])
        exact absurd hc (by simp)
      · intro k hk
        rw [len3_17_0] at hk
        interval_cases k
        · refine ⟨(sk_17_0_0).1, (sk_17_0_0).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_17_0_0_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
        · refine ⟨(sk_17_0_1).1, (sk_17_0_1).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_17_0_1_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
  · intro j hj
    rw [len2_18] at hj
    interval_cases j
    · obtain ⟨h1, h2, h3, h4, h5⟩ := s1_18_0
      refine ⟨h1, h2, h3, h4, h5, sS_18_0, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          rcases List.mem_cons.mp hpk with rfl | hpk
          · exact sL_18_0_56
          exact absurd hpk (by simp [partsF])
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          exact absurd hpk (by simp [partsF])
        exact absurd hc (by simp)
      · intro k hk
        rw [len3_18_0] at hk
        interval_cases k
        · refine ⟨(sk_18_0_0).1, (sk_18_0_0).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_18_0_0_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
        · refine ⟨(sk_18_0_1).1, (sk_18_0_1).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_18_0_1_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
  · intro j hj
    rw [len2_19] at hj
    interval_cases j
    · obtain ⟨h1, h2, h3, h4, h5⟩ := s1_19_0
      refine ⟨h1, h2, h3, h4, h5, sS_19_0, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          rcases List.mem_cons.mp hpk with rfl | hpk
          · exact sL_19_0_56
          exact absurd hpk (by simp [partsF])
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          exact absurd hpk (by simp [partsF])
        exact absurd hc (by simp)
      · intro k hk
        rw [len3_19_0] at hk
        interval_cases k
        · refine ⟨(sk_19_0_0).1, (sk_19_0_0).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_19_0_0_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
        · refine ⟨(sk_19_0_1).1, (sk_19_0_1).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_19_0_1_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
  · intro j hj
    rw [len2_20] at hj
    interval_cases j
    · obtain ⟨h1, h2, h3, h4, h5⟩ := s1_20_0
      refine ⟨h1, h2, h3, h4, h5, sS_20_0, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          rcases List.mem_cons.mp hpk with rfl | hpk
          · exact sL_20_0_56
          exact absurd hpk (by simp [partsF])
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          exact absurd hpk (by simp [partsF])
        exact absurd hc (by simp)
      · intro k hk
        rw [len3_20_0] at hk
        interval_cases k
        · refine ⟨(sk_20_0_0).1, (sk_20_0_0).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_20_0_0_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
        · refine ⟨(sk_20_0_1).1, (sk_20_0_1).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_20_0_1_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
  · intro j hj
    rw [len2_21] at hj
    interval_cases j
    · obtain ⟨h1, h2, h3, h4, h5⟩ := s1_21_0
      refine ⟨h1, h2, h3, h4, h5, sS_21_0, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          rcases List.mem_cons.mp hpk with rfl | hpk
          · exact sL_21_0_56
          exact absurd hpk (by simp [partsF])
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          exact absurd hpk (by simp [partsF])
        exact absurd hc (by simp)
      · intro k hk
        rw [len3_21_0] at hk
        interval_cases k
        · refine ⟨(sk_21_0_0).1, (sk_21_0_0).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_21_0_0_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
        · refine ⟨(sk_21_0_1).1, (sk_21_0_1).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_21_0_1_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
  · intro j hj
    rw [len2_22] at hj
    interval_cases j
    · obtain ⟨h1, h2, h3, h4, h5⟩ := s1_22_0
      refine ⟨h1, h2, h3, h4, h5, sS_22_0, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          rcases List.mem_cons.mp hpk with rfl | hpk
          · exact sL_22_0_56
          exact absurd hpk (by simp [partsF])
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          exact absurd hpk (by simp [partsF])
        exact absurd hc (by simp)
      · intro k hk
        rw [len3_22_0] at hk
        interval_cases k
        · refine ⟨(sk_22_0_0).1, (sk_22_0_0).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_22_0_0_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
        · refine ⟨(sk_22_0_1).1, (sk_22_0_1).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_22_0_1_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
  · intro j hj
    rw [len2_23] at hj
    interval_cases j
    · obtain ⟨h1, h2, h3, h4, h5⟩ := s1_23_0
      refine ⟨h1, h2, h3, h4, h5, sS_23_0, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          rcases List.mem_cons.mp hpk with rfl | hpk
          · exact sL_23_0_56
          exact absurd hpk (by simp [partsF])
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          exact absurd hpk (by simp [partsF])
        exact absurd hc (by simp)
      · intro k hk
        rw [len3_23_0] at hk
        interval_cases k
        · refine ⟨(sk_23_0_0).1, (sk_23_0_0).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_23_0_0_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
        · refine ⟨(sk_23_0_1).1, (sk_23_0_1).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_23_0_1_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
  · intro j hj
    rw [len2_24] at hj
    interval_cases j
    · obtain ⟨h1, h2, h3, h4, h5⟩ := s1_24_0
      refine ⟨h1, h2, h3, h4, h5, sS_24_0, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          rcases List.mem_cons.mp hpk with rfl | hpk
          · exact sL_24_0_56
          exact absurd hpk (by simp [partsF])
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          exact absurd hpk (by simp [partsF])
        exact absurd hc (by simp)
      · intro k hk
        rw [len3_24_0] at hk
        interval_cases k
        · refine ⟨(sk_24_0_0).1, (sk_24_0_0).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_24_0_0_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
        · refine ⟨(sk_24_0_1).1, (sk_24_0_1).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_24_0_1_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
  · intro j hj
    rw [len2_25] at hj
    interval_cases j
    · obtain ⟨h1, h2, h3, h4, h5⟩ := s1_25_0
      refine ⟨h1, h2, h3, h4, h5, sS_25_0, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          rcases List.mem_cons.mp hpk with rfl | hpk
          · exact sL_25_0_56
          exact absurd hpk (by simp [partsF])
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          exact absurd hpk (by simp [partsF])
        exact absurd hc (by simp)
      · intro k hk
        rw [len3_25_0] at hk
        interval_cases k
        · refine ⟨(sk_25_0_0).1, (sk_25_0_0).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_25_0_0_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
        · refine ⟨(sk_25_0_1).1, (sk_25_0_1).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_25_0_1_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
  · intro j hj
    rw [len2_26] at hj
    interval_cases j
    · obtain ⟨h1, h2, h3, h4, h5⟩ := s1_26_0
      refine ⟨h1, h2, h3, h4, h5, sS_26_0, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          rcases List.mem_cons.mp hpk with rfl | hpk
          · exact sL_26_0_56
          exact absurd hpk (by simp [partsF])
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          exact absurd hpk (by simp [partsF])
        exact absurd hc (by simp)
      · intro k hk
        rw [len3_26_0] at hk
        interval_cases k
        · refine ⟨(sk_26_0_0).1, (sk_26_0_0).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_26_0_0_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
        · refine ⟨(sk_26_0_1).1, (sk_26_0_1).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_26_0_1_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
  · intro j hj
    rw [len2_27] at hj
    interval_cases j
    · obtain ⟨h1, h2, h3, h4, h5⟩ := s1_27_0
      refine ⟨h1, h2, h3, h4, h5, sS_27_0, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          rcases List.mem_cons.mp hpk with rfl | hpk
          · exact sL_27_0_56
          exact absurd hpk (by simp [partsF])
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          exact absurd hpk (by simp [partsF])
        exact absurd hc (by simp)
      · intro k hk
        rw [len3_27_0] at hk
        interval_cases k
        · refine ⟨(sk_27_0_0).1, (sk_27_0_0).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_27_0_0_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
        · refine ⟨(sk_27_0_1).1, (sk_27_0_1).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_27_0_1_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
  · intro j hj
    rw [len2_28] at hj
    interval_cases j
    · obtain ⟨h1, h2, h3, h4, h5⟩ := s1_28_0
      refine ⟨h1, h2, h3, h4, h5, sS_28_0, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          rcases List.mem_cons.mp hpk with rfl | hpk
          · exact sL_28_0_56
          exact absurd hpk (by simp [partsF])
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          exact absurd hpk (by simp [partsF])
        exact absurd hc (by simp)
      · intro k hk
        rw [len3_28_0] at hk
        interval_cases k
        · refine ⟨(sk_28_0_0).1, (sk_28_0_0).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_28_0_0_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
        · refine ⟨(sk_28_0_1).1, (sk_28_0_1).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_28_0_1_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
  · intro j hj
    rw [len2_29] at hj
    interval_cases j
    · obtain ⟨h1, h2, h3, h4, h5⟩ := s1_29_0
      refine ⟨h1, h2, h3, h4, h5, sS_29_0, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          rcases List.mem_cons.mp hpk with rfl | hpk
          · exact sL_29_0_56
          exact absurd hpk (by simp [partsF])
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          exact absurd hpk (by simp [partsF])
        exact absurd hc (by simp)
      · intro k hk
        rw [len3_29_0] at hk
        interval_cases k
        · refine ⟨(sk_29_0_0).1, (sk_29_0_0).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_29_0_0_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
        · refine ⟨(sk_29_0_1).1, (sk_29_0_1).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_29_0_1_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
  · intro j hj
    rw [len2_30] at hj
    interval_cases j
    · obtain ⟨h1, h2, h3, h4, h5⟩ := s1_30_0
      refine ⟨h1, h2, h3, h4, h5, sS_30_0, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          rcases List.mem_cons.mp hpk with rfl | hpk
          · exact sL_30_0_56
          exact absurd hpk (by simp [partsF])
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          exact absurd hpk (by simp [partsF])
        exact absurd hc (by simp)
      · intro k hk
        rw [len3_30_0] at hk
        interval_cases k
        · refine ⟨(sk_30_0_0).1, (sk_30_0_0).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_30_0_0_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
        · refine ⟨(sk_30_0_1).1, (sk_30_0_1).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_30_0_1_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
  · intro j hj
    rw [len2_31] at hj
    interval_cases j
    · obtain ⟨h1, h2, h3, h4, h5⟩ := s1_31_0
      refine ⟨h1, h2, h3, h4, h5, sS_31_0, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          rcases List.mem_cons.mp hpk with rfl | hpk
          · exact sL_31_0_56
          exact absurd hpk (by simp [partsF])
        rcases List.mem_cons.mp hc with rfl | hc
        · intro pk hpk
          exact absurd hpk (by simp [partsF])
        exact absurd hc (by simp)
      · intro k hk
        rw [len3_31_0] at hk
        interval_cases k
        · refine ⟨(sk_31_0_0).1, (sk_31_0_0).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_31_0_0_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)
        · refine ⟨(sk_31_0_1).1, (sk_31_0_1).2, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            rcases List.mem_cons.mp hpk with rfl | hpk
            · exact sb_31_0_1_56
            exact absurd hpk (by simp [partsF])
          rcases List.mem_cons.mp hc with rfl | hc
          · intro pk hpk
            exact absurd hpk (by simp [partsF])
          exact absurd hc (by simp)

end RBCLEBP.W.PB00200.U4V8.EB

#print axioms RBCLEBP.W.PB00200.U4V8.EB.hok2
