import TCorner1.LBColUnion.GC0aH14
import TCorner1.LBColUnion.GC0aK

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 40000000
set_option Elab.async false

/-! # TCorner1.LBColUnion.GC0aQ14: per-tile facts of tiles 448..479 (closed per-tile decides, hchk via List.all, ranges by interval_cases; mixCurve1 py/lbcol_part_v2.py for tCorner1, 2026-12-14; member GC0a, boxW ['3/8', '9/20', '0', '3/32', '-1/4', '0']). -/

namespace TCorner1.LBColUnion.GC0aQ14

open Set NKTube NKTube.DC NKTube.DC10 GBC127A1.TH3 GBC127A1.TP Smale6AllMasses.Class127Dziobek
open HA1.GK HA1.GK.TM2 L8B.F1.Iv C147LB.HBMap C147LB.HBT2 STB2L.LBCol.T2

open TCorner1.LBColUnion.GC0aB TCorner1.LBColUnion.GC0aH14 TCorner1.LBColUnion.GC0aK

theorem hbl448 : ∀ t : Fin 3, (tilesC (⟨448, by decide⟩ : Fin 1422)).D.pc t - (tilesC (⟨448, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨448, by decide⟩ : Fin 1422)).lo t ∧ (tilesC (⟨448, by decide⟩ : Fin 1422)).D.pc t + (tilesC (⟨448, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨448, by decide⟩ : Fin 1422)).hi t := by decide +kernel
theorem hin448 : (boxes (⟨448, by decide⟩ : Fin 1422)).sub (bR (bblk (⟨448, by decide⟩ : Fin 1422))) = true := by decide +kernel
theorem hmem448 : (⟨448, by decide⟩ : Fin 1422) ∈ bmem (bblk (⟨448, by decide⟩ : Fin 1422)) := by decide +kernel
theorem hchk448 : ∀ J' ∈ badj (bblk (⟨448, by decide⟩ : Fin 1422)), ∀ k ∈ bmem J', (⟨448, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨448, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨448, by decide⟩ : Fin 1422) ∨ (hop (⟨448, by decide⟩ : Fin 1422) k ∈ nbr (⟨448, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨448, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨448, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨448, by decide⟩ : Fin 1422) k)) = true) := by
  have h : (badj (bblk (⟨448, by decide⟩ : Fin 1422))).all (fun J' => (bmem J').all (fun k => decide ((⟨448, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨448, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨448, by decide⟩ : Fin 1422) ∨ (hop (⟨448, by decide⟩ : Fin 1422) k ∈ nbr (⟨448, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨448, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨448, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨448, by decide⟩ : Fin 1422) k)) = true)))) = true := by decide +kernel
  intro J' hJ' k hk
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h J' hJ') k hk)
theorem hok448 : kindColP.OK true false (tilesColP (⟨448, by decide⟩ : Fin nColP)) :=
  And.intro (CTubeOK.ofHoldC cert448 chk448 TCorner1.LBColLeaf.C0P57.D7_kill TCorner1.LBColLeaf.C0P57.D7_killW) (by decide +kernel)
theorem hbl449 : ∀ t : Fin 3, (tilesC (⟨449, by decide⟩ : Fin 1422)).D.pc t - (tilesC (⟨449, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨449, by decide⟩ : Fin 1422)).lo t ∧ (tilesC (⟨449, by decide⟩ : Fin 1422)).D.pc t + (tilesC (⟨449, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨449, by decide⟩ : Fin 1422)).hi t := by decide +kernel
theorem hin449 : (boxes (⟨449, by decide⟩ : Fin 1422)).sub (bR (bblk (⟨449, by decide⟩ : Fin 1422))) = true := by decide +kernel
theorem hmem449 : (⟨449, by decide⟩ : Fin 1422) ∈ bmem (bblk (⟨449, by decide⟩ : Fin 1422)) := by decide +kernel
theorem hchk449 : ∀ J' ∈ badj (bblk (⟨449, by decide⟩ : Fin 1422)), ∀ k ∈ bmem J', (⟨449, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨449, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨449, by decide⟩ : Fin 1422) ∨ (hop (⟨449, by decide⟩ : Fin 1422) k ∈ nbr (⟨449, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨449, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨449, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨449, by decide⟩ : Fin 1422) k)) = true) := by
  have h : (badj (bblk (⟨449, by decide⟩ : Fin 1422))).all (fun J' => (bmem J').all (fun k => decide ((⟨449, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨449, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨449, by decide⟩ : Fin 1422) ∨ (hop (⟨449, by decide⟩ : Fin 1422) k ∈ nbr (⟨449, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨449, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨449, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨449, by decide⟩ : Fin 1422) k)) = true)))) = true := by decide +kernel
  intro J' hJ' k hk
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h J' hJ') k hk)
theorem hok449 : kindColP.OK true false (tilesColP (⟨449, by decide⟩ : Fin nColP)) :=
  And.intro (CTubeOK.ofHoldC cert449 chk449 TCorner1.LBColLeaf.C0P58.D0_kill TCorner1.LBColLeaf.C0P58.D0_killW) (by decide +kernel)
theorem hbl450 : ∀ t : Fin 3, (tilesC (⟨450, by decide⟩ : Fin 1422)).D.pc t - (tilesC (⟨450, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨450, by decide⟩ : Fin 1422)).lo t ∧ (tilesC (⟨450, by decide⟩ : Fin 1422)).D.pc t + (tilesC (⟨450, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨450, by decide⟩ : Fin 1422)).hi t := by decide +kernel
theorem hin450 : (boxes (⟨450, by decide⟩ : Fin 1422)).sub (bR (bblk (⟨450, by decide⟩ : Fin 1422))) = true := by decide +kernel
theorem hmem450 : (⟨450, by decide⟩ : Fin 1422) ∈ bmem (bblk (⟨450, by decide⟩ : Fin 1422)) := by decide +kernel
theorem hchk450 : ∀ J' ∈ badj (bblk (⟨450, by decide⟩ : Fin 1422)), ∀ k ∈ bmem J', (⟨450, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨450, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨450, by decide⟩ : Fin 1422) ∨ (hop (⟨450, by decide⟩ : Fin 1422) k ∈ nbr (⟨450, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨450, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨450, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨450, by decide⟩ : Fin 1422) k)) = true) := by
  have h : (badj (bblk (⟨450, by decide⟩ : Fin 1422))).all (fun J' => (bmem J').all (fun k => decide ((⟨450, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨450, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨450, by decide⟩ : Fin 1422) ∨ (hop (⟨450, by decide⟩ : Fin 1422) k ∈ nbr (⟨450, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨450, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨450, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨450, by decide⟩ : Fin 1422) k)) = true)))) = true := by decide +kernel
  intro J' hJ' k hk
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h J' hJ') k hk)
theorem hok450 : kindColP.OK true false (tilesColP (⟨450, by decide⟩ : Fin nColP)) :=
  And.intro (CTubeOK.ofHoldC cert450 chk450 TCorner1.LBColLeaf.C0P58.D1_kill TCorner1.LBColLeaf.C0P58.D1_killW) (by decide +kernel)
theorem hbl451 : ∀ t : Fin 3, (tilesC (⟨451, by decide⟩ : Fin 1422)).D.pc t - (tilesC (⟨451, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨451, by decide⟩ : Fin 1422)).lo t ∧ (tilesC (⟨451, by decide⟩ : Fin 1422)).D.pc t + (tilesC (⟨451, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨451, by decide⟩ : Fin 1422)).hi t := by decide +kernel
theorem hin451 : (boxes (⟨451, by decide⟩ : Fin 1422)).sub (bR (bblk (⟨451, by decide⟩ : Fin 1422))) = true := by decide +kernel
theorem hmem451 : (⟨451, by decide⟩ : Fin 1422) ∈ bmem (bblk (⟨451, by decide⟩ : Fin 1422)) := by decide +kernel
theorem hchk451 : ∀ J' ∈ badj (bblk (⟨451, by decide⟩ : Fin 1422)), ∀ k ∈ bmem J', (⟨451, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨451, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨451, by decide⟩ : Fin 1422) ∨ (hop (⟨451, by decide⟩ : Fin 1422) k ∈ nbr (⟨451, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨451, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨451, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨451, by decide⟩ : Fin 1422) k)) = true) := by
  have h : (badj (bblk (⟨451, by decide⟩ : Fin 1422))).all (fun J' => (bmem J').all (fun k => decide ((⟨451, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨451, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨451, by decide⟩ : Fin 1422) ∨ (hop (⟨451, by decide⟩ : Fin 1422) k ∈ nbr (⟨451, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨451, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨451, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨451, by decide⟩ : Fin 1422) k)) = true)))) = true := by decide +kernel
  intro J' hJ' k hk
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h J' hJ') k hk)
theorem hok451 : kindColP.OK true false (tilesColP (⟨451, by decide⟩ : Fin nColP)) :=
  And.intro (CTubeOK.ofHoldC cert451 chk451 TCorner1.LBColLeaf.C0P58.D2_kill TCorner1.LBColLeaf.C0P58.D2_killW) (by decide +kernel)
theorem hbl452 : ∀ t : Fin 3, (tilesC (⟨452, by decide⟩ : Fin 1422)).D.pc t - (tilesC (⟨452, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨452, by decide⟩ : Fin 1422)).lo t ∧ (tilesC (⟨452, by decide⟩ : Fin 1422)).D.pc t + (tilesC (⟨452, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨452, by decide⟩ : Fin 1422)).hi t := by decide +kernel
theorem hin452 : (boxes (⟨452, by decide⟩ : Fin 1422)).sub (bR (bblk (⟨452, by decide⟩ : Fin 1422))) = true := by decide +kernel
theorem hmem452 : (⟨452, by decide⟩ : Fin 1422) ∈ bmem (bblk (⟨452, by decide⟩ : Fin 1422)) := by decide +kernel
theorem hchk452 : ∀ J' ∈ badj (bblk (⟨452, by decide⟩ : Fin 1422)), ∀ k ∈ bmem J', (⟨452, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨452, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨452, by decide⟩ : Fin 1422) ∨ (hop (⟨452, by decide⟩ : Fin 1422) k ∈ nbr (⟨452, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨452, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨452, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨452, by decide⟩ : Fin 1422) k)) = true) := by
  have h : (badj (bblk (⟨452, by decide⟩ : Fin 1422))).all (fun J' => (bmem J').all (fun k => decide ((⟨452, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨452, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨452, by decide⟩ : Fin 1422) ∨ (hop (⟨452, by decide⟩ : Fin 1422) k ∈ nbr (⟨452, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨452, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨452, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨452, by decide⟩ : Fin 1422) k)) = true)))) = true := by decide +kernel
  intro J' hJ' k hk
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h J' hJ') k hk)
theorem hok452 : kindColP.OK true false (tilesColP (⟨452, by decide⟩ : Fin nColP)) :=
  And.intro (CTubeOK.ofHoldC cert452 chk452 TCorner1.LBColLeaf.C0P58.D3_kill TCorner1.LBColLeaf.C0P58.D3_killW) (by decide +kernel)
theorem hbl453 : ∀ t : Fin 3, (tilesC (⟨453, by decide⟩ : Fin 1422)).D.pc t - (tilesC (⟨453, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨453, by decide⟩ : Fin 1422)).lo t ∧ (tilesC (⟨453, by decide⟩ : Fin 1422)).D.pc t + (tilesC (⟨453, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨453, by decide⟩ : Fin 1422)).hi t := by decide +kernel
theorem hin453 : (boxes (⟨453, by decide⟩ : Fin 1422)).sub (bR (bblk (⟨453, by decide⟩ : Fin 1422))) = true := by decide +kernel
theorem hmem453 : (⟨453, by decide⟩ : Fin 1422) ∈ bmem (bblk (⟨453, by decide⟩ : Fin 1422)) := by decide +kernel
theorem hchk453 : ∀ J' ∈ badj (bblk (⟨453, by decide⟩ : Fin 1422)), ∀ k ∈ bmem J', (⟨453, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨453, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨453, by decide⟩ : Fin 1422) ∨ (hop (⟨453, by decide⟩ : Fin 1422) k ∈ nbr (⟨453, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨453, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨453, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨453, by decide⟩ : Fin 1422) k)) = true) := by
  have h : (badj (bblk (⟨453, by decide⟩ : Fin 1422))).all (fun J' => (bmem J').all (fun k => decide ((⟨453, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨453, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨453, by decide⟩ : Fin 1422) ∨ (hop (⟨453, by decide⟩ : Fin 1422) k ∈ nbr (⟨453, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨453, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨453, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨453, by decide⟩ : Fin 1422) k)) = true)))) = true := by decide +kernel
  intro J' hJ' k hk
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h J' hJ') k hk)
theorem hok453 : kindColP.OK true false (tilesColP (⟨453, by decide⟩ : Fin nColP)) :=
  And.intro (CTubeOK.ofHoldC cert453 chk453 TCorner1.LBColLeaf.C0P58.D4_kill TCorner1.LBColLeaf.C0P58.D4_killW) (by decide +kernel)
theorem hbl454 : ∀ t : Fin 3, (tilesC (⟨454, by decide⟩ : Fin 1422)).D.pc t - (tilesC (⟨454, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨454, by decide⟩ : Fin 1422)).lo t ∧ (tilesC (⟨454, by decide⟩ : Fin 1422)).D.pc t + (tilesC (⟨454, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨454, by decide⟩ : Fin 1422)).hi t := by decide +kernel
theorem hin454 : (boxes (⟨454, by decide⟩ : Fin 1422)).sub (bR (bblk (⟨454, by decide⟩ : Fin 1422))) = true := by decide +kernel
theorem hmem454 : (⟨454, by decide⟩ : Fin 1422) ∈ bmem (bblk (⟨454, by decide⟩ : Fin 1422)) := by decide +kernel
theorem hchk454 : ∀ J' ∈ badj (bblk (⟨454, by decide⟩ : Fin 1422)), ∀ k ∈ bmem J', (⟨454, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨454, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨454, by decide⟩ : Fin 1422) ∨ (hop (⟨454, by decide⟩ : Fin 1422) k ∈ nbr (⟨454, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨454, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨454, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨454, by decide⟩ : Fin 1422) k)) = true) := by
  have h : (badj (bblk (⟨454, by decide⟩ : Fin 1422))).all (fun J' => (bmem J').all (fun k => decide ((⟨454, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨454, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨454, by decide⟩ : Fin 1422) ∨ (hop (⟨454, by decide⟩ : Fin 1422) k ∈ nbr (⟨454, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨454, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨454, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨454, by decide⟩ : Fin 1422) k)) = true)))) = true := by decide +kernel
  intro J' hJ' k hk
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h J' hJ') k hk)
theorem hok454 : kindColP.OK true false (tilesColP (⟨454, by decide⟩ : Fin nColP)) :=
  And.intro (CTubeOK.ofHoldC cert454 chk454 TCorner1.LBColLeaf.C0P58.D5_kill TCorner1.LBColLeaf.C0P58.D5_killW) (by decide +kernel)
theorem hbl455 : ∀ t : Fin 3, (tilesC (⟨455, by decide⟩ : Fin 1422)).D.pc t - (tilesC (⟨455, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨455, by decide⟩ : Fin 1422)).lo t ∧ (tilesC (⟨455, by decide⟩ : Fin 1422)).D.pc t + (tilesC (⟨455, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨455, by decide⟩ : Fin 1422)).hi t := by decide +kernel
theorem hin455 : (boxes (⟨455, by decide⟩ : Fin 1422)).sub (bR (bblk (⟨455, by decide⟩ : Fin 1422))) = true := by decide +kernel
theorem hmem455 : (⟨455, by decide⟩ : Fin 1422) ∈ bmem (bblk (⟨455, by decide⟩ : Fin 1422)) := by decide +kernel
theorem hchk455 : ∀ J' ∈ badj (bblk (⟨455, by decide⟩ : Fin 1422)), ∀ k ∈ bmem J', (⟨455, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨455, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨455, by decide⟩ : Fin 1422) ∨ (hop (⟨455, by decide⟩ : Fin 1422) k ∈ nbr (⟨455, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨455, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨455, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨455, by decide⟩ : Fin 1422) k)) = true) := by
  have h : (badj (bblk (⟨455, by decide⟩ : Fin 1422))).all (fun J' => (bmem J').all (fun k => decide ((⟨455, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨455, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨455, by decide⟩ : Fin 1422) ∨ (hop (⟨455, by decide⟩ : Fin 1422) k ∈ nbr (⟨455, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨455, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨455, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨455, by decide⟩ : Fin 1422) k)) = true)))) = true := by decide +kernel
  intro J' hJ' k hk
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h J' hJ') k hk)
theorem hok455 : kindColP.OK true false (tilesColP (⟨455, by decide⟩ : Fin nColP)) :=
  And.intro (CTubeOK.ofHoldC cert455 chk455 TCorner1.LBColLeaf.C0P58.D6_kill TCorner1.LBColLeaf.C0P58.D6_killW) (by decide +kernel)
theorem hbl456 : ∀ t : Fin 3, (tilesC (⟨456, by decide⟩ : Fin 1422)).D.pc t - (tilesC (⟨456, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨456, by decide⟩ : Fin 1422)).lo t ∧ (tilesC (⟨456, by decide⟩ : Fin 1422)).D.pc t + (tilesC (⟨456, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨456, by decide⟩ : Fin 1422)).hi t := by decide +kernel
theorem hin456 : (boxes (⟨456, by decide⟩ : Fin 1422)).sub (bR (bblk (⟨456, by decide⟩ : Fin 1422))) = true := by decide +kernel
theorem hmem456 : (⟨456, by decide⟩ : Fin 1422) ∈ bmem (bblk (⟨456, by decide⟩ : Fin 1422)) := by decide +kernel
theorem hchk456 : ∀ J' ∈ badj (bblk (⟨456, by decide⟩ : Fin 1422)), ∀ k ∈ bmem J', (⟨456, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨456, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨456, by decide⟩ : Fin 1422) ∨ (hop (⟨456, by decide⟩ : Fin 1422) k ∈ nbr (⟨456, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨456, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨456, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨456, by decide⟩ : Fin 1422) k)) = true) := by
  have h : (badj (bblk (⟨456, by decide⟩ : Fin 1422))).all (fun J' => (bmem J').all (fun k => decide ((⟨456, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨456, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨456, by decide⟩ : Fin 1422) ∨ (hop (⟨456, by decide⟩ : Fin 1422) k ∈ nbr (⟨456, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨456, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨456, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨456, by decide⟩ : Fin 1422) k)) = true)))) = true := by decide +kernel
  intro J' hJ' k hk
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h J' hJ') k hk)
theorem hok456 : kindColP.OK true false (tilesColP (⟨456, by decide⟩ : Fin nColP)) :=
  And.intro (CTubeOK.ofHoldC cert456 chk456 TCorner1.LBColLeaf.C0P58.D7_kill TCorner1.LBColLeaf.C0P58.D7_killW) (by decide +kernel)
theorem hbl457 : ∀ t : Fin 3, (tilesC (⟨457, by decide⟩ : Fin 1422)).D.pc t - (tilesC (⟨457, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨457, by decide⟩ : Fin 1422)).lo t ∧ (tilesC (⟨457, by decide⟩ : Fin 1422)).D.pc t + (tilesC (⟨457, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨457, by decide⟩ : Fin 1422)).hi t := by decide +kernel
theorem hin457 : (boxes (⟨457, by decide⟩ : Fin 1422)).sub (bR (bblk (⟨457, by decide⟩ : Fin 1422))) = true := by decide +kernel
theorem hmem457 : (⟨457, by decide⟩ : Fin 1422) ∈ bmem (bblk (⟨457, by decide⟩ : Fin 1422)) := by decide +kernel
theorem hchk457 : ∀ J' ∈ badj (bblk (⟨457, by decide⟩ : Fin 1422)), ∀ k ∈ bmem J', (⟨457, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨457, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨457, by decide⟩ : Fin 1422) ∨ (hop (⟨457, by decide⟩ : Fin 1422) k ∈ nbr (⟨457, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨457, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨457, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨457, by decide⟩ : Fin 1422) k)) = true) := by
  have h : (badj (bblk (⟨457, by decide⟩ : Fin 1422))).all (fun J' => (bmem J').all (fun k => decide ((⟨457, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨457, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨457, by decide⟩ : Fin 1422) ∨ (hop (⟨457, by decide⟩ : Fin 1422) k ∈ nbr (⟨457, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨457, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨457, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨457, by decide⟩ : Fin 1422) k)) = true)))) = true := by decide +kernel
  intro J' hJ' k hk
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h J' hJ') k hk)
theorem hok457 : kindColP.OK true false (tilesColP (⟨457, by decide⟩ : Fin nColP)) :=
  And.intro (CTubeOK.ofHoldC cert457 chk457 TCorner1.LBColLeaf.C0P59.D0_kill TCorner1.LBColLeaf.C0P59.D0_killW) (by decide +kernel)
theorem hbl458 : ∀ t : Fin 3, (tilesC (⟨458, by decide⟩ : Fin 1422)).D.pc t - (tilesC (⟨458, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨458, by decide⟩ : Fin 1422)).lo t ∧ (tilesC (⟨458, by decide⟩ : Fin 1422)).D.pc t + (tilesC (⟨458, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨458, by decide⟩ : Fin 1422)).hi t := by decide +kernel
theorem hin458 : (boxes (⟨458, by decide⟩ : Fin 1422)).sub (bR (bblk (⟨458, by decide⟩ : Fin 1422))) = true := by decide +kernel
theorem hmem458 : (⟨458, by decide⟩ : Fin 1422) ∈ bmem (bblk (⟨458, by decide⟩ : Fin 1422)) := by decide +kernel
theorem hchk458 : ∀ J' ∈ badj (bblk (⟨458, by decide⟩ : Fin 1422)), ∀ k ∈ bmem J', (⟨458, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨458, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨458, by decide⟩ : Fin 1422) ∨ (hop (⟨458, by decide⟩ : Fin 1422) k ∈ nbr (⟨458, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨458, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨458, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨458, by decide⟩ : Fin 1422) k)) = true) := by
  have h : (badj (bblk (⟨458, by decide⟩ : Fin 1422))).all (fun J' => (bmem J').all (fun k => decide ((⟨458, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨458, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨458, by decide⟩ : Fin 1422) ∨ (hop (⟨458, by decide⟩ : Fin 1422) k ∈ nbr (⟨458, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨458, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨458, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨458, by decide⟩ : Fin 1422) k)) = true)))) = true := by decide +kernel
  intro J' hJ' k hk
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h J' hJ') k hk)
theorem hok458 : kindColP.OK true false (tilesColP (⟨458, by decide⟩ : Fin nColP)) :=
  And.intro (CTubeOK.ofHoldC cert458 chk458 TCorner1.LBColLeaf.C0P59.D1_kill TCorner1.LBColLeaf.C0P59.D1_killW) (by decide +kernel)
theorem hbl459 : ∀ t : Fin 3, (tilesC (⟨459, by decide⟩ : Fin 1422)).D.pc t - (tilesC (⟨459, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨459, by decide⟩ : Fin 1422)).lo t ∧ (tilesC (⟨459, by decide⟩ : Fin 1422)).D.pc t + (tilesC (⟨459, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨459, by decide⟩ : Fin 1422)).hi t := by decide +kernel
theorem hin459 : (boxes (⟨459, by decide⟩ : Fin 1422)).sub (bR (bblk (⟨459, by decide⟩ : Fin 1422))) = true := by decide +kernel
theorem hmem459 : (⟨459, by decide⟩ : Fin 1422) ∈ bmem (bblk (⟨459, by decide⟩ : Fin 1422)) := by decide +kernel
theorem hchk459 : ∀ J' ∈ badj (bblk (⟨459, by decide⟩ : Fin 1422)), ∀ k ∈ bmem J', (⟨459, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨459, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨459, by decide⟩ : Fin 1422) ∨ (hop (⟨459, by decide⟩ : Fin 1422) k ∈ nbr (⟨459, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨459, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨459, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨459, by decide⟩ : Fin 1422) k)) = true) := by
  have h : (badj (bblk (⟨459, by decide⟩ : Fin 1422))).all (fun J' => (bmem J').all (fun k => decide ((⟨459, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨459, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨459, by decide⟩ : Fin 1422) ∨ (hop (⟨459, by decide⟩ : Fin 1422) k ∈ nbr (⟨459, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨459, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨459, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨459, by decide⟩ : Fin 1422) k)) = true)))) = true := by decide +kernel
  intro J' hJ' k hk
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h J' hJ') k hk)
theorem hok459 : kindColP.OK true false (tilesColP (⟨459, by decide⟩ : Fin nColP)) :=
  And.intro (CTubeOK.ofHoldC cert459 chk459 TCorner1.LBColLeaf.C0P59.D2_kill TCorner1.LBColLeaf.C0P59.D2_killW) (by decide +kernel)
theorem hbl460 : ∀ t : Fin 3, (tilesC (⟨460, by decide⟩ : Fin 1422)).D.pc t - (tilesC (⟨460, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨460, by decide⟩ : Fin 1422)).lo t ∧ (tilesC (⟨460, by decide⟩ : Fin 1422)).D.pc t + (tilesC (⟨460, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨460, by decide⟩ : Fin 1422)).hi t := by decide +kernel
theorem hin460 : (boxes (⟨460, by decide⟩ : Fin 1422)).sub (bR (bblk (⟨460, by decide⟩ : Fin 1422))) = true := by decide +kernel
theorem hmem460 : (⟨460, by decide⟩ : Fin 1422) ∈ bmem (bblk (⟨460, by decide⟩ : Fin 1422)) := by decide +kernel
theorem hchk460 : ∀ J' ∈ badj (bblk (⟨460, by decide⟩ : Fin 1422)), ∀ k ∈ bmem J', (⟨460, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨460, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨460, by decide⟩ : Fin 1422) ∨ (hop (⟨460, by decide⟩ : Fin 1422) k ∈ nbr (⟨460, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨460, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨460, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨460, by decide⟩ : Fin 1422) k)) = true) := by
  have h : (badj (bblk (⟨460, by decide⟩ : Fin 1422))).all (fun J' => (bmem J').all (fun k => decide ((⟨460, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨460, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨460, by decide⟩ : Fin 1422) ∨ (hop (⟨460, by decide⟩ : Fin 1422) k ∈ nbr (⟨460, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨460, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨460, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨460, by decide⟩ : Fin 1422) k)) = true)))) = true := by decide +kernel
  intro J' hJ' k hk
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h J' hJ') k hk)
theorem hok460 : kindColP.OK true false (tilesColP (⟨460, by decide⟩ : Fin nColP)) :=
  And.intro (CTubeOK.ofHoldC cert460 chk460 TCorner1.LBColLeaf.C0P59.D3_kill TCorner1.LBColLeaf.C0P59.D3_killW) (by decide +kernel)
theorem hbl461 : ∀ t : Fin 3, (tilesC (⟨461, by decide⟩ : Fin 1422)).D.pc t - (tilesC (⟨461, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨461, by decide⟩ : Fin 1422)).lo t ∧ (tilesC (⟨461, by decide⟩ : Fin 1422)).D.pc t + (tilesC (⟨461, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨461, by decide⟩ : Fin 1422)).hi t := by decide +kernel
theorem hin461 : (boxes (⟨461, by decide⟩ : Fin 1422)).sub (bR (bblk (⟨461, by decide⟩ : Fin 1422))) = true := by decide +kernel
theorem hmem461 : (⟨461, by decide⟩ : Fin 1422) ∈ bmem (bblk (⟨461, by decide⟩ : Fin 1422)) := by decide +kernel
theorem hchk461 : ∀ J' ∈ badj (bblk (⟨461, by decide⟩ : Fin 1422)), ∀ k ∈ bmem J', (⟨461, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨461, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨461, by decide⟩ : Fin 1422) ∨ (hop (⟨461, by decide⟩ : Fin 1422) k ∈ nbr (⟨461, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨461, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨461, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨461, by decide⟩ : Fin 1422) k)) = true) := by
  have h : (badj (bblk (⟨461, by decide⟩ : Fin 1422))).all (fun J' => (bmem J').all (fun k => decide ((⟨461, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨461, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨461, by decide⟩ : Fin 1422) ∨ (hop (⟨461, by decide⟩ : Fin 1422) k ∈ nbr (⟨461, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨461, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨461, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨461, by decide⟩ : Fin 1422) k)) = true)))) = true := by decide +kernel
  intro J' hJ' k hk
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h J' hJ') k hk)
theorem hok461 : kindColP.OK true false (tilesColP (⟨461, by decide⟩ : Fin nColP)) :=
  And.intro (CTubeOK.ofHoldC cert461 chk461 TCorner1.LBColLeaf.C0P59.D4_kill TCorner1.LBColLeaf.C0P59.D4_killW) (by decide +kernel)
theorem hbl462 : ∀ t : Fin 3, (tilesC (⟨462, by decide⟩ : Fin 1422)).D.pc t - (tilesC (⟨462, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨462, by decide⟩ : Fin 1422)).lo t ∧ (tilesC (⟨462, by decide⟩ : Fin 1422)).D.pc t + (tilesC (⟨462, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨462, by decide⟩ : Fin 1422)).hi t := by decide +kernel
theorem hin462 : (boxes (⟨462, by decide⟩ : Fin 1422)).sub (bR (bblk (⟨462, by decide⟩ : Fin 1422))) = true := by decide +kernel
theorem hmem462 : (⟨462, by decide⟩ : Fin 1422) ∈ bmem (bblk (⟨462, by decide⟩ : Fin 1422)) := by decide +kernel
theorem hchk462 : ∀ J' ∈ badj (bblk (⟨462, by decide⟩ : Fin 1422)), ∀ k ∈ bmem J', (⟨462, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨462, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨462, by decide⟩ : Fin 1422) ∨ (hop (⟨462, by decide⟩ : Fin 1422) k ∈ nbr (⟨462, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨462, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨462, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨462, by decide⟩ : Fin 1422) k)) = true) := by
  have h : (badj (bblk (⟨462, by decide⟩ : Fin 1422))).all (fun J' => (bmem J').all (fun k => decide ((⟨462, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨462, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨462, by decide⟩ : Fin 1422) ∨ (hop (⟨462, by decide⟩ : Fin 1422) k ∈ nbr (⟨462, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨462, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨462, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨462, by decide⟩ : Fin 1422) k)) = true)))) = true := by decide +kernel
  intro J' hJ' k hk
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h J' hJ') k hk)
theorem hok462 : kindColP.OK true false (tilesColP (⟨462, by decide⟩ : Fin nColP)) :=
  And.intro (CTubeOK.ofHoldC cert462 chk462 TCorner1.LBColLeaf.C0P59.D5_kill TCorner1.LBColLeaf.C0P59.D5_killW) (by decide +kernel)
theorem hbl463 : ∀ t : Fin 3, (tilesC (⟨463, by decide⟩ : Fin 1422)).D.pc t - (tilesC (⟨463, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨463, by decide⟩ : Fin 1422)).lo t ∧ (tilesC (⟨463, by decide⟩ : Fin 1422)).D.pc t + (tilesC (⟨463, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨463, by decide⟩ : Fin 1422)).hi t := by decide +kernel
theorem hin463 : (boxes (⟨463, by decide⟩ : Fin 1422)).sub (bR (bblk (⟨463, by decide⟩ : Fin 1422))) = true := by decide +kernel
theorem hmem463 : (⟨463, by decide⟩ : Fin 1422) ∈ bmem (bblk (⟨463, by decide⟩ : Fin 1422)) := by decide +kernel
theorem hchk463 : ∀ J' ∈ badj (bblk (⟨463, by decide⟩ : Fin 1422)), ∀ k ∈ bmem J', (⟨463, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨463, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨463, by decide⟩ : Fin 1422) ∨ (hop (⟨463, by decide⟩ : Fin 1422) k ∈ nbr (⟨463, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨463, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨463, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨463, by decide⟩ : Fin 1422) k)) = true) := by
  have h : (badj (bblk (⟨463, by decide⟩ : Fin 1422))).all (fun J' => (bmem J').all (fun k => decide ((⟨463, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨463, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨463, by decide⟩ : Fin 1422) ∨ (hop (⟨463, by decide⟩ : Fin 1422) k ∈ nbr (⟨463, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨463, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨463, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨463, by decide⟩ : Fin 1422) k)) = true)))) = true := by decide +kernel
  intro J' hJ' k hk
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h J' hJ') k hk)
theorem hok463 : kindColP.OK true false (tilesColP (⟨463, by decide⟩ : Fin nColP)) :=
  And.intro (CTubeOK.ofHoldC cert463 chk463 TCorner1.LBColLeaf.C0P59.D6_kill TCorner1.LBColLeaf.C0P59.D6_killW) (by decide +kernel)
theorem hbl464 : ∀ t : Fin 3, (tilesC (⟨464, by decide⟩ : Fin 1422)).D.pc t - (tilesC (⟨464, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨464, by decide⟩ : Fin 1422)).lo t ∧ (tilesC (⟨464, by decide⟩ : Fin 1422)).D.pc t + (tilesC (⟨464, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨464, by decide⟩ : Fin 1422)).hi t := by decide +kernel
theorem hin464 : (boxes (⟨464, by decide⟩ : Fin 1422)).sub (bR (bblk (⟨464, by decide⟩ : Fin 1422))) = true := by decide +kernel
theorem hmem464 : (⟨464, by decide⟩ : Fin 1422) ∈ bmem (bblk (⟨464, by decide⟩ : Fin 1422)) := by decide +kernel
theorem hchk464 : ∀ J' ∈ badj (bblk (⟨464, by decide⟩ : Fin 1422)), ∀ k ∈ bmem J', (⟨464, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨464, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨464, by decide⟩ : Fin 1422) ∨ (hop (⟨464, by decide⟩ : Fin 1422) k ∈ nbr (⟨464, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨464, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨464, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨464, by decide⟩ : Fin 1422) k)) = true) := by
  have h : (badj (bblk (⟨464, by decide⟩ : Fin 1422))).all (fun J' => (bmem J').all (fun k => decide ((⟨464, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨464, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨464, by decide⟩ : Fin 1422) ∨ (hop (⟨464, by decide⟩ : Fin 1422) k ∈ nbr (⟨464, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨464, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨464, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨464, by decide⟩ : Fin 1422) k)) = true)))) = true := by decide +kernel
  intro J' hJ' k hk
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h J' hJ') k hk)
theorem hok464 : kindColP.OK true false (tilesColP (⟨464, by decide⟩ : Fin nColP)) :=
  And.intro (CTubeOK.ofHoldC cert464 chk464 TCorner1.LBColLeaf.C0P59.D7_kill TCorner1.LBColLeaf.C0P59.D7_killW) (by decide +kernel)
theorem hbl465 : ∀ t : Fin 3, (tilesC (⟨465, by decide⟩ : Fin 1422)).D.pc t - (tilesC (⟨465, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨465, by decide⟩ : Fin 1422)).lo t ∧ (tilesC (⟨465, by decide⟩ : Fin 1422)).D.pc t + (tilesC (⟨465, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨465, by decide⟩ : Fin 1422)).hi t := by decide +kernel
theorem hin465 : (boxes (⟨465, by decide⟩ : Fin 1422)).sub (bR (bblk (⟨465, by decide⟩ : Fin 1422))) = true := by decide +kernel
theorem hmem465 : (⟨465, by decide⟩ : Fin 1422) ∈ bmem (bblk (⟨465, by decide⟩ : Fin 1422)) := by decide +kernel
theorem hchk465 : ∀ J' ∈ badj (bblk (⟨465, by decide⟩ : Fin 1422)), ∀ k ∈ bmem J', (⟨465, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨465, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨465, by decide⟩ : Fin 1422) ∨ (hop (⟨465, by decide⟩ : Fin 1422) k ∈ nbr (⟨465, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨465, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨465, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨465, by decide⟩ : Fin 1422) k)) = true) := by
  have h : (badj (bblk (⟨465, by decide⟩ : Fin 1422))).all (fun J' => (bmem J').all (fun k => decide ((⟨465, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨465, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨465, by decide⟩ : Fin 1422) ∨ (hop (⟨465, by decide⟩ : Fin 1422) k ∈ nbr (⟨465, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨465, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨465, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨465, by decide⟩ : Fin 1422) k)) = true)))) = true := by decide +kernel
  intro J' hJ' k hk
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h J' hJ') k hk)
theorem hok465 : kindColP.OK true false (tilesColP (⟨465, by decide⟩ : Fin nColP)) :=
  And.intro (CTubeOK.ofHoldC cert465 chk465 TCorner1.LBColLeaf.C0P60.D0_kill TCorner1.LBColLeaf.C0P60.D0_killW) (by decide +kernel)
theorem hbl466 : ∀ t : Fin 3, (tilesC (⟨466, by decide⟩ : Fin 1422)).D.pc t - (tilesC (⟨466, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨466, by decide⟩ : Fin 1422)).lo t ∧ (tilesC (⟨466, by decide⟩ : Fin 1422)).D.pc t + (tilesC (⟨466, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨466, by decide⟩ : Fin 1422)).hi t := by decide +kernel
theorem hin466 : (boxes (⟨466, by decide⟩ : Fin 1422)).sub (bR (bblk (⟨466, by decide⟩ : Fin 1422))) = true := by decide +kernel
theorem hmem466 : (⟨466, by decide⟩ : Fin 1422) ∈ bmem (bblk (⟨466, by decide⟩ : Fin 1422)) := by decide +kernel
theorem hchk466 : ∀ J' ∈ badj (bblk (⟨466, by decide⟩ : Fin 1422)), ∀ k ∈ bmem J', (⟨466, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨466, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨466, by decide⟩ : Fin 1422) ∨ (hop (⟨466, by decide⟩ : Fin 1422) k ∈ nbr (⟨466, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨466, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨466, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨466, by decide⟩ : Fin 1422) k)) = true) := by
  have h : (badj (bblk (⟨466, by decide⟩ : Fin 1422))).all (fun J' => (bmem J').all (fun k => decide ((⟨466, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨466, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨466, by decide⟩ : Fin 1422) ∨ (hop (⟨466, by decide⟩ : Fin 1422) k ∈ nbr (⟨466, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨466, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨466, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨466, by decide⟩ : Fin 1422) k)) = true)))) = true := by decide +kernel
  intro J' hJ' k hk
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h J' hJ') k hk)
theorem hok466 : kindColP.OK true false (tilesColP (⟨466, by decide⟩ : Fin nColP)) :=
  And.intro (CTubeOK.ofHoldC cert466 chk466 TCorner1.LBColLeaf.C0P60.D1_kill TCorner1.LBColLeaf.C0P60.D1_killW) (by decide +kernel)
theorem hbl467 : ∀ t : Fin 3, (tilesC (⟨467, by decide⟩ : Fin 1422)).D.pc t - (tilesC (⟨467, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨467, by decide⟩ : Fin 1422)).lo t ∧ (tilesC (⟨467, by decide⟩ : Fin 1422)).D.pc t + (tilesC (⟨467, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨467, by decide⟩ : Fin 1422)).hi t := by decide +kernel
theorem hin467 : (boxes (⟨467, by decide⟩ : Fin 1422)).sub (bR (bblk (⟨467, by decide⟩ : Fin 1422))) = true := by decide +kernel
theorem hmem467 : (⟨467, by decide⟩ : Fin 1422) ∈ bmem (bblk (⟨467, by decide⟩ : Fin 1422)) := by decide +kernel
theorem hchk467 : ∀ J' ∈ badj (bblk (⟨467, by decide⟩ : Fin 1422)), ∀ k ∈ bmem J', (⟨467, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨467, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨467, by decide⟩ : Fin 1422) ∨ (hop (⟨467, by decide⟩ : Fin 1422) k ∈ nbr (⟨467, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨467, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨467, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨467, by decide⟩ : Fin 1422) k)) = true) := by
  have h : (badj (bblk (⟨467, by decide⟩ : Fin 1422))).all (fun J' => (bmem J').all (fun k => decide ((⟨467, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨467, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨467, by decide⟩ : Fin 1422) ∨ (hop (⟨467, by decide⟩ : Fin 1422) k ∈ nbr (⟨467, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨467, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨467, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨467, by decide⟩ : Fin 1422) k)) = true)))) = true := by decide +kernel
  intro J' hJ' k hk
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h J' hJ') k hk)
theorem hok467 : kindColP.OK true false (tilesColP (⟨467, by decide⟩ : Fin nColP)) :=
  And.intro (CTubeOK.ofHoldC cert467 chk467 TCorner1.LBColLeaf.C0P60.D2_kill TCorner1.LBColLeaf.C0P60.D2_killW) (by decide +kernel)
theorem hbl468 : ∀ t : Fin 3, (tilesC (⟨468, by decide⟩ : Fin 1422)).D.pc t - (tilesC (⟨468, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨468, by decide⟩ : Fin 1422)).lo t ∧ (tilesC (⟨468, by decide⟩ : Fin 1422)).D.pc t + (tilesC (⟨468, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨468, by decide⟩ : Fin 1422)).hi t := by decide +kernel
theorem hin468 : (boxes (⟨468, by decide⟩ : Fin 1422)).sub (bR (bblk (⟨468, by decide⟩ : Fin 1422))) = true := by decide +kernel
theorem hmem468 : (⟨468, by decide⟩ : Fin 1422) ∈ bmem (bblk (⟨468, by decide⟩ : Fin 1422)) := by decide +kernel
theorem hchk468 : ∀ J' ∈ badj (bblk (⟨468, by decide⟩ : Fin 1422)), ∀ k ∈ bmem J', (⟨468, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨468, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨468, by decide⟩ : Fin 1422) ∨ (hop (⟨468, by decide⟩ : Fin 1422) k ∈ nbr (⟨468, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨468, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨468, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨468, by decide⟩ : Fin 1422) k)) = true) := by
  have h : (badj (bblk (⟨468, by decide⟩ : Fin 1422))).all (fun J' => (bmem J').all (fun k => decide ((⟨468, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨468, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨468, by decide⟩ : Fin 1422) ∨ (hop (⟨468, by decide⟩ : Fin 1422) k ∈ nbr (⟨468, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨468, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨468, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨468, by decide⟩ : Fin 1422) k)) = true)))) = true := by decide +kernel
  intro J' hJ' k hk
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h J' hJ') k hk)
theorem hok468 : kindColP.OK true false (tilesColP (⟨468, by decide⟩ : Fin nColP)) :=
  And.intro (CTubeOK.ofHoldC cert468 chk468 TCorner1.LBColLeaf.C0P60.D3_kill TCorner1.LBColLeaf.C0P60.D3_killW) (by decide +kernel)
theorem hbl469 : ∀ t : Fin 3, (tilesC (⟨469, by decide⟩ : Fin 1422)).D.pc t - (tilesC (⟨469, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨469, by decide⟩ : Fin 1422)).lo t ∧ (tilesC (⟨469, by decide⟩ : Fin 1422)).D.pc t + (tilesC (⟨469, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨469, by decide⟩ : Fin 1422)).hi t := by decide +kernel
theorem hin469 : (boxes (⟨469, by decide⟩ : Fin 1422)).sub (bR (bblk (⟨469, by decide⟩ : Fin 1422))) = true := by decide +kernel
theorem hmem469 : (⟨469, by decide⟩ : Fin 1422) ∈ bmem (bblk (⟨469, by decide⟩ : Fin 1422)) := by decide +kernel
theorem hchk469 : ∀ J' ∈ badj (bblk (⟨469, by decide⟩ : Fin 1422)), ∀ k ∈ bmem J', (⟨469, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨469, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨469, by decide⟩ : Fin 1422) ∨ (hop (⟨469, by decide⟩ : Fin 1422) k ∈ nbr (⟨469, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨469, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨469, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨469, by decide⟩ : Fin 1422) k)) = true) := by
  have h : (badj (bblk (⟨469, by decide⟩ : Fin 1422))).all (fun J' => (bmem J').all (fun k => decide ((⟨469, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨469, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨469, by decide⟩ : Fin 1422) ∨ (hop (⟨469, by decide⟩ : Fin 1422) k ∈ nbr (⟨469, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨469, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨469, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨469, by decide⟩ : Fin 1422) k)) = true)))) = true := by decide +kernel
  intro J' hJ' k hk
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h J' hJ') k hk)
theorem hok469 : kindColP.OK true false (tilesColP (⟨469, by decide⟩ : Fin nColP)) :=
  And.intro (CTubeOK.ofHoldC cert469 chk469 TCorner1.LBColLeaf.C0P60.D4_kill TCorner1.LBColLeaf.C0P60.D4_killW) (by decide +kernel)
theorem hbl470 : ∀ t : Fin 3, (tilesC (⟨470, by decide⟩ : Fin 1422)).D.pc t - (tilesC (⟨470, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨470, by decide⟩ : Fin 1422)).lo t ∧ (tilesC (⟨470, by decide⟩ : Fin 1422)).D.pc t + (tilesC (⟨470, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨470, by decide⟩ : Fin 1422)).hi t := by decide +kernel
theorem hin470 : (boxes (⟨470, by decide⟩ : Fin 1422)).sub (bR (bblk (⟨470, by decide⟩ : Fin 1422))) = true := by decide +kernel
theorem hmem470 : (⟨470, by decide⟩ : Fin 1422) ∈ bmem (bblk (⟨470, by decide⟩ : Fin 1422)) := by decide +kernel
theorem hchk470 : ∀ J' ∈ badj (bblk (⟨470, by decide⟩ : Fin 1422)), ∀ k ∈ bmem J', (⟨470, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨470, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨470, by decide⟩ : Fin 1422) ∨ (hop (⟨470, by decide⟩ : Fin 1422) k ∈ nbr (⟨470, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨470, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨470, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨470, by decide⟩ : Fin 1422) k)) = true) := by
  have h : (badj (bblk (⟨470, by decide⟩ : Fin 1422))).all (fun J' => (bmem J').all (fun k => decide ((⟨470, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨470, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨470, by decide⟩ : Fin 1422) ∨ (hop (⟨470, by decide⟩ : Fin 1422) k ∈ nbr (⟨470, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨470, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨470, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨470, by decide⟩ : Fin 1422) k)) = true)))) = true := by decide +kernel
  intro J' hJ' k hk
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h J' hJ') k hk)
theorem hok470 : kindColP.OK true false (tilesColP (⟨470, by decide⟩ : Fin nColP)) :=
  And.intro (CTubeOK.ofHoldC cert470 chk470 TCorner1.LBColLeaf.C0P60.D5_kill TCorner1.LBColLeaf.C0P60.D5_killW) (by decide +kernel)
theorem hbl471 : ∀ t : Fin 3, (tilesC (⟨471, by decide⟩ : Fin 1422)).D.pc t - (tilesC (⟨471, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨471, by decide⟩ : Fin 1422)).lo t ∧ (tilesC (⟨471, by decide⟩ : Fin 1422)).D.pc t + (tilesC (⟨471, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨471, by decide⟩ : Fin 1422)).hi t := by decide +kernel
theorem hin471 : (boxes (⟨471, by decide⟩ : Fin 1422)).sub (bR (bblk (⟨471, by decide⟩ : Fin 1422))) = true := by decide +kernel
theorem hmem471 : (⟨471, by decide⟩ : Fin 1422) ∈ bmem (bblk (⟨471, by decide⟩ : Fin 1422)) := by decide +kernel
theorem hchk471 : ∀ J' ∈ badj (bblk (⟨471, by decide⟩ : Fin 1422)), ∀ k ∈ bmem J', (⟨471, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨471, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨471, by decide⟩ : Fin 1422) ∨ (hop (⟨471, by decide⟩ : Fin 1422) k ∈ nbr (⟨471, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨471, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨471, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨471, by decide⟩ : Fin 1422) k)) = true) := by
  have h : (badj (bblk (⟨471, by decide⟩ : Fin 1422))).all (fun J' => (bmem J').all (fun k => decide ((⟨471, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨471, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨471, by decide⟩ : Fin 1422) ∨ (hop (⟨471, by decide⟩ : Fin 1422) k ∈ nbr (⟨471, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨471, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨471, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨471, by decide⟩ : Fin 1422) k)) = true)))) = true := by decide +kernel
  intro J' hJ' k hk
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h J' hJ') k hk)
theorem hok471 : kindColP.OK true false (tilesColP (⟨471, by decide⟩ : Fin nColP)) :=
  And.intro (CTubeOK.ofHoldC cert471 chk471 TCorner1.LBColLeaf.C0P60.D6_kill TCorner1.LBColLeaf.C0P60.D6_killW) (by decide +kernel)
theorem hbl472 : ∀ t : Fin 3, (tilesC (⟨472, by decide⟩ : Fin 1422)).D.pc t - (tilesC (⟨472, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨472, by decide⟩ : Fin 1422)).lo t ∧ (tilesC (⟨472, by decide⟩ : Fin 1422)).D.pc t + (tilesC (⟨472, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨472, by decide⟩ : Fin 1422)).hi t := by decide +kernel
theorem hin472 : (boxes (⟨472, by decide⟩ : Fin 1422)).sub (bR (bblk (⟨472, by decide⟩ : Fin 1422))) = true := by decide +kernel
theorem hmem472 : (⟨472, by decide⟩ : Fin 1422) ∈ bmem (bblk (⟨472, by decide⟩ : Fin 1422)) := by decide +kernel
theorem hchk472 : ∀ J' ∈ badj (bblk (⟨472, by decide⟩ : Fin 1422)), ∀ k ∈ bmem J', (⟨472, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨472, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨472, by decide⟩ : Fin 1422) ∨ (hop (⟨472, by decide⟩ : Fin 1422) k ∈ nbr (⟨472, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨472, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨472, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨472, by decide⟩ : Fin 1422) k)) = true) := by
  have h : (badj (bblk (⟨472, by decide⟩ : Fin 1422))).all (fun J' => (bmem J').all (fun k => decide ((⟨472, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨472, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨472, by decide⟩ : Fin 1422) ∨ (hop (⟨472, by decide⟩ : Fin 1422) k ∈ nbr (⟨472, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨472, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨472, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨472, by decide⟩ : Fin 1422) k)) = true)))) = true := by decide +kernel
  intro J' hJ' k hk
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h J' hJ') k hk)
theorem hok472 : kindColP.OK true false (tilesColP (⟨472, by decide⟩ : Fin nColP)) :=
  And.intro (CTubeOK.ofHoldC cert472 chk472 TCorner1.LBColLeaf.C0P60.D7_kill TCorner1.LBColLeaf.C0P60.D7_killW) (by decide +kernel)
theorem hbl473 : ∀ t : Fin 3, (tilesC (⟨473, by decide⟩ : Fin 1422)).D.pc t - (tilesC (⟨473, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨473, by decide⟩ : Fin 1422)).lo t ∧ (tilesC (⟨473, by decide⟩ : Fin 1422)).D.pc t + (tilesC (⟨473, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨473, by decide⟩ : Fin 1422)).hi t := by decide +kernel
theorem hin473 : (boxes (⟨473, by decide⟩ : Fin 1422)).sub (bR (bblk (⟨473, by decide⟩ : Fin 1422))) = true := by decide +kernel
theorem hmem473 : (⟨473, by decide⟩ : Fin 1422) ∈ bmem (bblk (⟨473, by decide⟩ : Fin 1422)) := by decide +kernel
theorem hchk473 : ∀ J' ∈ badj (bblk (⟨473, by decide⟩ : Fin 1422)), ∀ k ∈ bmem J', (⟨473, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨473, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨473, by decide⟩ : Fin 1422) ∨ (hop (⟨473, by decide⟩ : Fin 1422) k ∈ nbr (⟨473, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨473, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨473, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨473, by decide⟩ : Fin 1422) k)) = true) := by
  have h : (badj (bblk (⟨473, by decide⟩ : Fin 1422))).all (fun J' => (bmem J').all (fun k => decide ((⟨473, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨473, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨473, by decide⟩ : Fin 1422) ∨ (hop (⟨473, by decide⟩ : Fin 1422) k ∈ nbr (⟨473, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨473, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨473, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨473, by decide⟩ : Fin 1422) k)) = true)))) = true := by decide +kernel
  intro J' hJ' k hk
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h J' hJ') k hk)
theorem hok473 : kindColP.OK true false (tilesColP (⟨473, by decide⟩ : Fin nColP)) :=
  And.intro (CTubeOK.ofHoldC cert473 chk473 TCorner1.LBColLeaf.C0P61.D0_kill TCorner1.LBColLeaf.C0P61.D0_killW) (by decide +kernel)
theorem hbl474 : ∀ t : Fin 3, (tilesC (⟨474, by decide⟩ : Fin 1422)).D.pc t - (tilesC (⟨474, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨474, by decide⟩ : Fin 1422)).lo t ∧ (tilesC (⟨474, by decide⟩ : Fin 1422)).D.pc t + (tilesC (⟨474, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨474, by decide⟩ : Fin 1422)).hi t := by decide +kernel
theorem hin474 : (boxes (⟨474, by decide⟩ : Fin 1422)).sub (bR (bblk (⟨474, by decide⟩ : Fin 1422))) = true := by decide +kernel
theorem hmem474 : (⟨474, by decide⟩ : Fin 1422) ∈ bmem (bblk (⟨474, by decide⟩ : Fin 1422)) := by decide +kernel
theorem hchk474 : ∀ J' ∈ badj (bblk (⟨474, by decide⟩ : Fin 1422)), ∀ k ∈ bmem J', (⟨474, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨474, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨474, by decide⟩ : Fin 1422) ∨ (hop (⟨474, by decide⟩ : Fin 1422) k ∈ nbr (⟨474, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨474, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨474, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨474, by decide⟩ : Fin 1422) k)) = true) := by
  have h : (badj (bblk (⟨474, by decide⟩ : Fin 1422))).all (fun J' => (bmem J').all (fun k => decide ((⟨474, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨474, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨474, by decide⟩ : Fin 1422) ∨ (hop (⟨474, by decide⟩ : Fin 1422) k ∈ nbr (⟨474, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨474, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨474, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨474, by decide⟩ : Fin 1422) k)) = true)))) = true := by decide +kernel
  intro J' hJ' k hk
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h J' hJ') k hk)
theorem hok474 : kindColP.OK true false (tilesColP (⟨474, by decide⟩ : Fin nColP)) :=
  And.intro (CTubeOK.ofHoldC cert474 chk474 TCorner1.LBColLeaf.C0P61.D1_kill TCorner1.LBColLeaf.C0P61.D1_killW) (by decide +kernel)
theorem hbl475 : ∀ t : Fin 3, (tilesC (⟨475, by decide⟩ : Fin 1422)).D.pc t - (tilesC (⟨475, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨475, by decide⟩ : Fin 1422)).lo t ∧ (tilesC (⟨475, by decide⟩ : Fin 1422)).D.pc t + (tilesC (⟨475, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨475, by decide⟩ : Fin 1422)).hi t := by decide +kernel
theorem hin475 : (boxes (⟨475, by decide⟩ : Fin 1422)).sub (bR (bblk (⟨475, by decide⟩ : Fin 1422))) = true := by decide +kernel
theorem hmem475 : (⟨475, by decide⟩ : Fin 1422) ∈ bmem (bblk (⟨475, by decide⟩ : Fin 1422)) := by decide +kernel
theorem hchk475 : ∀ J' ∈ badj (bblk (⟨475, by decide⟩ : Fin 1422)), ∀ k ∈ bmem J', (⟨475, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨475, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨475, by decide⟩ : Fin 1422) ∨ (hop (⟨475, by decide⟩ : Fin 1422) k ∈ nbr (⟨475, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨475, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨475, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨475, by decide⟩ : Fin 1422) k)) = true) := by
  have h : (badj (bblk (⟨475, by decide⟩ : Fin 1422))).all (fun J' => (bmem J').all (fun k => decide ((⟨475, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨475, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨475, by decide⟩ : Fin 1422) ∨ (hop (⟨475, by decide⟩ : Fin 1422) k ∈ nbr (⟨475, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨475, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨475, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨475, by decide⟩ : Fin 1422) k)) = true)))) = true := by decide +kernel
  intro J' hJ' k hk
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h J' hJ') k hk)
theorem hok475 : kindColP.OK true false (tilesColP (⟨475, by decide⟩ : Fin nColP)) :=
  And.intro (CTubeOK.ofHoldC cert475 chk475 TCorner1.LBColLeaf.C0P61.D2_kill TCorner1.LBColLeaf.C0P61.D2_killW) (by decide +kernel)
theorem hbl476 : ∀ t : Fin 3, (tilesC (⟨476, by decide⟩ : Fin 1422)).D.pc t - (tilesC (⟨476, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨476, by decide⟩ : Fin 1422)).lo t ∧ (tilesC (⟨476, by decide⟩ : Fin 1422)).D.pc t + (tilesC (⟨476, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨476, by decide⟩ : Fin 1422)).hi t := by decide +kernel
theorem hin476 : (boxes (⟨476, by decide⟩ : Fin 1422)).sub (bR (bblk (⟨476, by decide⟩ : Fin 1422))) = true := by decide +kernel
theorem hmem476 : (⟨476, by decide⟩ : Fin 1422) ∈ bmem (bblk (⟨476, by decide⟩ : Fin 1422)) := by decide +kernel
theorem hchk476 : ∀ J' ∈ badj (bblk (⟨476, by decide⟩ : Fin 1422)), ∀ k ∈ bmem J', (⟨476, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨476, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨476, by decide⟩ : Fin 1422) ∨ (hop (⟨476, by decide⟩ : Fin 1422) k ∈ nbr (⟨476, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨476, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨476, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨476, by decide⟩ : Fin 1422) k)) = true) := by
  have h : (badj (bblk (⟨476, by decide⟩ : Fin 1422))).all (fun J' => (bmem J').all (fun k => decide ((⟨476, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨476, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨476, by decide⟩ : Fin 1422) ∨ (hop (⟨476, by decide⟩ : Fin 1422) k ∈ nbr (⟨476, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨476, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨476, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨476, by decide⟩ : Fin 1422) k)) = true)))) = true := by decide +kernel
  intro J' hJ' k hk
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h J' hJ') k hk)
theorem hok476 : kindColP.OK true false (tilesColP (⟨476, by decide⟩ : Fin nColP)) :=
  And.intro (CTubeOK.ofHoldC cert476 chk476 TCorner1.LBColLeaf.C0P61.D3_kill TCorner1.LBColLeaf.C0P61.D3_killW) (by decide +kernel)
theorem hbl477 : ∀ t : Fin 3, (tilesC (⟨477, by decide⟩ : Fin 1422)).D.pc t - (tilesC (⟨477, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨477, by decide⟩ : Fin 1422)).lo t ∧ (tilesC (⟨477, by decide⟩ : Fin 1422)).D.pc t + (tilesC (⟨477, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨477, by decide⟩ : Fin 1422)).hi t := by decide +kernel
theorem hin477 : (boxes (⟨477, by decide⟩ : Fin 1422)).sub (bR (bblk (⟨477, by decide⟩ : Fin 1422))) = true := by decide +kernel
theorem hmem477 : (⟨477, by decide⟩ : Fin 1422) ∈ bmem (bblk (⟨477, by decide⟩ : Fin 1422)) := by decide +kernel
theorem hchk477 : ∀ J' ∈ badj (bblk (⟨477, by decide⟩ : Fin 1422)), ∀ k ∈ bmem J', (⟨477, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨477, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨477, by decide⟩ : Fin 1422) ∨ (hop (⟨477, by decide⟩ : Fin 1422) k ∈ nbr (⟨477, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨477, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨477, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨477, by decide⟩ : Fin 1422) k)) = true) := by
  have h : (badj (bblk (⟨477, by decide⟩ : Fin 1422))).all (fun J' => (bmem J').all (fun k => decide ((⟨477, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨477, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨477, by decide⟩ : Fin 1422) ∨ (hop (⟨477, by decide⟩ : Fin 1422) k ∈ nbr (⟨477, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨477, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨477, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨477, by decide⟩ : Fin 1422) k)) = true)))) = true := by decide +kernel
  intro J' hJ' k hk
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h J' hJ') k hk)
theorem hok477 : kindColP.OK true false (tilesColP (⟨477, by decide⟩ : Fin nColP)) :=
  And.intro (CTubeOK.ofHoldC cert477 chk477 TCorner1.LBColLeaf.C0P61.D4_kill TCorner1.LBColLeaf.C0P61.D4_killW) (by decide +kernel)
theorem hbl478 : ∀ t : Fin 3, (tilesC (⟨478, by decide⟩ : Fin 1422)).D.pc t - (tilesC (⟨478, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨478, by decide⟩ : Fin 1422)).lo t ∧ (tilesC (⟨478, by decide⟩ : Fin 1422)).D.pc t + (tilesC (⟨478, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨478, by decide⟩ : Fin 1422)).hi t := by decide +kernel
theorem hin478 : (boxes (⟨478, by decide⟩ : Fin 1422)).sub (bR (bblk (⟨478, by decide⟩ : Fin 1422))) = true := by decide +kernel
theorem hmem478 : (⟨478, by decide⟩ : Fin 1422) ∈ bmem (bblk (⟨478, by decide⟩ : Fin 1422)) := by decide +kernel
theorem hchk478 : ∀ J' ∈ badj (bblk (⟨478, by decide⟩ : Fin 1422)), ∀ k ∈ bmem J', (⟨478, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨478, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨478, by decide⟩ : Fin 1422) ∨ (hop (⟨478, by decide⟩ : Fin 1422) k ∈ nbr (⟨478, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨478, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨478, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨478, by decide⟩ : Fin 1422) k)) = true) := by
  have h : (badj (bblk (⟨478, by decide⟩ : Fin 1422))).all (fun J' => (bmem J').all (fun k => decide ((⟨478, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨478, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨478, by decide⟩ : Fin 1422) ∨ (hop (⟨478, by decide⟩ : Fin 1422) k ∈ nbr (⟨478, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨478, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨478, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨478, by decide⟩ : Fin 1422) k)) = true)))) = true := by decide +kernel
  intro J' hJ' k hk
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h J' hJ') k hk)
theorem hok478 : kindColP.OK true false (tilesColP (⟨478, by decide⟩ : Fin nColP)) :=
  And.intro (CTubeOK.ofHoldC cert478 chk478 TCorner1.LBColLeaf.C0P61.D5_kill TCorner1.LBColLeaf.C0P61.D5_killW) (by decide +kernel)
theorem hbl479 : ∀ t : Fin 3, (tilesC (⟨479, by decide⟩ : Fin 1422)).D.pc t - (tilesC (⟨479, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨479, by decide⟩ : Fin 1422)).lo t ∧ (tilesC (⟨479, by decide⟩ : Fin 1422)).D.pc t + (tilesC (⟨479, by decide⟩ : Fin 1422)).D.h t = (boxes (⟨479, by decide⟩ : Fin 1422)).hi t := by decide +kernel
theorem hin479 : (boxes (⟨479, by decide⟩ : Fin 1422)).sub (bR (bblk (⟨479, by decide⟩ : Fin 1422))) = true := by decide +kernel
theorem hmem479 : (⟨479, by decide⟩ : Fin 1422) ∈ bmem (bblk (⟨479, by decide⟩ : Fin 1422)) := by decide +kernel
theorem hchk479 : ∀ J' ∈ badj (bblk (⟨479, by decide⟩ : Fin 1422)), ∀ k ∈ bmem J', (⟨479, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨479, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨479, by decide⟩ : Fin 1422) ∨ (hop (⟨479, by decide⟩ : Fin 1422) k ∈ nbr (⟨479, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨479, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨479, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨479, by decide⟩ : Fin 1422) k)) = true) := by
  have h : (badj (bblk (⟨479, by decide⟩ : Fin 1422))).all (fun J' => (bmem J').all (fun k => decide ((⟨479, by decide⟩ : Fin 1422) ≠ k → C147LBH1.LBT2.boxMeet (boxes (⟨479, by decide⟩ : Fin 1422)) (boxes k) = true → k ∈ nbr (⟨479, by decide⟩ : Fin 1422) ∨ (hop (⟨479, by decide⟩ : Fin 1422) k ∈ nbr (⟨479, by decide⟩ : Fin 1422) ∧ k ∈ nbr (hop (⟨479, by decide⟩ : Fin 1422) k) ∧ C147LBH1.LBT2.interSub (boxes (⟨479, by decide⟩ : Fin 1422)) (boxes k) (boxes (hop (⟨479, by decide⟩ : Fin 1422) k)) = true)))) = true := by decide +kernel
  intro J' hJ' k hk
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h J' hJ') k hk)
theorem hok479 : kindColP.OK true false (tilesColP (⟨479, by decide⟩ : Fin nColP)) :=
  And.intro (CTubeOK.ofHoldC cert479 chk479 TCorner1.LBColLeaf.C0P61.D6_kill TCorner1.LBColLeaf.C0P61.D6_killW) (by decide +kernel)

theorem hok_r : ∀ k : Fin nColP, 448 ≤ k.val → k.val < 480 → kindColP.OK true false (tilesColP k) := by
  rintro ⟨i, hi⟩ h1 h2
  have h1' : 448 ≤ i := h1
  have h2' : i < 480 := h2
  interval_cases i
  exacts [hok448, hok449, hok450, hok451, hok452, hok453, hok454, hok455, hok456, hok457, hok458, hok459, hok460, hok461, hok462, hok463, hok464, hok465, hok466, hok467, hok468, hok469, hok470, hok471, hok472, hok473, hok474, hok475, hok476, hok477, hok478, hok479]

theorem hrows_r : ∀ k : Fin 1422, 448 ≤ k.val → k.val < 480 → ∀ ρ, ρ ∈ PolyR (tilesC k).ea (tilesC k).eb := by
  rintro ⟨i, hi⟩ h1 h2 ρ
  have h1' : 448 ≤ i := h1
  have h2' : i < 480 := h2
  interval_cases i <;> exact fun j => Fin.elim0 j

theorem hbl_r : ∀ k : Fin 1422, 448 ≤ k.val → k.val < 480 → ∀ t : Fin 3, (tilesC k).D.pc t - (tilesC k).D.h t = (boxes k).lo t ∧ (tilesC k).D.pc t + (tilesC k).D.h t = (boxes k).hi t := by
  rintro ⟨i, hi⟩ h1 h2
  have h1' : 448 ≤ i := h1
  have h2' : i < 480 := h2
  interval_cases i
  exacts [hbl448, hbl449, hbl450, hbl451, hbl452, hbl453, hbl454, hbl455, hbl456, hbl457, hbl458, hbl459, hbl460, hbl461, hbl462, hbl463, hbl464, hbl465, hbl466, hbl467, hbl468, hbl469, hbl470, hbl471, hbl472, hbl473, hbl474, hbl475, hbl476, hbl477, hbl478, hbl479]

theorem hin_r : ∀ k : Fin 1422, 448 ≤ k.val → k.val < 480 → (boxes k).sub (bR (bblk k)) = true := by
  rintro ⟨i, hi⟩ h1 h2
  have h1' : 448 ≤ i := h1
  have h2' : i < 480 := h2
  interval_cases i
  exacts [hin448, hin449, hin450, hin451, hin452, hin453, hin454, hin455, hin456, hin457, hin458, hin459, hin460, hin461, hin462, hin463, hin464, hin465, hin466, hin467, hin468, hin469, hin470, hin471, hin472, hin473, hin474, hin475, hin476, hin477, hin478, hin479]

theorem hmem_r : ∀ k : Fin 1422, 448 ≤ k.val → k.val < 480 → k ∈ bmem (bblk k) := by
  rintro ⟨i, hi⟩ h1 h2
  have h1' : 448 ≤ i := h1
  have h2' : i < 480 := h2
  interval_cases i
  exacts [hmem448, hmem449, hmem450, hmem451, hmem452, hmem453, hmem454, hmem455, hmem456, hmem457, hmem458, hmem459, hmem460, hmem461, hmem462, hmem463, hmem464, hmem465, hmem466, hmem467, hmem468, hmem469, hmem470, hmem471, hmem472, hmem473, hmem474, hmem475, hmem476, hmem477, hmem478, hmem479]

theorem hchk_r : ∀ j : Fin 1422, 448 ≤ j.val → j.val < 480 → ∀ J' ∈ badj (bblk j), ∀ k ∈ bmem J', j ≠ k → C147LBH1.LBT2.boxMeet (boxes j) (boxes k) = true → k ∈ nbr j ∨ (hop j k ∈ nbr j ∧ k ∈ nbr (hop j k) ∧ C147LBH1.LBT2.interSub (boxes j) (boxes k) (boxes (hop j k)) = true) := by
  rintro ⟨i, hi⟩ h1 h2
  have h1' : 448 ≤ i := h1
  have h2' : i < 480 := h2
  interval_cases i
  exacts [hchk448, hchk449, hchk450, hchk451, hchk452, hchk453, hchk454, hchk455, hchk456, hchk457, hchk458, hchk459, hchk460, hchk461, hchk462, hchk463, hchk464, hchk465, hchk466, hchk467, hchk468, hchk469, hchk470, hchk471, hchk472, hchk473, hchk474, hchk475, hchk476, hchk477, hchk478, hchk479]

theorem hinc_r : ∀ j : Fin 1422, 448 ≤ j.val → j.val < 480 → ∀ k ∈ nbr j, ∀ ρ u, Z10 ρ u → (ρ, u) ∈ cTileT (tilesC j) → ρ ∈ cTileM (tilesC k) → (ρ, u) ∈ cTileT (tilesC k) := by
  rintro ⟨i, hi⟩ h1 h2
  have h1' : 448 ≤ i := h1
  have h2' : i < 480 := h2
  interval_cases i
  exacts [hinc448, hinc449, hinc450, hinc451, hinc452, hinc453, hinc454, hinc455, hinc456, hinc457, hinc458, hinc459, hinc460, hinc461, hinc462, hinc463, hinc464, hinc465, hinc466, hinc467, hinc468, hinc469, hinc470, hinc471, hinc472, hinc473, hinc474, hinc475, hinc476, hinc477, hinc478, hinc479]

end TCorner1.LBColUnion.GC0aQ14
