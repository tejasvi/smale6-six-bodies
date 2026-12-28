import FAH1.F5C52.T47i0j0PC0
import FAH1.F5C52.T47i0j0PC1
import FAH1.F5C52.T47i0j0PC2
import FAH1.F5C52.T47i0j0PC3
import FAH1.F5C52.T47i0j0PC4
import FAH1.F5C52.T47i0j0PC5
import FAH1.F5C52.T47i0j0SH0
import FAH1.F5C52.T47i0j0SH1
import FAH1.F5C52.T47i0j0SH2
import FAH1.F5C52.T47i0j0SH3

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 2000000

/-! # T47i0j0B (faceAH1 bsplit_emit_v2, replaces the single-module check): tree_ok, rad_ok, sheets_ok of base (47, 0, 0), 10644 records, from 6 piece modules (16 pieces, LIMIT 2500), 0 inline pieces, 0 glue nodes and 4 group sheet checks. -/

namespace FAH1.F5C52.T47i0j0

open HA1.GK HA1.GK.ACR

theorem treeF_ok : fBaseTreeOKF2 L Rp (rootPcG 47 0 0) rootH4 roots = true := by
  apply FAH1.F5Split.fBaseTreeOKF2_of_roots _ _ _ _ _ (by decide) (by decide)
  have k16 : (frootsF2 Rp (rootPcG 47 0 0) rootH4 16 [] 10644 (L.drop 10644)).isSome = true := rfl
  have k15 : (frootsF2 Rp (rootPcG 47 0 0) rootH4 15 [roots.getD 15 .outC] 10564 (L.drop 10564)).isSome = true :=
    FAH1.F5Split.frootsF2_step Rp (rootPcG 47 0 0) rootH4 15 (roots.getD 15 .outC) [] 10564 80 (L.drop 10564) f16
      (by rw [FAH1.F5Split.drop_drop_eq L 10564 80 10644 (by norm_num)]; exact k16)
  have k14 : (frootsF2 Rp (rootPcG 47 0 0) rootH4 14 [roots.getD 14 .outC, roots.getD 15 .outC] 10484 (L.drop 10484)).isSome = true :=
    FAH1.F5Split.frootsF2_step Rp (rootPcG 47 0 0) rootH4 14 (roots.getD 14 .outC) [roots.getD 15 .outC] 10484 80 (L.drop 10484) f15
      (by rw [FAH1.F5Split.drop_drop_eq L 10484 80 10564 (by norm_num)]; exact k15)
  have k13 : (frootsF2 Rp (rootPcG 47 0 0) rootH4 13 [roots.getD 13 .outC, roots.getD 14 .outC, roots.getD 15 .outC] 10372 (L.drop 10372)).isSome = true :=
    FAH1.F5Split.frootsF2_step Rp (rootPcG 47 0 0) rootH4 13 (roots.getD 13 .outC) [roots.getD 14 .outC, roots.getD 15 .outC] 10372 112 (L.drop 10372) f14
      (by rw [FAH1.F5Split.drop_drop_eq L 10372 112 10484 (by norm_num)]; exact k14)
  have k12 : (frootsF2 Rp (rootPcG 47 0 0) rootH4 12 [roots.getD 12 .outC, roots.getD 13 .outC, roots.getD 14 .outC, roots.getD 15 .outC] 10077 (L.drop 10077)).isSome = true :=
    FAH1.F5Split.frootsF2_step Rp (rootPcG 47 0 0) rootH4 12 (roots.getD 12 .outC) [roots.getD 13 .outC, roots.getD 14 .outC, roots.getD 15 .outC] 10077 295 (L.drop 10077) f13
      (by rw [FAH1.F5Split.drop_drop_eq L 10077 295 10372 (by norm_num)]; exact k13)
  have k11 : (frootsF2 Rp (rootPcG 47 0 0) rootH4 11 [roots.getD 11 .outC, roots.getD 12 .outC, roots.getD 13 .outC, roots.getD 14 .outC, roots.getD 15 .outC] 10018 (L.drop 10018)).isSome = true :=
    FAH1.F5Split.frootsF2_step Rp (rootPcG 47 0 0) rootH4 11 (roots.getD 11 .outC) [roots.getD 12 .outC, roots.getD 13 .outC, roots.getD 14 .outC, roots.getD 15 .outC] 10018 59 (L.drop 10018) f12
      (by rw [FAH1.F5Split.drop_drop_eq L 10018 59 10077 (by norm_num)]; exact k12)
  have k10 : (frootsF2 Rp (rootPcG 47 0 0) rootH4 10 [roots.getD 10 .outC, roots.getD 11 .outC, roots.getD 12 .outC, roots.getD 13 .outC, roots.getD 14 .outC, roots.getD 15 .outC] 9779 (L.drop 9779)).isSome = true :=
    FAH1.F5Split.frootsF2_step Rp (rootPcG 47 0 0) rootH4 10 (roots.getD 10 .outC) [roots.getD 11 .outC, roots.getD 12 .outC, roots.getD 13 .outC, roots.getD 14 .outC, roots.getD 15 .outC] 9779 239 (L.drop 9779) f11
      (by rw [FAH1.F5Split.drop_drop_eq L 9779 239 10018 (by norm_num)]; exact k11)
  have k9 : (frootsF2 Rp (rootPcG 47 0 0) rootH4 9 [roots.getD 9 .outC, roots.getD 10 .outC, roots.getD 11 .outC, roots.getD 12 .outC, roots.getD 13 .outC, roots.getD 14 .outC, roots.getD 15 .outC] 9386 (L.drop 9386)).isSome = true :=
    FAH1.F5Split.frootsF2_step Rp (rootPcG 47 0 0) rootH4 9 (roots.getD 9 .outC) [roots.getD 10 .outC, roots.getD 11 .outC, roots.getD 12 .outC, roots.getD 13 .outC, roots.getD 14 .outC, roots.getD 15 .outC] 9386 393 (L.drop 9386) f10
      (by rw [FAH1.F5Split.drop_drop_eq L 9386 393 9779 (by norm_num)]; exact k10)
  have k8 : (frootsF2 Rp (rootPcG 47 0 0) rootH4 8 [roots.getD 8 .outC, roots.getD 9 .outC, roots.getD 10 .outC, roots.getD 11 .outC, roots.getD 12 .outC, roots.getD 13 .outC, roots.getD 14 .outC, roots.getD 15 .outC] 8908 (L.drop 8908)).isSome = true :=
    FAH1.F5Split.frootsF2_step Rp (rootPcG 47 0 0) rootH4 8 (roots.getD 8 .outC) [roots.getD 9 .outC, roots.getD 10 .outC, roots.getD 11 .outC, roots.getD 12 .outC, roots.getD 13 .outC, roots.getD 14 .outC, roots.getD 15 .outC] 8908 478 (L.drop 8908) f9
      (by rw [FAH1.F5Split.drop_drop_eq L 8908 478 9386 (by norm_num)]; exact k9)
  have k7 : (frootsF2 Rp (rootPcG 47 0 0) rootH4 7 [roots.getD 7 .outC, roots.getD 8 .outC, roots.getD 9 .outC, roots.getD 10 .outC, roots.getD 11 .outC, roots.getD 12 .outC, roots.getD 13 .outC, roots.getD 14 .outC, roots.getD 15 .outC] 7909 (L.drop 7909)).isSome = true :=
    FAH1.F5Split.frootsF2_step Rp (rootPcG 47 0 0) rootH4 7 (roots.getD 7 .outC) [roots.getD 8 .outC, roots.getD 9 .outC, roots.getD 10 .outC, roots.getD 11 .outC, roots.getD 12 .outC, roots.getD 13 .outC, roots.getD 14 .outC, roots.getD 15 .outC] 7909 999 (L.drop 7909) f8
      (by rw [FAH1.F5Split.drop_drop_eq L 7909 999 8908 (by norm_num)]; exact k8)
  have k6 : (frootsF2 Rp (rootPcG 47 0 0) rootH4 6 [roots.getD 6 .outC, roots.getD 7 .outC, roots.getD 8 .outC, roots.getD 9 .outC, roots.getD 10 .outC, roots.getD 11 .outC, roots.getD 12 .outC, roots.getD 13 .outC, roots.getD 14 .outC, roots.getD 15 .outC] 5936 (L.drop 5936)).isSome = true :=
    FAH1.F5Split.frootsF2_step Rp (rootPcG 47 0 0) rootH4 6 (roots.getD 6 .outC) [roots.getD 7 .outC, roots.getD 8 .outC, roots.getD 9 .outC, roots.getD 10 .outC, roots.getD 11 .outC, roots.getD 12 .outC, roots.getD 13 .outC, roots.getD 14 .outC, roots.getD 15 .outC] 5936 1973 (L.drop 5936) f7
      (by rw [FAH1.F5Split.drop_drop_eq L 5936 1973 7909 (by norm_num)]; exact k7)
  have k5 : (frootsF2 Rp (rootPcG 47 0 0) rootH4 5 [roots.getD 5 .outC, roots.getD 6 .outC, roots.getD 7 .outC, roots.getD 8 .outC, roots.getD 9 .outC, roots.getD 10 .outC, roots.getD 11 .outC, roots.getD 12 .outC, roots.getD 13 .outC, roots.getD 14 .outC, roots.getD 15 .outC] 3564 (L.drop 3564)).isSome = true :=
    FAH1.F5Split.frootsF2_step Rp (rootPcG 47 0 0) rootH4 5 (roots.getD 5 .outC) [roots.getD 6 .outC, roots.getD 7 .outC, roots.getD 8 .outC, roots.getD 9 .outC, roots.getD 10 .outC, roots.getD 11 .outC, roots.getD 12 .outC, roots.getD 13 .outC, roots.getD 14 .outC, roots.getD 15 .outC] 3564 2372 (L.drop 3564) f6
      (by rw [FAH1.F5Split.drop_drop_eq L 3564 2372 5936 (by norm_num)]; exact k6)
  have k4 : (frootsF2 Rp (rootPcG 47 0 0) rootH4 4 [roots.getD 4 .outC, roots.getD 5 .outC, roots.getD 6 .outC, roots.getD 7 .outC, roots.getD 8 .outC, roots.getD 9 .outC, roots.getD 10 .outC, roots.getD 11 .outC, roots.getD 12 .outC, roots.getD 13 .outC, roots.getD 14 .outC, roots.getD 15 .outC] 1898 (L.drop 1898)).isSome = true :=
    FAH1.F5Split.frootsF2_step Rp (rootPcG 47 0 0) rootH4 4 (roots.getD 4 .outC) [roots.getD 5 .outC, roots.getD 6 .outC, roots.getD 7 .outC, roots.getD 8 .outC, roots.getD 9 .outC, roots.getD 10 .outC, roots.getD 11 .outC, roots.getD 12 .outC, roots.getD 13 .outC, roots.getD 14 .outC, roots.getD 15 .outC] 1898 1666 (L.drop 1898) f5
      (by rw [FAH1.F5Split.drop_drop_eq L 1898 1666 3564 (by norm_num)]; exact k5)
  have k3 : (frootsF2 Rp (rootPcG 47 0 0) rootH4 3 [roots.getD 3 .outC, roots.getD 4 .outC, roots.getD 5 .outC, roots.getD 6 .outC, roots.getD 7 .outC, roots.getD 8 .outC, roots.getD 9 .outC, roots.getD 10 .outC, roots.getD 11 .outC, roots.getD 12 .outC, roots.getD 13 .outC, roots.getD 14 .outC, roots.getD 15 .outC] 1242 (L.drop 1242)).isSome = true :=
    FAH1.F5Split.frootsF2_step Rp (rootPcG 47 0 0) rootH4 3 (roots.getD 3 .outC) [roots.getD 4 .outC, roots.getD 5 .outC, roots.getD 6 .outC, roots.getD 7 .outC, roots.getD 8 .outC, roots.getD 9 .outC, roots.getD 10 .outC, roots.getD 11 .outC, roots.getD 12 .outC, roots.getD 13 .outC, roots.getD 14 .outC, roots.getD 15 .outC] 1242 656 (L.drop 1242) f4
      (by rw [FAH1.F5Split.drop_drop_eq L 1242 656 1898 (by norm_num)]; exact k4)
  have k2 : (frootsF2 Rp (rootPcG 47 0 0) rootH4 2 [roots.getD 2 .outC, roots.getD 3 .outC, roots.getD 4 .outC, roots.getD 5 .outC, roots.getD 6 .outC, roots.getD 7 .outC, roots.getD 8 .outC, roots.getD 9 .outC, roots.getD 10 .outC, roots.getD 11 .outC, roots.getD 12 .outC, roots.getD 13 .outC, roots.getD 14 .outC, roots.getD 15 .outC] 604 (L.drop 604)).isSome = true :=
    FAH1.F5Split.frootsF2_step Rp (rootPcG 47 0 0) rootH4 2 (roots.getD 2 .outC) [roots.getD 3 .outC, roots.getD 4 .outC, roots.getD 5 .outC, roots.getD 6 .outC, roots.getD 7 .outC, roots.getD 8 .outC, roots.getD 9 .outC, roots.getD 10 .outC, roots.getD 11 .outC, roots.getD 12 .outC, roots.getD 13 .outC, roots.getD 14 .outC, roots.getD 15 .outC] 604 638 (L.drop 604) f3
      (by rw [FAH1.F5Split.drop_drop_eq L 604 638 1242 (by norm_num)]; exact k3)
  have k1 : (frootsF2 Rp (rootPcG 47 0 0) rootH4 1 [roots.getD 1 .outC, roots.getD 2 .outC, roots.getD 3 .outC, roots.getD 4 .outC, roots.getD 5 .outC, roots.getD 6 .outC, roots.getD 7 .outC, roots.getD 8 .outC, roots.getD 9 .outC, roots.getD 10 .outC, roots.getD 11 .outC, roots.getD 12 .outC, roots.getD 13 .outC, roots.getD 14 .outC, roots.getD 15 .outC] 170 (L.drop 170)).isSome = true :=
    FAH1.F5Split.frootsF2_step Rp (rootPcG 47 0 0) rootH4 1 (roots.getD 1 .outC) [roots.getD 2 .outC, roots.getD 3 .outC, roots.getD 4 .outC, roots.getD 5 .outC, roots.getD 6 .outC, roots.getD 7 .outC, roots.getD 8 .outC, roots.getD 9 .outC, roots.getD 10 .outC, roots.getD 11 .outC, roots.getD 12 .outC, roots.getD 13 .outC, roots.getD 14 .outC, roots.getD 15 .outC] 170 434 (L.drop 170) f2
      (by rw [FAH1.F5Split.drop_drop_eq L 170 434 604 (by norm_num)]; exact k2)
  have k0 : (frootsF2 Rp (rootPcG 47 0 0) rootH4 0 [roots.getD 0 .outC, roots.getD 1 .outC, roots.getD 2 .outC, roots.getD 3 .outC, roots.getD 4 .outC, roots.getD 5 .outC, roots.getD 6 .outC, roots.getD 7 .outC, roots.getD 8 .outC, roots.getD 9 .outC, roots.getD 10 .outC, roots.getD 11 .outC, roots.getD 12 .outC, roots.getD 13 .outC, roots.getD 14 .outC, roots.getD 15 .outC] 0 (L.drop 0)).isSome = true :=
    FAH1.F5Split.frootsF2_step Rp (rootPcG 47 0 0) rootH4 0 (roots.getD 0 .outC) [roots.getD 1 .outC, roots.getD 2 .outC, roots.getD 3 .outC, roots.getD 4 .outC, roots.getD 5 .outC, roots.getD 6 .outC, roots.getD 7 .outC, roots.getD 8 .outC, roots.getD 9 .outC, roots.getD 10 .outC, roots.getD 11 .outC, roots.getD 12 .outC, roots.getD 13 .outC, roots.getD 14 .outC, roots.getD 15 .outC] 0 170 (L.drop 0) f1
      (by rw [FAH1.F5Split.drop_drop_eq L 0 170 170 (by norm_num)]; exact k1)
  rw [List.drop_zero] at k0
  exact k0

theorem tree_ok : fBaseTreeOK2 L Rp (rootPcG 47 0 0) rootH4 roots = true :=
  fBaseTreeOK2_of_F _ _ _ _ _ treeF_ok

theorem rad_ok : fRadOK Rp (rootPcG 47 0 0) rootH4 = true := by decide +kernel

theorem sheets_ok : allB 8 (fun b => fSheetOK L b (K b) Rp) = true := by
  unfold L
  exact FAH1.F5Split.sheets_append _ _ _ _ sh0 (FAH1.F5Split.sheets_append _ _ _ _ sh1 (FAH1.F5Split.sheets_append _ _ _ _ sh2 (sh3)))

end FAH1.F5C52.T47i0j0

#print axioms FAH1.F5C52.T47i0j0.tree_ok
#print axioms FAH1.F5C52.T47i0j0.rad_ok
#print axioms FAH1.F5C52.T47i0j0.sheets_ok
