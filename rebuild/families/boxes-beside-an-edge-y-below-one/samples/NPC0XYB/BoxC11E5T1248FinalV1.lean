import NPC0XYB.BoxC11E5T1248BaseV1
import NPC0XYB.BoxC11E5T1248P00V1
import NPC0XYB.BoxC11E5T1248P01V1
import NPC0XYB.BoxC11E5T1248P02V1
import NPC0XYB.BoxC11E5T1248P03V1
import NPC0XYB.BoxC11E5T1248P04V1
import NPC0XYB.BoxC11E5T1248P05V1
import NPC0XYB.BoxC11E5T1248P06V1
import NPC0XYB.BoxC11E5T1248P07V1
import NPC0XYB.BoxC11E5T1248P08V1
import NPC0XYB.BoxC11E5T1248P09V1
import NPC0XYB.BoxC11E5T1248P10V1
import NPC0XYB.BoxC11E5T1248P11V1
import NPC0XYB.BoxC11E5T1248PairsV1
import NPC0XY.BoxXYV1

/-! NPC0XYB.BoxC11E5T1248FinalV1 (ttrEnd1 emit_box_c1x0_v1.py, 2026-12-23): FinalV1; Case-1 x = 0 end-kit box tau = 0.34375 +- 0.03125, t = 1.21875 +- 0.03125 (x = -tau^3, t = 1/y; P 128, K 6) -/

namespace Smale6AllMasses.C41Case1EndXTV1.BoxXY_C11E5T1248

open TTR41CX TTR41CX.T1 R147KTTR R147KTTR.NKB R147KTTRW.C1NKB Smale6AllMasses.C41PfaffLift Smale6AllMasses.C41PfaffOps
open TTREnd1 Smale6AllMasses.C41PfaffSoundNKB Smale6AllMasses.Ttr41CplxCoreAndTransfer

theorem all_ok : ∀ c ∈ classes, checkClassJ3X 128 6 (boxDev bp) (baseTOfX 128 6 294693174213430241384087455685767077316 bp bc) false c = true :=
  List.all_eq_true.mp (by simp only [classes, List.all_append, cl00_ok, cl01_ok, cl02_ok, cl03_ok, cl04_ok, cl05_ok, cl06_ok, cl07_ok, cl08_ok, cl09_ok, cl10_ok, cl11_ok, Bool.and_self, Bool.true_and])

/-- every Case-1 point with `x = -tau^3`, `(tau, 1/y)` in this box (and `hy : 0 < y) (hy1 : y ≤ 15 / 16) (hx : -(1 / 2) ≤ x`) has `J7Inj` -/
theorem box_ok {p : TTRPt} {x y : ℝ} (hc : Case1Pt x y p) (hy : 0 < y) (hy1 : y ≤ 15 / 16) (hx : -(1 / 2) ≤ x) {tau : ℝ} (htau : 0 < tau) (htx : tau ^ 3 = -x)
    (hbt : |tau - (Pt.val 128 bp.tc).re| ≤ (bp.h : ℝ) / 2 ^ 128)
    (hbg : |(1 / y - (Pt.val 128 bp.gc).re) * 2 ^ bp.k| ≤ (bp.h : ℝ) / 2 ^ 128) : J7Inj p :=
  Smale6AllMasses.C41Case1EndXYV1.boxPosPX3XY_J7Inj base_ok len_ok all_ok pairs_ok hc hy hy1 hx htau htx hbt hbg

end Smale6AllMasses.C41Case1EndXTV1.BoxXY_C11E5T1248
