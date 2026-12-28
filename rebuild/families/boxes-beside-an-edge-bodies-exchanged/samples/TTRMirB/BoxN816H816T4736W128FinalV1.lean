import TTRMirB.BoxN816H816T4736W128BaseV1
import TTRMirB.BoxN816H816T4736W128P00V1
import TTRMirB.BoxN816H816T4736W128P01V1
import TTRMirB.BoxN816H816T4736W128P02V1
import TTRMirB.BoxN816H816T4736W128P03V1
import TTRMirB.BoxN816H816T4736W128P04V1
import TTRMirB.BoxN816H816T4736W128P05V1
import TTRMirB.BoxN816H816T4736W128P06V1
import TTRMirB.BoxN816H816T4736W128P07V1
import TTRMirB.BoxN816H816T4736W128P08V1
import TTRMirB.BoxN816H816T4736W128P09V1
import TTRMirB.BoxN816H816T4736W128P10V1
import TTRMirB.BoxN816H816T4736W128P11V1
import TTRMirB.BoxN816H816T4736W128PairsV1

/-! TTRMirB.BoxN816H816T4736W128FinalV1 (ttrMirr1 emit_box_mir_v2.py, 2026-12-24): FinalV1; strip y -> 0 of chart XY (bodies 2 and 3 exchanged), box tau = -0.099609375 +- 0.099609375, t = -1.15625 +- 0.03125 (y = -tau^3, x = 1/t; P 128, K 8) -/

namespace Smale6AllMasses.C41Case1EndXYV1.MirTG.BoxMir_N816H816T4736W128

open TTR41CX TTR41CX.T1 R147KTTR R147KTTR.NKB R147KTTRW.C1NKB Smale6AllMasses.C41PfaffLift Smale6AllMasses.C41PfaffOps
open TTREnd1 Smale6AllMasses.C41PfaffSoundNKB Smale6AllMasses.Ttr41CplxCoreAndTransfer Smale6AllMasses.C41Case1EndXTV1 Smale6AllMasses.C41Case1EndXYV1 Smale6AllMasses.C41Case1EndXYV1.WS Smale6AllMasses.C41Case1EndXYV1.MirTJ

theorem all_ok : ∀ c ∈ classes, checkClassNJ 128 8 (boxDevS bx) (baseTOfS 128 8 294693174213430241384087455685767077316 bx bc) true c = true :=
  List.all_eq_true.mp (by simp only [classes, List.all_append, cl00_ok, cl01_ok, cl02_ok, cl03_ok, cl04_ok, cl05_ok, cl06_ok, cl07_ok, cl08_ok, cl09_ok, cl10_ok, cl11_ok, Bool.and_self, Bool.true_and])

/-- every Case-1 point with `y = -tau^3 > 0` and `(tau, 1/x)` in this box has `J7Inj` -/
theorem box_ok {p : TTRPt} {x y : ℝ} (hc : Case1Pt x y p) (hy : 0 < y) {tau : ℝ} (htau : tau < 0) (htx : tau ^ 3 = -y)
    (hbt : |tau - (Pt.val 128 bx.tc).re| ≤ (bx.h : ℝ) / 2 ^ 128)
    (hbg : |1 / x - (Pt.val 128 bx.gc).re| ≤ (bx.h : ℝ) / 2 ^ 128 * ((bx.r : ℝ) / 2 ^ 128)) : J7Inj p :=
  boxNJ_J7Inj base_ok len_ok all_ok pairs_ok hc hy htau htx hbt hbg

end Smale6AllMasses.C41Case1EndXYV1.MirTG.BoxMir_N816H816T4736W128
