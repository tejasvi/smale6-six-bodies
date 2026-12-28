import TTRMirB.BoxN816H816T4736W128DataV1

set_option maxHeartbeats 0

/-! TTRMirB.BoxN816H816T4736W128P03V1 (ttrMirr1 emit_box_mir_v2.py, 2026-12-24): P03V1; strip y -> 0 of chart XY (bodies 2 and 3 exchanged), box tau = -0.099609375 +- 0.099609375, t = -1.15625 +- 0.03125 (y = -tau^3, x = 1/t; P 128, K 8) -/

namespace Smale6AllMasses.C41Case1EndXYV1.MirTG.BoxMir_N816H816T4736W128

open TTR41CX TTR41CX.T1 TTREnd1 Smale6AllMasses.C41PfaffOps Smale6AllMasses.C41Case1EndXTV1 Smale6AllMasses.C41Case1EndXYV1 Smale6AllMasses.C41Case1EndXYV1.WS Smale6AllMasses.C41Case1EndXYV1.MirTJ

theorem c030_ok : checkClassNJ 128 8 (boxDevS bx) (baseTOfS 128 8 294693174213430241384087455685767077316 bx bc) true c030 = true := by decide +kernel

theorem c031_ok : checkClassNJ 128 8 (boxDevS bx) (baseTOfS 128 8 294693174213430241384087455685767077316 bx bc) true c031 = true := by decide +kernel

theorem c032_ok : checkClassNJ 128 8 (boxDevS bx) (baseTOfS 128 8 294693174213430241384087455685767077316 bx bc) true c032 = true := by decide +kernel

theorem c033_ok : checkClassNJ 128 8 (boxDevS bx) (baseTOfS 128 8 294693174213430241384087455685767077316 bx bc) true c033 = true := by decide +kernel

theorem c034_ok : checkClassNJ 128 8 (boxDevS bx) (baseTOfS 128 8 294693174213430241384087455685767077316 bx bc) true c034 = true := by decide +kernel

theorem c035_ok : checkClassNJ 128 8 (boxDevS bx) (baseTOfS 128 8 294693174213430241384087455685767077316 bx bc) true c035 = true := by decide +kernel

theorem c036_ok : checkClassNJ 128 8 (boxDevS bx) (baseTOfS 128 8 294693174213430241384087455685767077316 bx bc) true c036 = true := by decide +kernel

theorem c037_ok : checkClassNJ 128 8 (boxDevS bx) (baseTOfS 128 8 294693174213430241384087455685767077316 bx bc) true c037 = true := by decide +kernel

theorem c038_ok : checkClassNJ 128 8 (boxDevS bx) (baseTOfS 128 8 294693174213430241384087455685767077316 bx bc) true c038 = true := by decide +kernel

theorem c039_ok : checkClassNJ 128 8 (boxDevS bx) (baseTOfS 128 8 294693174213430241384087455685767077316 bx bc) true c039 = true := by decide +kernel

theorem cl03_ok : cl03.all (checkClassNJ 128 8 (boxDevS bx) (baseTOfS 128 8 294693174213430241384087455685767077316 bx bc) true) = true := by
  simp only [cl03, List.all_cons, List.all_nil, c030_ok, c031_ok, c032_ok, c033_ok, c034_ok, c035_ok, c036_ok, c037_ok, c038_ok, c039_ok, Bool.and_true, Bool.true_and]

end Smale6AllMasses.C41Case1EndXYV1.MirTG.BoxMir_N816H816T4736W128
