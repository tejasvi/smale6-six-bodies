import NPC0XYB.BoxB192H64T2752W64DataV1

set_option maxHeartbeats 0

/-! NPC0XYB.BoxB192H64T2752W64P03V1 (ttrEnd1 emit_box_c1x0_v1.py, 2026-12-23): P03V1; Case-1 x = 0 end-kit box tau = 0.09375 +- 0.03125, t = 2.6875 +- 0.0625 (x = -tau^3, t = 1/y; P 128, K 8) -/

namespace Smale6AllMasses.C41Case1EndXTV1.BoxXY_B192H64T2752W64

open TTR41CX TTR41CX.T1 TTREnd1 Smale6AllMasses.C41PfaffOps Smale6AllMasses.C41Case1EndXYV1 Smale6AllMasses.C41Case1EndXYV1.WS

theorem c030_ok : checkClassS 128 8 (boxDevS bx) (baseTOfS 128 8 294693174213430241384087455685767077316 bx bc) false c030 = true := by decide +kernel

theorem c031_ok : checkClassS 128 8 (boxDevS bx) (baseTOfS 128 8 294693174213430241384087455685767077316 bx bc) false c031 = true := by decide +kernel

theorem c032_ok : checkClassS 128 8 (boxDevS bx) (baseTOfS 128 8 294693174213430241384087455685767077316 bx bc) false c032 = true := by decide +kernel

theorem c033_ok : checkClassS 128 8 (boxDevS bx) (baseTOfS 128 8 294693174213430241384087455685767077316 bx bc) false c033 = true := by decide +kernel

theorem c034_ok : checkClassS 128 8 (boxDevS bx) (baseTOfS 128 8 294693174213430241384087455685767077316 bx bc) false c034 = true := by decide +kernel

theorem c035_ok : checkClassS 128 8 (boxDevS bx) (baseTOfS 128 8 294693174213430241384087455685767077316 bx bc) false c035 = true := by decide +kernel

theorem c036_ok : checkClassS 128 8 (boxDevS bx) (baseTOfS 128 8 294693174213430241384087455685767077316 bx bc) false c036 = true := by decide +kernel

theorem c037_ok : checkClassS 128 8 (boxDevS bx) (baseTOfS 128 8 294693174213430241384087455685767077316 bx bc) false c037 = true := by decide +kernel

theorem c038_ok : checkClassS 128 8 (boxDevS bx) (baseTOfS 128 8 294693174213430241384087455685767077316 bx bc) false c038 = true := by decide +kernel

theorem c039_ok : checkClassS 128 8 (boxDevS bx) (baseTOfS 128 8 294693174213430241384087455685767077316 bx bc) false c039 = true := by decide +kernel

theorem cl03_ok : cl03.all (checkClassS 128 8 (boxDevS bx) (baseTOfS 128 8 294693174213430241384087455685767077316 bx bc) false) = true := by
  simp only [cl03, List.all_cons, List.all_nil, c030_ok, c031_ok, c032_ok, c033_ok, c034_ok, c035_ok, c036_ok, c037_ok, c038_ok, c039_ok, Bool.and_true, Bool.true_and]

end Smale6AllMasses.C41Case1EndXTV1.BoxXY_B192H64T2752W64
