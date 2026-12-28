import C1XBox.BoxPT1H2DataV1

set_option maxHeartbeats 0

/-! C1XBox.BoxPT1H2BaseV1 (ttrEnd1 emit_box_c1x0_v1.py, 2026-12-23): BaseV1; Case-1 x = 0 end-kit box tau = 0.03125 +- 0.03125, t = 0.3359375 +- 0.0078125 (x = -tau^3, t = 1/y; P 128, K 6) -/

namespace Smale6AllMasses.C41Case1EndXTV1.Box_PT1H2

open TTR41CX TTR41CX.T1 TTREnd1 Smale6AllMasses.C41PfaffOps

theorem base_ok : baseCheckX 128 6 294693174213430241384087455685767077316 bp bc = true := by decide +kernel

theorem len_ok : classes.length = 120 := by decide +kernel

end Smale6AllMasses.C41Case1EndXTV1.Box_PT1H2
