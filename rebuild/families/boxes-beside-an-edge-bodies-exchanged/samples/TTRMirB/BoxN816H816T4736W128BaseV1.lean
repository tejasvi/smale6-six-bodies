import TTRMirB.BoxN816H816T4736W128DataV1

set_option maxHeartbeats 0

/-! TTRMirB.BoxN816H816T4736W128BaseV1 (ttrMirr1 emit_box_mir_v2.py, 2026-12-24): BaseV1; strip y -> 0 of chart XY (bodies 2 and 3 exchanged), box tau = -0.099609375 +- 0.099609375, t = -1.15625 +- 0.03125 (y = -tau^3, x = 1/t; P 128, K 8) -/

namespace Smale6AllMasses.C41Case1EndXYV1.MirTG.BoxMir_N816H816T4736W128

open TTR41CX TTR41CX.T1 TTREnd1 Smale6AllMasses.C41PfaffOps Smale6AllMasses.C41Case1EndXTV1 Smale6AllMasses.C41Case1EndXYV1 Smale6AllMasses.C41Case1EndXYV1.WS Smale6AllMasses.C41Case1EndXYV1.MirTJ

theorem base_ok : baseCheckS 128 8 294693174213430241384087455685767077316 bx bc = true := by decide +kernel

theorem len_ok : classes.length = 120 := by decide +kernel

end Smale6AllMasses.C41Case1EndXYV1.MirTG.BoxMir_N816H816T4736W128
