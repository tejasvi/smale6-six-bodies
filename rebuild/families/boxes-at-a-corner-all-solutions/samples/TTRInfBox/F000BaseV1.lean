import TTRInfBox.F000DataV1

set_option maxHeartbeats 0

/-! ttrInf1 emit_far_box_v2.py: 12 roots at infinity on the box p = 0.125 +- 0.125, la = 0.03125 +- 0.03125 (P 128, K 6) -/

namespace TTRInfBox.F000

open TTR41CX.T1 TTREnd1 TTRInf1

theorem base_ok : farBaseCheck 128 6 294693174213430241384087455685767077316 bp bc = true := by decide +kernel

theorem len_ok : classes.length = 12 := by decide +kernel

theorem pairs_ok : pairsAll (farSep 128 (boxDev bp)) classes = true := by decide +kernel

end TTRInfBox.F000
