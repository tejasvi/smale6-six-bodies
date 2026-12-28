import TTRLowBox.ST05BV1
import TTRLowBox.ST05D1V1

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-! ttrInf1 emit_low_box_v1.py: chart st, x0 = 0.1875 +- 0.0625, x1 = 0.421875 +- 0.046875, 18 classes (P 128, K 6) -/

namespace TTRLowBox.ST05

open TTR41CX.T1 TTREnd1 TTRLow

theorem c06_ok : lowCheck 128 6 (lbDev 128) stChart (lbT 128 6 294693174213430241384087455685767077316 bp stBase bc) c06 = true := by decide +kernel

theorem c07_ok : lowCheck 128 6 (lbDev 128) stChart (lbT 128 6 294693174213430241384087455685767077316 bp stBase bc) c07 = true := by decide +kernel

theorem c08_ok : lowCheck 128 6 (lbDev 128) stChart (lbT 128 6 294693174213430241384087455685767077316 bp stBase bc) c08 = true := by decide +kernel

theorem c09_ok : lowCheck 128 6 (lbDev 128) stChart (lbT 128 6 294693174213430241384087455685767077316 bp stBase bc) c09 = true := by decide +kernel

theorem c10_ok : lowCheck 128 6 (lbDev 128) stChart (lbT 128 6 294693174213430241384087455685767077316 bp stBase bc) c10 = true := by decide +kernel

theorem c11_ok : lowCheck 128 6 (lbDev 128) stChart (lbT 128 6 294693174213430241384087455685767077316 bp stBase bc) c11 = true := by decide +kernel

theorem cl1_ok : cl1.all (lowCheck 128 6 (lbDev 128) stChart (lbT 128 6 294693174213430241384087455685767077316 bp stBase bc)) = true := by
  simp only [cl1, List.all_cons, List.all_nil, c06_ok, c07_ok, c08_ok, c09_ok, c10_ok, c11_ok, Bool.and_true]

end TTRLowBox.ST05
