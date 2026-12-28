import LCW.D4.Qm10_10_31w
import LCW.B4.Qm10_10_31w

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-! written by gen_lcw_v7.py (coneBoth2, after stripEx1, rkLFH1 and lean2Desk1, 2026-12-24): cell -10_10_31 of the light chart (count 65_85_31, branch 2), with windows of the count at place B: the leaves 0 to 59 pass -/

namespace LCW.S4.Qm10_10_31w_0

open LCJ LCW

theorem bun : ∀ j, 0 ≤ j → j < 60 → LCW.leafV LCW.B4.Qm10_10_31w.C LCW.B4.Qm10_10_31w.G LCW.B4.Qm10_10_31w.W LCW.D4.Qm10_10_31w.L j = true := by
  intro j h1 h2
  have h : ((List.range 60).all fun i => LCW.leafGb (LCW.twV (ivF LCW.B4.Qm10_10_31w.C.l1 LCW.B4.Qm10_10_31w.C.h1) LCW.B4.Qm10_10_31w.C) 64 LCW.B4.Qm10_10_31w.Bs LCW.B4.Qm10_10_31w.W LCW.D4.Qm10_10_31w.L (0 + i)) = true := by decide +kernel
  have k := List.all_eq_true.mp h (j - 0) (List.mem_range.mpr (by omega))
  have e : 0 + (j - 0) = j := by omega
  rw [e] at k
  exact leafG_gb (LCW.B4.Qm10_10_31w.gq j) k

end LCW.S4.Qm10_10_31w_0
