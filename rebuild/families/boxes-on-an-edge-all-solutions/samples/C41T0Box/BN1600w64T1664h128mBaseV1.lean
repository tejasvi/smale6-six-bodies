import C41T0Box.BN1600w64T1664h128mDataV1

set_option maxHeartbeats 0

/-! C41T0Box.BN1600w64T1664h128mBaseV1 (ttrT0Lean3 py/t0lean_v3.py, 2026-12-23): Case-1 XT t = 0 end-kit box x = -25/128 +- 1/128, t = -1 * (13/64 +- 1/64); P 128, K 6 -/

namespace C41case1T0.Box_N1600w64T1664h128m

open TTR41CX.T1 TTREnd1 TTRGlue1.T0F TTRT0L3

theorem base_ok : baseCheckB 128 6 bp bc bT true = true := by decide +kernel

theorem one_ok : Nat.ble (bp.t0.rp + bp.t0.rq + bp.h * 2 ^ bp.k) (2 ^ 128) = true := by decide +kernel

theorem len_ok : classes.length = 120 := by decide +kernel

end C41case1T0.Box_N1600w64T1664h128m
