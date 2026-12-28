import T0Box.BN1008w16T640h128pDataV1

set_option maxHeartbeats 0

/-! T0Box.BN1008w16T640h128pBaseV1 (ttrT0Lean3 py/t0lean_v3.py, 2026-12-23): Case-1 XT t = 0 end-kit box x = -63/512 +- 1/512, t = 1 * (5/64 +- 1/64); P 128, K 6 -/

namespace TTRT0L3.Box_N1008w16T640h128p

open TTR41CX.T1 TTREnd1 TTRGlue1.T0F TTRT0L3

theorem base_ok : baseCheckB 128 6 bp bc bT false = true := by decide +kernel

theorem one_ok : Nat.ble (bp.t0.rp + bp.t0.rq + bp.h * 2 ^ bp.k) (2 ^ 128) = true := by decide +kernel

theorem len_ok : classes.length = 120 := by decide +kernel

end TTRT0L3.Box_N1008w16T640h128p
