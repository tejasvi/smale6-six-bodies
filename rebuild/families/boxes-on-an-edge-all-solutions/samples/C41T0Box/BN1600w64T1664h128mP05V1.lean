import C41T0Box.BN1600w64T1664h128mDataV1

set_option maxHeartbeats 0

/-! C41T0Box.BN1600w64T1664h128mP05V1 (ttrT0Lean3 py/t0lean_v3.py, 2026-12-23): Case-1 XT t = 0 end-kit box x = -25/128 +- 1/128, t = -1 * (13/64 +- 1/64); P 128, K 6 -/

namespace C41case1T0.Box_N1600w64T1664h128m

open TTR41CX.T1 TTREnd1 TTRGlue1.T0F TTRT0L3

theorem c050_ok : checkCC2 128 6 3 (devT bp) bT true c050 = true := by decide +kernel

theorem c051_ok : checkCC2 128 6 3 (devT bp) bT true c051 = true := by decide +kernel

theorem c052_ok : checkCC2 128 6 3 (devT bp) bT true c052 = true := by decide +kernel

theorem c053_ok : checkCC2 128 6 3 (devT bp) bT true c053 = true := by decide +kernel

theorem c054_ok : checkCC2 128 6 3 (devT bp) bT true c054 = true := by decide +kernel

theorem c055_ok : checkCC2 128 6 3 (devT bp) bT true c055 = true := by decide +kernel

theorem c056_ok : checkCC2 128 6 3 (devT bp) bT true c056 = true := by decide +kernel

theorem c057_ok : checkCC2 128 6 3 (devT bp) bT true c057 = true := by decide +kernel

theorem c058_ok : checkCC2 128 6 3 (devT bp) bT true c058 = true := by decide +kernel

theorem c059_ok : checkCC2 128 6 3 (devT bp) bT true c059 = true := by decide +kernel

theorem cl05_ok : ∀ c ∈ cl05, ∃ K Kd, checkCC2 128 K Kd (devT bp) bT true c = true := by
  intro c hc
  simp only [cl05, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨6, 3, c050_ok⟩
  · exact ⟨6, 3, c051_ok⟩
  · exact ⟨6, 3, c052_ok⟩
  · exact ⟨6, 3, c053_ok⟩
  · exact ⟨6, 3, c054_ok⟩
  · exact ⟨6, 3, c055_ok⟩
  · exact ⟨6, 3, c056_ok⟩
  · exact ⟨6, 3, c057_ok⟩
  · exact ⟨6, 3, c058_ok⟩
  · exact ⟨6, 3, c059_ok⟩

end C41case1T0.Box_N1600w64T1664h128m
