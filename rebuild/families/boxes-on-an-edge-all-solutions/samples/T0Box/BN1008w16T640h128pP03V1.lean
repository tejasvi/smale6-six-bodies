import T0Box.BN1008w16T640h128pDataV1

set_option maxHeartbeats 0

/-! T0Box.BN1008w16T640h128pP03V1 (ttrT0Lean3 py/t0lean_v3.py, 2026-12-23): Case-1 XT t = 0 end-kit box x = -63/512 +- 1/512, t = 1 * (5/64 +- 1/64); P 128, K 6 -/

namespace TTRT0L3.Box_N1008w16T640h128p

open TTR41CX.T1 TTREnd1 TTRGlue1.T0F TTRT0L3

theorem c030_ok : checkCC2 128 6 3 (devT bp) bT false c030 = true := by decide +kernel

theorem c031_ok : checkCC2 128 6 3 (devT bp) bT false c031 = true := by decide +kernel

theorem c032_ok : checkCC2 128 6 3 (devT bp) bT false c032 = true := by decide +kernel

theorem c033_ok : checkCC2 128 6 3 (devT bp) bT false c033 = true := by decide +kernel

theorem c034_ok : checkCC2 128 6 3 (devT bp) bT false c034 = true := by decide +kernel

theorem c035_ok : checkCC2 128 6 3 (devT bp) bT false c035 = true := by decide +kernel

theorem c036_ok : checkCC2 128 6 3 (devT bp) bT false c036 = true := by decide +kernel

theorem c037_ok : checkCC2 128 6 3 (devT bp) bT false c037 = true := by decide +kernel

theorem c038_ok : checkCC2 128 6 3 (devT bp) bT false c038 = true := by decide +kernel

theorem c039_ok : checkCC2 128 6 3 (devT bp) bT false c039 = true := by decide +kernel

theorem cl03_ok : ∀ c ∈ cl03, ∃ K Kd, checkCC2 128 K Kd (devT bp) bT false c = true := by
  intro c hc
  simp only [cl03, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨6, 3, c030_ok⟩
  · exact ⟨6, 3, c031_ok⟩
  · exact ⟨6, 3, c032_ok⟩
  · exact ⟨6, 3, c033_ok⟩
  · exact ⟨6, 3, c034_ok⟩
  · exact ⟨6, 3, c035_ok⟩
  · exact ⟨6, 3, c036_ok⟩
  · exact ⟨6, 3, c037_ok⟩
  · exact ⟨6, 3, c038_ok⟩
  · exact ⟨6, 3, c039_ok⟩

end TTRT0L3.Box_N1008w16T640h128p
