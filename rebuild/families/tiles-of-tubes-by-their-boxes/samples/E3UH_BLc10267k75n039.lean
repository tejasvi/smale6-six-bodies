import E3UWinKit2_e3union1
import E3U_BLc10267k75n039
import AL2E3BBLc10267k75n039V1

set_option autoImplicit false

/-! E3UH_BLc10267k75n039 (e3union1, py/e3u_heu3_emit_v2.py): the E3 escape slot `hEU3` of union node BLc10267k75n039 over x2 in [295/4096, 37/512], x3 in [7913/32768, 4005/16384]
for hpH2's `hR_outside_of_pieces4` two-slot leaves: every `((p.1, p.2), e3chartMap h Y)` with `p` in the node box, `0 < |h| <= h1 <= 1 / 16`
(the strip square half-width) and `Y ∈ AL2E3BBLc10267k75n039V1.K3R` lies in `E3U_BLc10267k75n039.piece`.  Standard axioms only. -/

noncomputable section

namespace E3UH_BLc10267k75n039

open Complex HpureE3Zone2 WallE1 AL2E3ZP AL2E3ZPSound AL2E3Glue E3UWinKit

theorem hEU3 (h1 : ℝ) (hle : h1 ≤ 1 / 16) : ∀ p ∈ DBox (295 / 4096 : ℝ) (37 / 512 : ℝ) (7913 / 32768 : ℝ) (4005 / 16384 : ℝ), ∀ (h : ℂ) (Y : Fin 6 → ℂ), h ≠ 0 → ‖h‖ ≤ h1 →
    Y ∈ AL2E3BBLc10267k75n039V1.K3R → ((p.1, p.2), H2E3ChartV1.e3chartMap h Y) ∈ E3U_BLc10267k75n039.piece := by
  intro p _ h Y hh0 hn hY
  refine Or.inl ⟨h, Y, hh0, ?_, hY, rfl⟩
  rw [E3U_BLc10267k75n039.hB_eq]
  exact mem_rect_of_norm16 (le_trans hn hle)

end E3UH_BLc10267k75n039

end

#print axioms E3UH_BLc10267k75n039.hEU3
#print axioms AL2E3BBLc10267k75n039V1.hE3_V4
