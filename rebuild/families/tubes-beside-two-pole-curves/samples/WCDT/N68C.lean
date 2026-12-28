import WCDT.L68n1
import WCDT.L68n2
import WCDT.L68n3
import WCDT.L68n4

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

/-! # WCDT.N68C (wcdFold1 tube/py/leaf_noring_v1.py, 2026-12-24): leaf 68, branch 3, class 2, t in [1 / 4096, 1 / 256], mu in [21/128, 15/32], OUTSIDE the ordinary boxes of the list `boxes`: cover and root from the INNER tiles around the pole curve alone -/

namespace WCDT.N68C

open MIXC K03HG.Count T85BP1 C143L1 GBQ1E1C RCLOC A2FL2.KT A2FL2.KR A2FL2.RS WCDT.TT WCDT.T68 WCDT.TD3 A2FB1.PF

/-- the row box `(t, mu, lam)`, `t = 1 / rho2`, `mu = rho2 - rho3`, `lam = rho2 (1 - tau)` -/
def box : DBox := box68c (1 / 4096) (1 / 256)

/-- the ordinary boxes: C68R, C68T, C68L -/
def boxes : List DBox := [WCDT.PoleBoxesV1.C68R, WCDT.PoleBoxesV1.C68T, WCDT.PoleBoxesV1.C68L]

/-- the tiles of the row -/
noncomputable def tiles (Wc : ℝ → ℝ → Prop) (Cell : ℝ → ℝ → ℝ → Prop) (hU : A2FL2.K2H7.UniqB Wc 2 FAM68 3 Cell) : List WDL1.TileU :=
  WCDT.L68n1.tiles Wc Cell hU ++ (WCDT.L68n2.tiles Wc Cell hU ++ (WCDT.L68n3.tiles Wc Cell hU ++ (WCDT.L68n4.tiles Wc Cell hU)))

/-- **the inner tiles cover the branch on every cell inside the row box and outside the ordinary boxes** -/
theorem covT (Wc : ℝ → ℝ → Prop) (Cell : ℝ → ℝ → ℝ → Prop) (hU : A2FL2.K2H7.UniqB Wc 2 FAM68 3 Cell) (hCell : ∀ ρ2 ρ3 τ : ℝ, Cell ρ2 ρ3 τ → InDBox box ρ2 ρ3 τ)
    (hO : ∀ ρ2 ρ3 τ : ℝ, Cell ρ2 ρ3 τ → ∀ B ∈ boxes, ¬ InDBox B ρ2 ρ3 τ) : A2FL2.K2H.BranchCovU Wc 2 FAM68 3 Cell (tiles Wc Cell hU) := by
  refine covU_of_points (fun q τ h2 h3 hC up => ?_)
  have hb := hCell _ _ _ hC
  have no := hO _ _ _ hC
  rcases le_total (1 / q.rho2) ((1 / 2048 : ℚ) : ℝ) with k0 | k0
  · exact regU_mono (fun T hT => List.mem_append_left _ hT) (WCDT.L68n1.take Wc Cell hU h2 hC ⟨hb.1, k0, hb.2.2⟩ (no _ (mem_at _ 0 _ rfl)) (no _ (mem_at _ 1 _ rfl)) (no _ (mem_at _ 2 _ rfl)) up)
  · rcases le_total (1 / q.rho2) ((1 / 1024 : ℚ) : ℝ) with k1 | k1
    · exact regU_mono (fun T hT => List.mem_append_right _ (List.mem_append_left _ hT)) (WCDT.L68n2.take Wc Cell hU h2 hC ⟨k0, k1, hb.2.2⟩ (no _ (mem_at _ 0 _ rfl)) (no _ (mem_at _ 1 _ rfl)) (no _ (mem_at _ 2 _ rfl)) up)
    · rcases le_total (1 / q.rho2) ((1 / 512 : ℚ) : ℝ) with k2 | k2
      · exact regU_mono (fun T hT => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hT))) (WCDT.L68n3.take Wc Cell hU h2 hC ⟨k1, k2, hb.2.2⟩ (no _ (mem_at _ 0 _ rfl)) (no _ (mem_at _ 1 _ rfl)) (no _ (mem_at _ 2 _ rfl)) up)
      · exact regU_mono (fun T hT => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (hT)))) (WCDT.L68n4.take Wc Cell hU h2 hC ⟨k2, hb.2.1, hb.2.2⟩ (no _ (mem_at _ 0 _ rfl)) (no _ (mem_at _ 1 _ rfl)) (no _ (mem_at _ 2 _ rfl)) up)

/-- **the branch has a root at every point of the row box outside the ordinary boxes** (on the curve there is a root but no finite lift) -/
theorem exT {ρ2 ρ3 τ : ℝ} (h2 : 0 < ρ2) (h3 : 0 < ρ3) (hb : InDBox box ρ2 ρ3 τ) (no : ∀ B ∈ boxes, ¬ InDBox B ρ2 ρ3 τ) :
    ∃ a : ℂ, quartV (wt 2 τ).1 (wt 2 τ).2.1 (wt 2 τ).2.2 (ρ2 : ℂ) (ρ3 : ℂ) a = 0 ∧ FAM68 3 ρ2 ρ3 τ a := by
  rcases le_total (1 / ρ2) ((1 / 2048 : ℚ) : ℝ) with k0 | k0
  · exact WCDT.L68n1.ex h2 h3 ⟨hb.1, k0, hb.2.2⟩ (no _ (mem_at _ 0 _ rfl)) (no _ (mem_at _ 1 _ rfl)) (no _ (mem_at _ 2 _ rfl))
  · rcases le_total (1 / ρ2) ((1 / 1024 : ℚ) : ℝ) with k1 | k1
    · exact WCDT.L68n2.ex h2 h3 ⟨k0, k1, hb.2.2⟩ (no _ (mem_at _ 0 _ rfl)) (no _ (mem_at _ 1 _ rfl)) (no _ (mem_at _ 2 _ rfl))
    · rcases le_total (1 / ρ2) ((1 / 512 : ℚ) : ℝ) with k2 | k2
      · exact WCDT.L68n3.ex h2 h3 ⟨k1, k2, hb.2.2⟩ (no _ (mem_at _ 0 _ rfl)) (no _ (mem_at _ 1 _ rfl)) (no _ (mem_at _ 2 _ rfl))
      · exact WCDT.L68n4.ex h2 h3 ⟨k2, hb.2.1, hb.2.2⟩ (no _ (mem_at _ 0 _ rfl)) (no _ (mem_at _ 1 _ rfl)) (no _ (mem_at _ 2 _ rfl))

end WCDT.N68C

#print axioms WCDT.N68C.covT
#print axioms WCDT.N68C.exT
