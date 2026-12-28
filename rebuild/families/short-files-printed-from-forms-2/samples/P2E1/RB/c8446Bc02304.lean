import E1FK.T.c8446Bc02304.Pieces
import HpH2R.Fb8446.C0
import H2E1FKP0_000
import P1CLS5.Esc.KitMonoV1
import H2Pkg2AsmV1
import H2CellHRMixV1
import H2TubeRouteDV3

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! P2E1.RB.c8446Bc02304 (p2asmE1, py/gen_rb_esc_v1.py): the route-B fold node c8446B_c02304 as an `H2Pkg2AsmV1.EscCell` on its box
x2 in [9/128, 2305/32768], x3 in [70519/32768, 70535/32768]: pieces = hpH2P2's REST tubes of `HpH2R.Fb8446.C0.cell_RfB` (fold pair skipped; box mono) ++ [e1ChartFold1's
`E1FK.T.c8446Bc02304.piece` (pf80)]; hR = hpH2's slot-free `H2E1FKP0_000.hR_c8446Bc02304` through `H2CellHRMix.escHR_of_hrOut`.  Standard axioms only.
HELD (package 2). -/

noncomputable section

namespace P2E1.RB.c8446Bc02304

open Set Complex HpureF7PersistBridge L8B.Persist

theorem scR80 : HpureTM3SoundV3.scR = (1208925819614629174706176 : ℝ) := by norm_num [HpureTM3SoundV3.scR, L8B.F1.Iv.SC]

/-- e1ChartFold1's fold-node piece -/
abbrev P : Set ((ℝ × ℝ) × (Fin 7 → ℂ)) := E1FK.T.c8446Bc02304.piece

/-- the fold-node piece on the node box (rational form) -/
theorem foldFacts : HpZ1.StripCellKitV1.PieceFacts ((9/128 : ℚ) : ℝ) ((2305/32768 : ℚ) : ℝ) ((70519/32768 : ℚ) : ℝ) ((70535/32768 : ℚ) : ℝ) P := by
  have h := E1FK.T.c8446Bc02304.pf80
  have f0 : ((85002596691653613846528 : Int) : ℝ) / HpureTM3SoundV3.scR = ((9/128 : ℚ) : ℝ) := by rw [scR80]; norm_num
  have f1 : ((85039490179801032949760 : Int) : ℝ) / HpureTM3SoundV3.scR = ((2305/32768 : ℚ) : ℝ) := by rw [scR80]; norm_num
  have f2 : ((2601691890667847740817408 : Int) : ℝ) / HpureTM3SoundV3.scR = ((70519/32768 : ℚ) : ℝ) := by rw [scR80]; norm_num
  have f3 : ((2602282186478206446469120 : Int) : ℝ) / HpureTM3SoundV3.scR = ((70535/32768 : ℚ) : ℝ) := by rw [scR80]; norm_num
  rw [f0, f1, f2, f3] at h
  exact h

theorem box_eq : HpH2R.Fb8446.C0.cell_RfB.box = HpH2R.Fb8446.C0.box_RfB := rfl

/-- REST tube facts on the node box (box mono from the REST cell box) -/
theorem restFacts (V : Set ((ℝ × ℝ) × (Fin 7 → ℂ))) (hV : V ∈ HpG354L.TubeMasterV1.mixTubes HpH2R.Fb8446.C0.cell_RfB) :
    HpZ1.StripCellKitV1.PieceFacts ((9/128 : ℚ) : ℝ) ((2305/32768 : ℚ) : ℝ) ((70519/32768 : ℚ) : ℝ) ((70535/32768 : ℚ) : ℝ) V := by
  have h := H2TubeRouteDV3.kitFacts_of_validTubeIS (HpG354L.TubeMasterV1.mixTubes_valid _ V hV)
  rw [box_eq] at h
  refine P1CLS5.Esc.KitMonoV1.pieceFacts_mono h ?_ ?_ ?_ ?_ <;> (rw [scR80]; norm_num [HpH2R.Fb8446.C0.box_RfB])

/-- pieces of the node: REST tubes ++ [fold-node piece] -/
noncomputable def pieces : List (Set ((ℝ × ℝ) × (Fin 7 → ℂ))) :=
  HpG354L.TubeMasterV1.mixTubes HpH2R.Fb8446.C0.cell_RfB ++ [P]

theorem hR : ∃ R : ℝ, ∀ x ∈ Icc ((9/128 : ℚ) : ℝ) ((2305/32768 : ℚ) : ℝ), ∀ y ∈ Icc ((70519/32768 : ℚ) : ℝ) ((70535/32768 : ℚ) : ℝ), ∀ z,
    IsZero2 HpureF7PersistBridge.F7_poly (x : ℂ) (y : ℂ) z →
    (((x, y), z) : (ℝ × ℝ) × (Fin 7 → ℂ)) ∉ H2RouteDCellV1.listUnion pieces → ‖z‖ ≤ R :=
  H2CellHRMix.escHR_of_hrOut pieces (H2E1FKP0_000.hR_c8446Bc02304 (H2RouteDCellV1.listUnion pieces)) (subset_refl _)

/-- **the route-B fold-node escape cell c8446B_c02304** -/
noncomputable def esc : H2Pkg2AsmV1.EscCell where
  ax := ((9/128 : ℚ) : ℝ)
  bx := ((2305/32768 : ℚ) : ℝ)
  ay := ((70519/32768 : ℚ) : ℝ)
  by_ := ((70535/32768 : ℚ) : ℝ)
  pieces := pieces
  hP := fun V hV => by
    rcases List.mem_append.mp hV with hV | hV
    · exact restFacts V hV
    · rw [List.mem_singleton.mp hV]; exact foldFacts
  hR := hR

end P2E1.RB.c8446Bc02304

end

#print axioms P2E1.RB.c8446Bc02304.esc
