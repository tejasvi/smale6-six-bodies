import P2G18Win_x8218q11q00s13_c0

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

/-! P2G18Win_x8218q11q00s13 (hpH2E3h1, gen_purewin_shard_v3): pure hR window on the box x8218q11q00s13 = (H2CellHRMix.QBox (105/64 : ℚ) (53/32 : ℚ) (219/64 : ℚ) (55/16 : ℚ)), 1 cells (each H2WallLeaf.hrOut_box_pure in its
cell module, cone sub-trees in shard modules), glued by H2CellHRMix.hrOut_split_x / _y. Same statement as gen_winbatch's pure windows. -/

noncomputable section

namespace P2G18Win_x8218q11q00s13

theorem hR_window (h1 : ℝ) (hh1 : 0 < h1) (U : Set ((ℝ × ℝ) × (Fin 7 → ℂ)))
    : H2CellHRMix.HROut (H2CellHRMix.QBox (105/64 : ℚ) (53/32 : ℚ) (219/64 : ℚ) (55/16 : ℚ)) U :=
  (P2G18Win_x8218q11q00s13_c0.leaf U)

end P2G18Win_x8218q11q00s13

end

#print axioms P2G18Win_x8218q11q00s13.hR_window
