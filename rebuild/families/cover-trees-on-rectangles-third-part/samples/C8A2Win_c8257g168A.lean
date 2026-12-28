import C8A2Win_c8257g168A_c0

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

/-! C8A2Win_c8257g168A (hpH2E3h1, gen_purewin_shard_v3): pure hR window on the box c8257_g168A = (H2CellHRMix.QBox (181/128 : ℚ) (1449/1024 : ℚ) (11/4 : ℚ) (2819/1024 : ℚ)), 1 cells (each H2WallLeaf.hrOut_box_pure in its
cell module, cone sub-trees in shard modules), glued by H2CellHRMix.hrOut_split_x / _y. Same statement as gen_winbatch's pure windows. -/

noncomputable section

namespace C8A2Win_c8257g168A

theorem hR_window (h1 : ℝ) (hh1 : 0 < h1) (U : Set ((ℝ × ℝ) × (Fin 7 → ℂ)))
    : H2CellHRMix.HROut (H2CellHRMix.QBox (181/128 : ℚ) (1449/1024 : ℚ) (11/4 : ℚ) (2819/1024 : ℚ)) U :=
  (C8A2Win_c8257g168A_c0.leaf U)

end C8A2Win_c8257g168A

end

#print axioms C8A2Win_c8257g168A.hR_window
