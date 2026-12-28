import C13W_c8909A00_c0

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

/-! C13W_c8909A00 (hpH2E3h1, gen_purewin_shard_v3): pure hR window on the box c8909A00 = (H2CellHRMix.QBox (1/1 : ℚ) (513/512 : ℚ) (6329/4096 : ℚ) (201/128 : ℚ)), 1 cells (each H2WallLeaf.hrOut_box_pure in its
cell module, cone sub-trees in shard modules), glued by H2CellHRMix.hrOut_split_x / _y. Same statement as gen_winbatch's pure windows. -/

noncomputable section

namespace C13W_c8909A00

theorem hR_window (h1 : ℝ) (hh1 : 0 < h1) (U : Set ((ℝ × ℝ) × (Fin 7 → ℂ)))
    : H2CellHRMix.HROut (H2CellHRMix.QBox (1/1 : ℚ) (513/512 : ℚ) (6329/4096 : ℚ) (201/128 : ℚ)) U :=
  (C13W_c8909A00_c0.leaf U)

end C13W_c8909A00

end

#print axioms C13W_c8909A00.hR_window
