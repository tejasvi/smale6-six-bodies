import H2CMXe3r4_c6067t32_c0

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

/-! H2CMXe3r4_c6067t32 (hpH2E3h1, gen_purewin_shard_v2): pure hR window on the box c6067_t32 = (H2CellHRMix.QBox (7/16 : ℚ) (1/2 : ℚ) (59/8 : ℚ) (119/16 : ℚ)), 1 cells (each H2WallLeaf.hrOut_box_pure in its
cell module, cone sub-trees in shard modules), glued by H2CellHRMix.hrOut_split_x / _y. Same statement as gen_winbatch's pure windows. -/

noncomputable section

namespace H2CMXe3r4_c6067t32

theorem hR_window (h1 : ℝ) (hh1 : 0 < h1) (U : Set ((ℝ × ℝ) × (Fin 7 → ℂ)))
    : H2CellHRMix.HROut (H2CellHRMix.QBox (7/16 : ℚ) (1/2 : ℚ) (59/8 : ℚ) (119/16 : ℚ)) U :=
  (H2CMXe3r4_c6067t32_c0.leaf U)

end H2CMXe3r4_c6067t32

end

#print axioms H2CMXe3r4_c6067t32.hR_window
