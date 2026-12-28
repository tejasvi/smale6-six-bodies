import H2CMXhrJ_HV0001r2_c0

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

/-! H2CMXhrJ_HV0001r2 (hpH2E3h1, gen_purewin_shard_v3): pure hR window on the box HV0001r2 = (H2CellHRMix.QBox (71/128 : ℚ) (4545/8192 : ℚ) (13/8 : ℚ) (6987724529/4294967296 : ℚ)), 1 cells (each H2WallLeaf.hrOut_box_pure in its
cell module, cone sub-trees in shard modules), glued by H2CellHRMix.hrOut_split_x / _y. Same statement as gen_winbatch's pure windows. -/

noncomputable section

namespace H2CMXhrJ_HV0001r2

theorem hR_window (h1 : ℝ) (hh1 : 0 < h1) (U : Set ((ℝ × ℝ) × (Fin 7 → ℂ)))
    : H2CellHRMix.HROut (H2CellHRMix.QBox (71/128 : ℚ) (4545/8192 : ℚ) (13/8 : ℚ) (6987724529/4294967296 : ℚ)) U :=
  (H2CMXhrJ_HV0001r2_c0.leaf U)

end H2CMXhrJ_HV0001r2

end

#print axioms H2CMXhrJ_HV0001r2.hR_window
