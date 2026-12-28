import K18P2.W.c10168b00w00_c0

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

/-! K18P2.W.c10168b00w00 (p2g13, gen_purewin_p2g13_v1 = copy of hpH2E3h1 gen_purewin_shard_v3): pure hR window on the box c10168_b00w00 = (H2CellHRMix.QBox (77/1024 : ℚ) (39/512 : ℚ) (129/512 : ℚ) (65/256 : ℚ)), 1 cells (each H2WallLeaf.hrOut_box_pure in its
cell module, cone sub-trees in shard modules), glued by H2CellHRMix.hrOut_split_x / _y. Same statement as gen_winbatch's pure windows. -/

noncomputable section

namespace K18P2.W.c10168b00w00

theorem hR_window (h1 : ℝ) (hh1 : 0 < h1) (U : Set ((ℝ × ℝ) × (Fin 7 → ℂ)))
    : H2CellHRMix.HROut (H2CellHRMix.QBox (77/1024 : ℚ) (39/512 : ℚ) (129/512 : ℚ) (65/256 : ℚ)) U :=
  (K18P2.W.c10168b00w00_c0.leaf U)

end K18P2.W.c10168b00w00

end

#print axioms K18P2.W.c10168b00w00.hR_window
