import H2CMXhrB3_c6067g02x01_c0
import H2CMXhrB3_c6067g02x01_c1
import H2CMXhrB3_c6067g02x01_c2
import H2CMXhrB3_c6067g02x01_c3
import H2CMXhrB3_c6067g02x01_c4
import H2CMXhrB3_c6067g02x01_c5
import H2CMXhrB3_c6067g02x01_c6
import H2CMXhrB3_c6067g02x01_c7
import H2CMXhrB3_c6067g02x01_c8
import H2CMXhrB3_c6067g02x01_c9
import H2CMXhrB3_c6067g02x01_c10
import H2CMXhrB3_c6067g02x01_c11
import H2CMXhrB3_c6067g02x01_c12
import H2CMXhrB3_c6067g02x01_c13
import H2CMXhrB3_c6067g02x01_c14
import H2CMXhrB3_c6067g02x01_c15
import H2CMXhrB3_c6067g02x01_c16
import H2CMXhrB3_c6067g02x01_c17
import H2CMXhrB3_c6067g02x01_c18
import H2CMXhrB3_c6067g02x01_c19
import H2CMXhrB3_c6067g02x01_c20
import H2CMXhrB3_c6067g02x01_c21
import H2CMXhrB3_c6067g02x01_c22
import H2CMXhrB3_c6067g02x01_c23
import H2CMXhrB3_c6067g02x01_c24
import H2CMXhrB3_c6067g02x01_c25
import H2CMXhrB3_c6067g02x01_c26
import H2CMXhrB3_c6067g02x01_c27
import H2CMXhrB3_c6067g02x01_c28
import H2CMXhrB3_c6067g02x01_c29
import H2CMXhrB3_c6067g02x01_c30
import H2CMXhrB3_c6067g02x01_c31
import H2CMXhrB3_c6067g02x01_c32
import H2CMXhrB3_c6067g02x01_c33
import H2CMXhrB3_c6067g02x01_c34
import H2CMXhrB3_c6067g02x01_c35
import H2CMXhrB3_c6067g02x01_c36
import H2CMXhrB3_c6067g02x01_c37
import H2CMXhrB3_c6067g02x01_c38
import H2CMXhrB3_c6067g02x01_c39
import H2CMXhrB3_c6067g02x01_c40
import H2CMXhrB3_c6067g02x01_c41
import H2CMXhrB3_c6067g02x01_c42
import H2CMXhrB3_c6067g02x01_c43
import H2CMXhrB3_c6067g02x01_c44
import H2CMXhrB3_c6067g02x01_c45
import H2CMXhrB3_c6067g02x01_c46
import H2CMXhrB3_c6067g02x01_c47
import H2CMXhrB3_c6067g02x01_c48
import H2CMXhrB3_c6067g02x01_c49
import H2CMXhrB3_c6067g02x01_c50
import H2CMXhrB3_c6067g02x01_c51

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

/-! H2CMXhrB3_c6067g02x01 (hpH2E3h1, gen_purewin_shard_v3): pure hR window on the box c6067g02x01 = (H2CellHRMix.QBox (3/8 : ℚ) (7/16 : ℚ) (117/16 : ℚ) (59/8 : ℚ)), 52 cells (each H2WallLeaf.hrOut_box_pure in its
cell module, cone sub-trees in shard modules), glued by H2CellHRMix.hrOut_split_x / _y. Same statement as gen_winbatch's pure windows. -/

noncomputable section

namespace H2CMXhrB3_c6067g02x01

theorem hR_window (h1 : ℝ) (hh1 : 0 < h1) (U : Set ((ℝ × ℝ) × (Fin 7 → ℂ)))
    : H2CellHRMix.HROut (H2CellHRMix.QBox (3/8 : ℚ) (7/16 : ℚ) (117/16 : ℚ) (59/8 : ℚ)) U :=
  (H2CellHRMix.hrOut_split_x (13/32 : ℚ) (H2CMXhrB3_c6067g02x01_c0.leaf U) (H2CellHRMix.hrOut_split_x (27/64 : ℚ) (H2CMXhrB3_c6067g02x01_c1.leaf U) (H2CellHRMix.hrOut_split_y (235/32 : ℚ) (H2CellHRMix.hrOut_split_x (55/128 : ℚ) (H2CellHRMix.hrOut_split_y (469/64 : ℚ) (H2CellHRMix.hrOut_split_x (109/256 : ℚ) (H2CellHRMix.hrOut_split_y (937/128 : ℚ) (H2CellHRMix.hrOut_split_x (217/512 : ℚ) (H2CMXhrB3_c6067g02x01_c2.leaf U) (H2CellHRMix.hrOut_split_y (1873/256 : ℚ) (H2CellHRMix.hrOut_split_x (435/1024 : ℚ) (H2CMXhrB3_c6067g02x01_c3.leaf U) (H2CMXhrB3_c6067g02x01_c4.leaf U)) (H2CellHRMix.hrOut_split_x (435/1024 : ℚ) (H2CMXhrB3_c6067g02x01_c5.leaf U) (H2CMXhrB3_c6067g02x01_c6.leaf U)))) (H2CellHRMix.hrOut_split_x (217/512 : ℚ) (H2CMXhrB3_c6067g02x01_c7.leaf U) (H2CellHRMix.hrOut_split_y (1875/256 : ℚ) (H2CellHRMix.hrOut_split_x (435/1024 : ℚ) (H2CMXhrB3_c6067g02x01_c8.leaf U) (H2CMXhrB3_c6067g02x01_c9.leaf U)) (H2CellHRMix.hrOut_split_x (435/1024 : ℚ) (H2CMXhrB3_c6067g02x01_c10.leaf U) (H2CMXhrB3_c6067g02x01_c11.leaf U))))) (H2CMXhrB3_c6067g02x01_c12.leaf U)) (H2CellHRMix.hrOut_split_x (109/256 : ℚ) (H2CellHRMix.hrOut_split_y (939/128 : ℚ) (H2CellHRMix.hrOut_split_x (217/512 : ℚ) (H2CMXhrB3_c6067g02x01_c13.leaf U) (H2CellHRMix.hrOut_split_y (1877/256 : ℚ) (H2CellHRMix.hrOut_split_x (435/1024 : ℚ) (H2CMXhrB3_c6067g02x01_c14.leaf U) (H2CMXhrB3_c6067g02x01_c15.leaf U)) (H2CellHRMix.hrOut_split_x (435/1024 : ℚ) (H2CMXhrB3_c6067g02x01_c16.leaf U) (H2CMXhrB3_c6067g02x01_c17.leaf U)))) (H2CellHRMix.hrOut_split_x (217/512 : ℚ) (H2CMXhrB3_c6067g02x01_c18.leaf U) (H2CellHRMix.hrOut_split_y (1879/256 : ℚ) (H2CellHRMix.hrOut_split_x (435/1024 : ℚ) (H2CMXhrB3_c6067g02x01_c19.leaf U) (H2CMXhrB3_c6067g02x01_c20.leaf U)) (H2CellHRMix.hrOut_split_x (435/1024 : ℚ) (H2CMXhrB3_c6067g02x01_c21.leaf U) (H2CMXhrB3_c6067g02x01_c22.leaf U))))) (H2CMXhrB3_c6067g02x01_c23.leaf U))) (H2CMXhrB3_c6067g02x01_c24.leaf U)) (H2CellHRMix.hrOut_split_x (55/128 : ℚ) (H2CellHRMix.hrOut_split_y (471/64 : ℚ) (H2CellHRMix.hrOut_split_x (109/256 : ℚ) (H2CellHRMix.hrOut_split_y (941/128 : ℚ) (H2CellHRMix.hrOut_split_x (217/512 : ℚ) (H2CMXhrB3_c6067g02x01_c25.leaf U) (H2CellHRMix.hrOut_split_y (1881/256 : ℚ) (H2CellHRMix.hrOut_split_x (435/1024 : ℚ) (H2CMXhrB3_c6067g02x01_c26.leaf U) (H2CMXhrB3_c6067g02x01_c27.leaf U)) (H2CellHRMix.hrOut_split_x (435/1024 : ℚ) (H2CMXhrB3_c6067g02x01_c28.leaf U) (H2CMXhrB3_c6067g02x01_c29.leaf U)))) (H2CellHRMix.hrOut_split_x (217/512 : ℚ) (H2CMXhrB3_c6067g02x01_c30.leaf U) (H2CellHRMix.hrOut_split_y (1883/256 : ℚ) (H2CellHRMix.hrOut_split_x (435/1024 : ℚ) (H2CMXhrB3_c6067g02x01_c31.leaf U) (H2CMXhrB3_c6067g02x01_c32.leaf U)) (H2CellHRMix.hrOut_split_x (435/1024 : ℚ) (H2CMXhrB3_c6067g02x01_c33.leaf U) (H2CMXhrB3_c6067g02x01_c34.leaf U))))) (H2CMXhrB3_c6067g02x01_c35.leaf U)) (H2CellHRMix.hrOut_split_x (109/256 : ℚ) (H2CellHRMix.hrOut_split_y (943/128 : ℚ) (H2CellHRMix.hrOut_split_x (217/512 : ℚ) (H2CMXhrB3_c6067g02x01_c36.leaf U) (H2CellHRMix.hrOut_split_y (1885/256 : ℚ) (H2CellHRMix.hrOut_split_x (435/1024 : ℚ) (H2CMXhrB3_c6067g02x01_c37.leaf U) (H2CMXhrB3_c6067g02x01_c38.leaf U)) (H2CellHRMix.hrOut_split_x (435/1024 : ℚ) (H2CMXhrB3_c6067g02x01_c39.leaf U) (H2CMXhrB3_c6067g02x01_c40.leaf U)))) (H2CellHRMix.hrOut_split_x (217/512 : ℚ) (H2CMXhrB3_c6067g02x01_c41.leaf U) (H2CellHRMix.hrOut_split_y (1887/256 : ℚ) (H2CellHRMix.hrOut_split_x (435/1024 : ℚ) (H2CMXhrB3_c6067g02x01_c42.leaf U) (H2CMXhrB3_c6067g02x01_c43.leaf U)) (H2CellHRMix.hrOut_split_x (435/1024 : ℚ) (H2CMXhrB3_c6067g02x01_c44.leaf U) (H2CMXhrB3_c6067g02x01_c45.leaf U))))) (H2CellHRMix.hrOut_split_y (943/128 : ℚ) (H2CMXhrB3_c6067g02x01_c46.leaf U) (H2CellHRMix.hrOut_split_x (219/512 : ℚ) (H2CellHRMix.hrOut_split_y (1887/256 : ℚ) (H2CMXhrB3_c6067g02x01_c47.leaf U) (H2CellHRMix.hrOut_split_x (437/1024 : ℚ) (H2CMXhrB3_c6067g02x01_c48.leaf U) (H2CMXhrB3_c6067g02x01_c49.leaf U))) (H2CMXhrB3_c6067g02x01_c50.leaf U))))) (H2CMXhrB3_c6067g02x01_c51.leaf U)))))

end H2CMXhrB3_c6067g02x01

end

#print axioms H2CMXhrB3_c6067g02x01.hR_window
