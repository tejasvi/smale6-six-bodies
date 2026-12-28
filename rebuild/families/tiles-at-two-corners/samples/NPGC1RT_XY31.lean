import TTRRow5.XYD.MainV2
import NPGC1RB_d1y31_00_0_F
import NPGC1RB_d1y31_00_1_F
import NPGC1RB_d1y31_00_2_F
import NPGC1RB_d1y31_00_3_F
import NPGC1RB_d1y31_01_0_F
import NPGC1RB_d1y31_01_1_F
import NPGC1RB_d1y31_01_2_F
import NPGC1RB_d1y31_01_3_F
import NPGC1RB_xM31_yP31_020_F
import NPGC1RB_xM31_yP31_021_F
import NPGC1RB_xM31_yP31_022_F
import NPGC1RB_xM31_yP31_023_F
import NPGC1RB_xM31_yP31_030_F
import NPGC1RB_xM31_yP31_031_F
import NPGC1RB_xM31_yP31_032_F
import NPGC1RB_xM31_yP31_033_F
import NPGC1RB_d1y31_10_r_F
import NPGC1RB_d1y31_11_r_F
import NPGC1RB_xM31_yP31_12_F
import NPGC1RB_xM31_yP31_13_F
import NPGC1RB_xM31_yP31_20_F
import NPGC1RB_xM31_yP31_21_F
import NPGC1RB_xM31_yP31_22_F
import NPGC1RB_xM31_yP31_23_F
import NPGC1RB_xM31_yP31_30_F
import NPGC1RB_xM31_yP31_31_F
import NPGC1RB_xM31_yP31_32_F
import NPGC1RB_xM31_yP31_33_F

set_option autoImplicit false

namespace NPGC1RT_XY31

open TTRRow5.XYD R147KTTRW.C1NKB

set_option maxRecDepth 100000 in
theorem tile_C1XY_xM31_yP31_h5_covered : BoxCovered1 C1Chart.XY (-31 / 32 : Real) (31 / 32 : Real) (1 / 32) (1 / 32) :=
  (bc_boxes (r2 := (1 / 64 : Real)) (x0 := (-63 / 64 : Real)) (x1 := (-61 / 64 : Real)) (y0 := (61 / 64 : Real)) (y1 := (63 / 64 : Real)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (bc_boxes (r2 := (1 / 128 : Real)) (x0 := (-127 / 128 : Real)) (x1 := (-125 / 128 : Real)) (y0 := (121 / 128 : Real)) (y1 := (123 / 128 : Real)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (bc_boxes (r2 := (1 / 256 : Real)) (x0 := (-255 / 256 : Real)) (x1 := (-253 / 256 : Real)) (y0 := (241 / 256 : Real)) (y1 := (243 / 256 : Real)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) NPGC1RB_d1y31_00_0.box NPGC1RB_d1y31_00_1.box NPGC1RB_d1y31_00_2.box NPGC1RB_d1y31_00_3.box) (bc_boxes (r2 := (1 / 256 : Real)) (x0 := (-255 / 256 : Real)) (x1 := (-253 / 256 : Real)) (y0 := (245 / 256 : Real)) (y1 := (247 / 256 : Real)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) NPGC1RB_d1y31_01_0.box NPGC1RB_d1y31_01_1.box NPGC1RB_d1y31_01_2.box NPGC1RB_d1y31_01_3.box) (bc_boxes (r2 := (1 / 256 : Real)) (x0 := (-251 / 256 : Real)) (x1 := (-249 / 256 : Real)) (y0 := (241 / 256 : Real)) (y1 := (243 / 256 : Real)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) NPGC1RB_xM31_yP31_020.box NPGC1RB_xM31_yP31_021.box NPGC1RB_xM31_yP31_022.box NPGC1RB_xM31_yP31_023.box) (bc_boxes (r2 := (1 / 256 : Real)) (x0 := (-251 / 256 : Real)) (x1 := (-249 / 256 : Real)) (y0 := (245 / 256 : Real)) (y1 := (247 / 256 : Real)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) NPGC1RB_xM31_yP31_030.box NPGC1RB_xM31_yP31_031.box NPGC1RB_xM31_yP31_032.box NPGC1RB_xM31_yP31_033.box)) (bc_boxes (r2 := (1 / 128 : Real)) (x0 := (-127 / 128 : Real)) (x1 := (-125 / 128 : Real)) (y0 := (125 / 128 : Real)) (y1 := (127 / 128 : Real)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) NPGC1RB_d1y31_10_r.box NPGC1RB_d1y31_11_r.box NPGC1RB_xM31_yP31_12.box NPGC1RB_xM31_yP31_13.box) (bc_boxes (r2 := (1 / 128 : Real)) (x0 := (-123 / 128 : Real)) (x1 := (-121 / 128 : Real)) (y0 := (121 / 128 : Real)) (y1 := (123 / 128 : Real)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) NPGC1RB_xM31_yP31_20.box NPGC1RB_xM31_yP31_21.box NPGC1RB_xM31_yP31_22.box NPGC1RB_xM31_yP31_23.box) (bc_boxes (r2 := (1 / 128 : Real)) (x0 := (-123 / 128 : Real)) (x1 := (-121 / 128 : Real)) (y0 := (125 / 128 : Real)) (y1 := (127 / 128 : Real)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) NPGC1RB_xM31_yP31_30.box NPGC1RB_xM31_yP31_31.box NPGC1RB_xM31_yP31_32.box NPGC1RB_xM31_yP31_33.box))

end NPGC1RT_XY31

#print axioms NPGC1RT_XY31.tile_C1XY_xM31_yP31_h5_covered
