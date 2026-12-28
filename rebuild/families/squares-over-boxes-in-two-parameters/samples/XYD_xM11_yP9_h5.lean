import TTRRow5.XYD.MainV2
import C41C1XYV7_C1XY_xM47_yP33_h7_Final
import C41C1XYV7_C1XY_xM95_yP69_h8_Final
import XYD_xM11_yP9_h5_011_F
import XYD_xM11_yP9_h5_012_F
import XYD_xM11_yP9_h5_013_F
import C41C1XYV7_C1XY_xM91_yP65_h8_Final
import XYD_xM11_yP9_h5_021_F
import C41C1XYV7_C1XY_xM89_yP65_h8_Final
import XYD_xM11_yP9_h5_023_F
import XYD_xM11_yP9_h5_03_F
import XYD_xM11_yP9_h5_1_F
import XYD_xM11_yP9_h5_2_F
import XYD_xM11_yP9_h5_3_F

set_option autoImplicit false

namespace TTRRow5.XYD.XYD_xM11_yP9_h5

open TTRRow5.XYD R147KTTRW.C1NKB

/-- change of the numerals of a box -/
theorem bcCast {a b r s a' b' r' s' : Real} (h : BoxCovered1 C1Chart.XY a b r s) (ha : a = a') (hb : b = b') (hr : r = r') (hs : s = s') : BoxCovered1 C1Chart.XY a' b' r' s' := by
  subst ha hb hr hs; exact h

theorem n01 : BoxCovered1 C1Chart.XY (-47 / 128) (35 / 128) (1 / 128) (1 / 128) :=
  (bc_boxes (r2 := (1 / 256)) (x0 := (-95 / 256)) (x1 := (-93 / 256)) (y0 := (69 / 256)) (y1 := (71 / 256)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (bcCast Smale6AllMasses.C41C1XYV7_C1XY_xM95_yP69_h8.Final.tile_C1XY_xM95_yP69_h8_covered (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    TTRRow5.XYD.XYD_xM11_yP9_h5_011.box
    TTRRow5.XYD.XYD_xM11_yP9_h5_012.box
    TTRRow5.XYD.XYD_xM11_yP9_h5_013.box)

theorem n02 : BoxCovered1 C1Chart.XY (-45 / 128) (33 / 128) (1 / 128) (1 / 128) :=
  (bc_boxes (r2 := (1 / 256)) (x0 := (-91 / 256)) (x1 := (-89 / 256)) (y0 := (65 / 256)) (y1 := (67 / 256)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (bcCast Smale6AllMasses.C41C1XYV7_C1XY_xM91_yP65_h8.Final.tile_C1XY_xM91_yP65_h8_covered (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    TTRRow5.XYD.XYD_xM11_yP9_h5_021.box
    (bcCast Smale6AllMasses.C41C1XYV7_C1XY_xM89_yP65_h8.Final.tile_C1XY_xM89_yP65_h8_covered (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    TTRRow5.XYD.XYD_xM11_yP9_h5_023.box)

theorem n0 : BoxCovered1 C1Chart.XY (-23 / 64) (17 / 64) (1 / 64) (1 / 64) :=
  (bc_boxes (r2 := (1 / 128)) (x0 := (-47 / 128)) (x1 := (-45 / 128)) (y0 := (33 / 128)) (y1 := (35 / 128)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (bcCast Smale6AllMasses.C41C1XYV7_C1XY_xM47_yP33_h7.Final.tile_C1XY_xM47_yP33_h7_covered (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    n01
    n02
    TTRRow5.XYD.XYD_xM11_yP9_h5_03.box)

theorem tile_C1XY_xM11_yP9_h5_covered : BoxCovered1 C1Chart.XY (-11 / 32) (9 / 32) (1 / 32) (1 / 32) :=
  (bc_boxes (r2 := (1 / 64)) (x0 := (-23 / 64)) (x1 := (-21 / 64)) (y0 := (17 / 64)) (y1 := (19 / 64)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    n0
    TTRRow5.XYD.XYD_xM11_yP9_h5_1.box
    TTRRow5.XYD.XYD_xM11_yP9_h5_2.box
    TTRRow5.XYD.XYD_xM11_yP9_h5_3.box)

end TTRRow5.XYD.XYD_xM11_yP9_h5

#print axioms TTRRow5.XYD.XYD_xM11_yP9_h5.tile_C1XY_xM11_yP9_h5_covered
