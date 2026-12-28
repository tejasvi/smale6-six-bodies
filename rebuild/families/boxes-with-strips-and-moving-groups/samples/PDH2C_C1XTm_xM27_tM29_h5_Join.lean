import C41Case1XT_v1
import TTRFar1.CL3.LeafV3
import PDH2C_C1XTm_xM27_tM29_h5_xa_Final
import PDH2C_C1XTm_xM27_tM29_h5_p10_Final
import PDH2C_C1XTm_xM27_tM29_h5_p110_Final
import PDH2C_C1XTm_xM27_tM29_h5_p1110_Final
import PDH2C_C1XTm_xM27_tM29_h5_p11110_Final
import PDH2W_C1XTm_xM27_tM29_h5_w11111_Final
set_option maxRecDepth 100000
namespace PratDivH2.C6C.C1XTm_xM27_tM29_h5.Join
open TTR41CX.T1 R147KTTRW.C1NKB Smale6AllMasses.C41PfaffOps Smale6AllMasses.C41Case1XTOps Smale6AllMasses.C41Case1XT TTRFar1.CL3
open TTRFar1.CL2 (split_x split_y box_of_eq)

private theorem cov_1111 : BoxCovered1 C1Chart.XT ((-105 : Real) / (128 : Real)) ((-113 : Real) / (128 : Real)) ((1 : Real) / (128 : Real)) ((1 : Real) / (128 : Real)) :=
  split_x (box_of_eq PratDivH2.C6C.C1XTm_xM27_tM29_h5_p11110.Final.tile_C1XTm_xM27_tM29_h5_p11110_covered (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (box_of_eq PratDivH2.CWC.C1XTm_xM27_tM29_h5_w11111.Final.tile_C1XTm_xM27_tM29_h5_w11111_covered (by norm_num) (by norm_num) (by norm_num) (by norm_num))
private theorem cov_111 : BoxCovered1 C1Chart.XT ((-105 : Real) / (128 : Real)) ((-57 : Real) / (64 : Real)) ((1 : Real) / (128 : Real)) ((1 : Real) / (64 : Real)) :=
  split_y (box_of_eq PratDivH2.C6C.C1XTm_xM27_tM29_h5_p1110.Final.tile_C1XTm_xM27_tM29_h5_p1110_covered (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (box_of_eq cov_1111 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
private theorem cov_11 : BoxCovered1 C1Chart.XT ((-53 : Real) / (64 : Real)) ((-57 : Real) / (64 : Real)) ((1 : Real) / (64 : Real)) ((1 : Real) / (64 : Real)) :=
  split_x (box_of_eq PratDivH2.C6C.C1XTm_xM27_tM29_h5_p110.Final.tile_C1XTm_xM27_tM29_h5_p110_covered (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (box_of_eq cov_111 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
private theorem cov_1 : BoxCovered1 C1Chart.XT ((-53 : Real) / (64 : Real)) ((-29 : Real) / (32 : Real)) ((1 : Real) / (64 : Real)) ((1 : Real) / (32 : Real)) :=
  split_y (box_of_eq PratDivH2.C6C.C1XTm_xM27_tM29_h5_p10.Final.tile_C1XTm_xM27_tM29_h5_p10_covered (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (box_of_eq cov_11 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
private theorem cov_root : BoxCovered1 C1Chart.XT ((-27 : Real) / (32 : Real)) ((-29 : Real) / (32 : Real)) ((1 : Real) / (32 : Real)) ((1 : Real) / (32 : Real)) :=
  split_x (box_of_eq PratDivH2.C6C.C1XTm_xM27_tM29_h5_xa.Final.tile_C1XTm_xM27_tM29_h5_xa_covered (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (box_of_eq cov_1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))

theorem tile_C1XTm_xM27_tM29_h5_covered : BoxCovered1 C1Chart.XT ((-27 : Real) / (32 : Real)) ((-29 : Real) / (32 : Real)) ((1 : Real) / (32 : Real)) ((1 : Real) / (32 : Real)) :=
  cov_root

end PratDivH2.C6C.C1XTm_xM27_tM29_h5.Join

#print axioms PratDivH2.C6C.C1XTm_xM27_tM29_h5.Join.tile_C1XTm_xM27_tM29_h5_covered
