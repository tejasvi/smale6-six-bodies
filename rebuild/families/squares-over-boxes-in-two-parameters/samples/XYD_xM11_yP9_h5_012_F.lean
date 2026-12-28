import TTRRow5.XYD.MainV2
import XYD_xM11_yP9_h5_012_P0
import XYD_xM11_yP9_h5_012_P1
import XYD_xM11_yP9_h5_012_P2

set_option autoImplicit false
set_option maxRecDepth 100000

namespace TTRRow5.XYD.XYD_xM11_yP9_h5_012

open TTR41CX.T1 Smale6AllMasses.C41PfaffOps Smale6AllMasses.C41PfaffTreeOps Smale6AllMasses.C41PfaffSoundANKB TTRFar1.CL2 TTRRow5.XYD R147KTTRW.C1NKB

noncomputable section

theorem hP : 0 < 64 := by decide
theorem hq : checkSqrt3Half 64 15975348984942515101 = true := by decide +kernel
theorem e0 : Pt.val 64 (Pt.mk 0 6701356245527298048 0 0) = (((-93 / 256 : Real) : Real) : Complex) := by rw [val_re]; congr 1; norm_num
theorem e1 : Pt.val 64 (Pt.mk 4971973988617027584 0 0 0) = (((69 / 256 : Real) : Real) : Complex) := by rw [val_re]; congr 1; norm_num
theorem side0 : SideOK false (-93 / 256 : Real) (69 / 256 : Real) ((72057594037927936 : Nat) / 2 ^ 64) := by
  refine side_of (P := 64) (R0 := 2305843009213693952) (R1 := 9169816972949454848) (H := 9223372036854775808) (Hw := 36893488147419103232) (cn := 4971973988617027584) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (endOK_of_check hP hq e0 e1 oe_ok) ?_ ?_ ?_ ?_
  · norm_num [abs_of_pos, abs_of_neg]
  · exact (sqS_of_check hP hq e0 e1 oS0)
  · exact (sqS_of_check hP hq e0 e1 oS1)
  · exact (sqW_split (h2 := 18446744073709551616) (by decide) (sqW_of_check hP hq e0 e1 oW2) (sqW_of_check hP hq e0 e1 oW3) (sqW_split (h2 := 9223372036854775808) (by decide) (sqW_of_check hP hq e0 e1 oW4) (sqW_of_check hP hq e0 e1 oW5) (sqW_of_check hP hq e0 e1 oW6) (sqW_of_check hP hq e0 e1 oW7)) (sqW_split (h2 := 9223372036854775808) (by decide) (sqW_split (h2 := 4611686018427387904) (by decide) (sqW_of_check hP hq e0 e1 oW8) (sqW_of_check hP hq e0 e1 oW9) (sqW_of_check hP hq e0 e1 oW10) (sqW_of_check hP hq e0 e1 oW11)) (sqW_of_check hP hq e0 e1 oW12) (sqW_of_check hP hq e0 e1 oW13) (sqW_of_check hP hq e0 e1 oW14)))
  · exact (sqW_split (h2 := 18446744073709551616) (by decide) (sqW_of_check hP hq e0 e1 oW15) (sqW_of_check hP hq e0 e1 oW16) (sqW_split (h2 := 9223372036854775808) (by decide) (sqW_of_check hP hq e0 e1 oW17) (sqW_of_check hP hq e0 e1 oW18) (sqW_of_check hP hq e0 e1 oW19) (sqW_of_check hP hq e0 e1 oW20)) (sqW_of_check hP hq e0 e1 oW21))
theorem side1 : SideOK true (-93 / 256 : Real) (69 / 256 : Real) ((72057594037927936 : Nat) / 2 ^ 64) := by
  refine side_of (P := 64) (R0 := 3458764513820540928) (R1 := 16658211926630727680) (H := 9223372036854775808) (Hw := 36893488147419103232) (cn := 6701356245527298048) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (endOK_of_check hP hq e0 e1 qe_ok) ?_ ?_ ?_ ?_
  · norm_num [abs_of_pos, abs_of_neg]
  · exact (sqS_of_check hP hq e0 e1 qS0)
  · exact (sqS_of_check hP hq e0 e1 qS1)
  · exact (sqW_of_check hP hq e0 e1 qW2)
  · exact (sqW_split (h2 := 18446744073709551616) (by decide) (sqW_of_check hP hq e0 e1 qW3) (sqW_of_check hP hq e0 e1 qW4) (sqW_of_check hP hq e0 e1 qW5) (sqW_of_check hP hq e0 e1 qW6))
theorem box : BoxCovered1 C1Chart.XY (-93 / 256 : Real) (69 / 256 : Real) (1 / 256) (1 / 256) := by
  have h := box_covered side0 side1
  have e : ((72057594037927936 : Nat) : Real) / 2 ^ 64 = 1 / 256 := by norm_num
  rwa [e] at h

end

end TTRRow5.XYD.XYD_xM11_yP9_h5_012

#print axioms TTRRow5.XYD.XYD_xM11_yP9_h5_012.box
