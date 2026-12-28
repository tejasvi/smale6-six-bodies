import NPGC1R.RPMainV4
import NPGC1RD_q_000003_P0

set_option autoImplicit false

namespace NPGC1RD_q_000003

open TTR41CX.T1 Smale6AllMasses.C41PfaffOps Smale6AllMasses.C41PfaffTreeOps Smale6AllMasses.C41PfaffSoundANKB TTRFar1.CL2 TTRRow5.XYD NPGC1R.RP4

noncomputable section

theorem hP : 4 <= 64 := by decide
theorem hq : checkSqrt3Half 64 15975348984942515101 = true := by decide +kernel
theorem e0 : Pt.val 64 (Pt.mk 432345564227567616 0 0 0) = (((3 / 128 : Real) : Real) : Complex) := by rw [val_re]; congr 1; norm_num
set_option maxRecDepth 100000 in
theorem side0 : SideOKR true (3 / 128 : Real) (3 / 128 : Real) ((144115188075855872 : Nat) / 2 ^ 64) := by
  refine side_ofR (P := 64) (R0 := 4611686018427387904) (R1 := 18446744073709551616) (H := 9223372036854775808) (by decide +kernel) (by decide +kernel) (endOKR_of_check hP hq e0 e0 oe_ok) ?_ ?_
  · exact (sqSR_of_check hP hq e0 e0 s0)
  · exact (sqSR_of_check hP hq e0 e0 s1)
theorem side : SideOKR true (3 / 128 : Real) (3 / 128 : Real) (1 / 128) := by
  have h := side0
  have e : ((144115188075855872 : Nat) : Real) / 2 ^ 64 = 1 / 128 := by norm_num
  rwa [e] at h

end

end NPGC1RD_q_000003

#print axioms NPGC1RD_q_000003.side
