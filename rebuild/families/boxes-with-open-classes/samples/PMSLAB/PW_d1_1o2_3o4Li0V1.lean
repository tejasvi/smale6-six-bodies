import PMSLAB.PW_d1_1o2_3o4RecV1
import PMZ.LeafZV3
import PMZ.OPWK0V1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace PMSLAB.PW_d1_1o2_3o4
open PTM PTMCore1 PMZ
theorem t0 : ZO LAY_n3d8s184 PMC1.KS3.KT_PW CS HS RC0 := by
  first
    | exact ZO_of_cut PMZ.PWO.closed (PMZ.PWO.K0.F.cut _ CS HS RC0 ⟨PTMCut.LAY_n3d3s152_ok, by decide, by decide⟩ PTMCut.cut_3_8 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    | exact ZO_of_cut PMZ.PWO.closed (PMZ.PWO.K0.R128.cut _ CS HS RC0 ⟨LAY_n3d8s184_ok, by decide, by decide⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    | exact ZO_of_tube (by decide +kernel)
theorem t1 : ZO LAY_n3d8s184 PMC1.KS3.KT_PW CS HS RC1 := by
  first
    | exact ZO_of_cut PMZ.PWO.closed (PMZ.PWO.K0.F.cut _ CS HS RC1 ⟨PTMCut.LAY_n3d3s152_ok, by decide, by decide⟩ PTMCut.cut_3_8 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    | exact ZO_of_cut PMZ.PWO.closed (PMZ.PWO.K0.R128.cut _ CS HS RC1 ⟨LAY_n3d8s184_ok, by decide, by decide⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    | exact ZO_of_tube (by decide +kernel)
theorem t2 : ZO LAY_n3d8s184 PMC1.KS3.KT_PW CS HS RC2 := by
  first
    | exact ZO_of_cut PMZ.PWO.closed (PMZ.PWO.K0.F.cut _ CS HS RC2 ⟨PTMCut.LAY_n3d3s152_ok, by decide, by decide⟩ PTMCut.cut_3_8 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    | exact ZO_of_cut PMZ.PWO.closed (PMZ.PWO.K0.R128.cut _ CS HS RC2 ⟨LAY_n3d8s184_ok, by decide, by decide⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    | exact ZO_of_tube (by decide +kernel)
theorem t3 : ZO LAY_n3d8s184 PMC1.KS3.KT_PW CS HS RC3 := by
  first
    | exact ZO_of_cut PMZ.PWO.closed (PMZ.PWO.K0.F.cut _ CS HS RC3 ⟨PTMCut.LAY_n3d3s152_ok, by decide, by decide⟩ PTMCut.cut_3_8 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    | exact ZO_of_cut PMZ.PWO.closed (PMZ.PWO.K0.R128.cut _ CS HS RC3 ⟨LAY_n3d8s184_ok, by decide, by decide⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    | exact ZO_of_tube (by decide +kernel)
theorem t4 : ZO LAY_n3d8s184 PMC1.KS3.KT_PW CS HS RC4 := by
  first
    | exact ZO_of_cut PMZ.PWO.closed (PMZ.PWO.K0.F.cut _ CS HS RC4 ⟨PTMCut.LAY_n3d3s152_ok, by decide, by decide⟩ PTMCut.cut_3_8 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    | exact ZO_of_cut PMZ.PWO.closed (PMZ.PWO.K0.R128.cut _ CS HS RC4 ⟨LAY_n3d8s184_ok, by decide, by decide⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    | exact ZO_of_tube (by decide +kernel)
theorem t5 : ZO LAY_n3d8s184 PMC1.KS3.KT_PW CS HS RC5 := by
  first
    | exact ZO_of_cut PMZ.PWO.closed (PMZ.PWO.K0.F.cut _ CS HS RC5 ⟨PTMCut.LAY_n3d3s152_ok, by decide, by decide⟩ PTMCut.cut_3_8 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    | exact ZO_of_cut PMZ.PWO.closed (PMZ.PWO.K0.R128.cut _ CS HS RC5 ⟨LAY_n3d8s184_ok, by decide, by decide⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    | exact ZO_of_tube (by decide +kernel)
theorem t6 : ZO LAY_n3d8s184 PMC1.KS3.KT_PW CS HS RC6 := by
  first
    | exact ZO_of_cut PMZ.PWO.closed (PMZ.PWO.K0.F.cut _ CS HS RC6 ⟨PTMCut.LAY_n3d3s152_ok, by decide, by decide⟩ PTMCut.cut_3_8 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    | exact ZO_of_cut PMZ.PWO.closed (PMZ.PWO.K0.R128.cut _ CS HS RC6 ⟨LAY_n3d8s184_ok, by decide, by decide⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    | exact ZO_of_tube (by decide +kernel)
theorem t7 : ZO LAY_n3d8s184 PMC1.KS3.KT_PW CS HS RC7 := by
  first
    | exact ZO_of_cut PMZ.PWO.closed (PMZ.PWO.K0.F.cut _ CS HS RC7 ⟨PTMCut.LAY_n3d3s152_ok, by decide, by decide⟩ PTMCut.cut_3_8 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    | exact ZO_of_cut PMZ.PWO.closed (PMZ.PWO.K0.R128.cut _ CS HS RC7 ⟨LAY_n3d8s184_ok, by decide, by decide⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    | exact ZO_of_tube (by decide +kernel)
theorem t8 : ZO LAY_n3d8s184 PMC1.KS3.KT_PW CS HS RC8 := by
  first
    | exact ZO_of_cut PMZ.PWO.closed (PMZ.PWO.K0.F.cut _ CS HS RC8 ⟨PTMCut.LAY_n3d3s152_ok, by decide, by decide⟩ PTMCut.cut_3_8 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    | exact ZO_of_cut PMZ.PWO.closed (PMZ.PWO.K0.R128.cut _ CS HS RC8 ⟨LAY_n3d8s184_ok, by decide, by decide⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    | exact ZO_of_tube (by decide +kernel)
theorem t9 : ZO LAY_n3d8s184 PMC1.KS3.KT_PW CS HS RC9 := by
  first
    | exact ZO_of_cut PMZ.PWO.closed (PMZ.PWO.K0.F.cut _ CS HS RC9 ⟨PTMCut.LAY_n3d3s152_ok, by decide, by decide⟩ PTMCut.cut_3_8 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    | exact ZO_of_cut PMZ.PWO.closed (PMZ.PWO.K0.R128.cut _ CS HS RC9 ⟨LAY_n3d8s184_ok, by decide, by decide⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    | exact ZO_of_tube (by decide +kernel)
end PMSLAB.PW_d1_1o2_3o4
#print axioms PMSLAB.PW_d1_1o2_3o4.t0
#print axioms PMSLAB.PW_d1_1o2_3o4.t1
#print axioms PMSLAB.PW_d1_1o2_3o4.t2
#print axioms PMSLAB.PW_d1_1o2_3o4.t3
#print axioms PMSLAB.PW_d1_1o2_3o4.t4
#print axioms PMSLAB.PW_d1_1o2_3o4.t5
#print axioms PMSLAB.PW_d1_1o2_3o4.t6
#print axioms PMSLAB.PW_d1_1o2_3o4.t7
#print axioms PMSLAB.PW_d1_1o2_3o4.t8
#print axioms PMSLAB.PW_d1_1o2_3o4.t9
