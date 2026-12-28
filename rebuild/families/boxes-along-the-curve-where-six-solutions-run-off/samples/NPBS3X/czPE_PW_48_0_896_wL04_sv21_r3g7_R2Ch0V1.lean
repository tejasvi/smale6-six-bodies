import NPBS3X.czPE_PW_48_0_896_wL04_sv21_r3g7_R2RecV1
import NPBS3P.KTCornX16PWV1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NPBS3X.czPE_PW_48_0_896_wL04_sv21_r3g7_R2

open PTM PTMCore1

theorem t0 : chunkBC LAY_n3d8s184 NPBS3P.KSX16PW.KT_PW (pins LAY_n3d8s184 CS HS) R 0 1 = true := by decide +kernel

theorem t1 : chunkBC LAY_n3d8s184 NPBS3P.KSX16PW.KT_PW (pins LAY_n3d8s184 CS HS) R 1 1 = true := by decide +kernel

theorem t2 : chunkBC LAY_n3d8s184 NPBS3P.KSX16PW.KT_PW (pins LAY_n3d8s184 CS HS) R 2 1 = true := by decide +kernel

theorem t3 : chunkBC LAY_n3d8s184 NPBS3P.KSX16PW.KT_PW (pins LAY_n3d8s184 CS HS) R 3 1 = true := by decide +kernel

theorem t4 : chunkBC LAY_n3d8s184 NPBS3P.KSX16PW.KT_PW (pins LAY_n3d8s184 CS HS) R 4 1 = true := by decide +kernel

theorem t5 : chunkBC LAY_n3d8s184 NPBS3P.KSX16PW.KT_PW (pins LAY_n3d8s184 CS HS) R 5 1 = true := by decide +kernel

end NPBS3X.czPE_PW_48_0_896_wL04_sv21_r3g7_R2

#print axioms NPBS3X.czPE_PW_48_0_896_wL04_sv21_r3g7_R2.t0
#print axioms NPBS3X.czPE_PW_48_0_896_wL04_sv21_r3g7_R2.t1
#print axioms NPBS3X.czPE_PW_48_0_896_wL04_sv21_r3g7_R2.t2
#print axioms NPBS3X.czPE_PW_48_0_896_wL04_sv21_r3g7_R2.t3
#print axioms NPBS3X.czPE_PW_48_0_896_wL04_sv21_r3g7_R2.t4
#print axioms NPBS3X.czPE_PW_48_0_896_wL04_sv21_r3g7_R2.t5
