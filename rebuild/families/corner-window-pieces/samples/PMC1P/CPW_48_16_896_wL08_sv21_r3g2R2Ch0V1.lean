import PMC1P.CPW_48_16_896_wL08_sv21_r3g2R2RecV1
import PMC1.KTCornF3PW
import QXC1.CompKBCV1
import QXC1.CKPMC1F3PWK0V1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace PMC1P.CPW_48_16_896_wL08_sv21_r3g2R2

open PTM PTMCore1

theorem t0 : chunkBC LAY_n3d8s184 PMC1.KS3.KT_PW (pins LAY_n3d8s184 CS HS) R 0 1 = true := QXC1.CompK.bc (QXC1.CKPMC1F3PW.K0.chunk (a := 0) rfl (by decide +kernel))

theorem t1 : chunkBC LAY_n3d8s184 PMC1.KS3.KT_PW (pins LAY_n3d8s184 CS HS) R 1 1 = true := QXC1.CompK.bc (QXC1.CKPMC1F3PW.K0.chunk (a := 1) rfl (by decide +kernel))

theorem t2 : chunkBC LAY_n3d8s184 PMC1.KS3.KT_PW (pins LAY_n3d8s184 CS HS) R 2 1 = true := QXC1.CompK.bc (QXC1.CKPMC1F3PW.K0.chunk (a := 2) rfl (by decide +kernel))

theorem t3 : chunkBC LAY_n3d8s184 PMC1.KS3.KT_PW (pins LAY_n3d8s184 CS HS) R 3 1 = true := QXC1.CompK.bc (QXC1.CKPMC1F3PW.K0.chunk (a := 3) rfl (by decide +kernel))

theorem t4 : chunkBC LAY_n3d8s184 PMC1.KS3.KT_PW (pins LAY_n3d8s184 CS HS) R 4 1 = true := QXC1.CompK.bc (QXC1.CKPMC1F3PW.K0.chunk (a := 4) rfl (by decide +kernel))

theorem t5 : chunkBC LAY_n3d8s184 PMC1.KS3.KT_PW (pins LAY_n3d8s184 CS HS) R 5 1 = true := QXC1.CompK.bc (QXC1.CKPMC1F3PW.K0.chunk (a := 5) rfl (by decide +kernel))

theorem t6 : chunkBC LAY_n3d8s184 PMC1.KS3.KT_PW (pins LAY_n3d8s184 CS HS) R 6 1 = true := QXC1.CompK.bc (QXC1.CKPMC1F3PW.K0.chunk (a := 6) rfl (by decide +kernel))

theorem t7 : chunkBC LAY_n3d8s184 PMC1.KS3.KT_PW (pins LAY_n3d8s184 CS HS) R 7 1 = true := QXC1.CompK.bc (QXC1.CKPMC1F3PW.K0.chunk (a := 7) rfl (by decide +kernel))

theorem t8 : chunkBC LAY_n3d8s184 PMC1.KS3.KT_PW (pins LAY_n3d8s184 CS HS) R 8 1 = true := QXC1.CompK.bc (QXC1.CKPMC1F3PW.K0.chunk (a := 8) rfl (by decide +kernel))

theorem t9 : chunkBC LAY_n3d8s184 PMC1.KS3.KT_PW (pins LAY_n3d8s184 CS HS) R 9 1 = true := QXC1.CompK.bc (QXC1.CKPMC1F3PW.K0.chunk (a := 9) rfl (by decide +kernel))

end PMC1P.CPW_48_16_896_wL08_sv21_r3g2R2

#print axioms PMC1P.CPW_48_16_896_wL08_sv21_r3g2R2.t0
#print axioms PMC1P.CPW_48_16_896_wL08_sv21_r3g2R2.t1
#print axioms PMC1P.CPW_48_16_896_wL08_sv21_r3g2R2.t2
#print axioms PMC1P.CPW_48_16_896_wL08_sv21_r3g2R2.t3
#print axioms PMC1P.CPW_48_16_896_wL08_sv21_r3g2R2.t4
#print axioms PMC1P.CPW_48_16_896_wL08_sv21_r3g2R2.t5
#print axioms PMC1P.CPW_48_16_896_wL08_sv21_r3g2R2.t6
#print axioms PMC1P.CPW_48_16_896_wL08_sv21_r3g2R2.t7
#print axioms PMC1P.CPW_48_16_896_wL08_sv21_r3g2R2.t8
#print axioms PMC1P.CPW_48_16_896_wL08_sv21_r3g2R2.t9
