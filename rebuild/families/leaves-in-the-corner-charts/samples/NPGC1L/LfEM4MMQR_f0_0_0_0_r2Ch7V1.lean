import NPGC1L.LfEM4MMQR_f0_0_0_0_r2RecV1
import NPGC1.TabCM4MMV2
import FPTM.EvalV1
import FPTMD.ChunkV1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NPGC1L.D3PTMT.LfEM4MMQR_f0_0_0_0_r2

open PTM PTMCore1

theorem t14 : FPTMD.chunkBV LAY_n3d8s184 NPGC1.TabCM4MMV2.KT (pins LAY_n3d8s184 CS HS) R 14 1 = true := by decide +kernel

theorem t15 : FPTMD.chunkBV LAY_n3d8s184 NPGC1.TabCM4MMV2.KT (pins LAY_n3d8s184 CS HS) R 15 1 = true := by decide +kernel

end NPGC1L.D3PTMT.LfEM4MMQR_f0_0_0_0_r2

#print axioms NPGC1L.D3PTMT.LfEM4MMQR_f0_0_0_0_r2.t14
#print axioms NPGC1L.D3PTMT.LfEM4MMQR_f0_0_0_0_r2.t15
