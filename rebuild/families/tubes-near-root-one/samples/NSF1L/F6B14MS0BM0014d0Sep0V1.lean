import NSF1L.F6B14MS0BM0014d0RecV1
import TSW1.SepRowsV1
import PTMCore1.LeafCoreV2

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NSF1L.F6B14MS0BM0014d0

open PTM PTMCore1 SPSP1.D3PTM

theorem s0 : TSW1.NPG.sepRB LAY_n3d6s184 (keysOfC LAY_n3d6s184 R) 120 KSM 0 17 = true := by decide +kernel

end NSF1L.F6B14MS0BM0014d0

#print axioms NSF1L.F6B14MS0BM0014d0.s0
