import QMM1L.Q8InM0r1RecV1
import TSW1.SepRowsV1
import PTMCore1.LeafCoreV2

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace QMM1L.Q8InM0r1

open PTM PTMCore1 SPSP1.D3PTM

theorem s0 : TSW1.NPG.sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 17 = true := by decide +kernel

end QMM1L.Q8InM0r1

#print axioms QMM1L.Q8InM0r1.s0
