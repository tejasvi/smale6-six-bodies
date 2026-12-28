import PK2.XGRelocV1
import NPAMMF3F.ChPFe

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace NPAMMF3F.ChPFeH

theorem hwf : PK2.wfB (7 + 3) NPAMMF3F.ChPFe.body = true := by decide +kernel
theorem hout : ∀ i < 7, NPAMMF3F.ChPFe.outB.getD i 0 < 7 + 3 + NPAMMF3F.ChPFe.body.length := by decide +kernel

end NPAMMF3F.ChPFeH
