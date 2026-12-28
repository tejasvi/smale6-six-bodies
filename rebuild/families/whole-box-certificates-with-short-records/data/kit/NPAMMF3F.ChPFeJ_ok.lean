import PKLF.FastV3
import NPAMMF3F.ChPFe
import NPAMMF3F.ChPFeJ

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! # NPAMMF3F.ChPFeJ_ok: the joined program belongs to the chart NPAMMF3F.ChPFe (once per chart) -/

namespace NPAMMF3F.ChPFeJ
open PKL PKL.Fast

theorem cse : cseOK (buildProg1 7 NPAMMF3F.ChPFe.body) (buildOut1 7 NPAMMF3F.ChPFe.outB) prog2 out2 mp = true := by decide +kernel

end NPAMMF3F.ChPFeJ
