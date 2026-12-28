import PKLF.FastV3
import PKW.U_ln.RU
import PKW.U_ln.RUJ

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! # PKW.U_ln.RUJ_ok: the joined program belongs to the chart PKW.U_ln.RU (once per chart) -/

namespace PKW.U_ln.RUJ
open PKL PKL.Fast

theorem cse : cseOK (buildProg1 3 PKW.U_ln.RU.body) (buildOut1 3 PKW.U_ln.RU.outB) prog2 out2 mp = true := by decide +kernel

end PKW.U_ln.RUJ
