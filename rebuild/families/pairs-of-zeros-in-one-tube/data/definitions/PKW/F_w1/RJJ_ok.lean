import PKLF.FastV3
import PKW.F_w1.RJ
import PKW.F_w1.RJJ

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! # PKW.F_w1.RJJ_ok: the joined program belongs to the chart PKW.F_w1.RJ (once per chart) -/

namespace PKW.F_w1.RJJ
open PKL PKL.Fast

theorem cse : cseOK (buildProg1 8 PKW.F_w1.RJ.body) (buildOut1 8 PKW.F_w1.RJ.outB) prog2 out2 mp = true := by decide +kernel

end PKW.F_w1.RJJ
