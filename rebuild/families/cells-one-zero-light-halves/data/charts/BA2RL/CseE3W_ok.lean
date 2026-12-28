import PKLF.FastV3
import BA2RL.ChE3W
import BA2RL.CseE3W

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! # BA2RL.CseE3W_ok: the joined program belongs to the chart BA2RL.ChE3W (once per chart) -/

namespace BA2RL.CseE3W
open PKL PKL.Fast

theorem cse : cseOK (buildProg1 11 BA2RL.ChE3W.body) (buildOut1 11 BA2RL.ChE3W.outB) prog2 out2 mp = true := by decide +kernel

end BA2RL.CseE3W
