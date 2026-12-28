import PKLF.FastV3
import BA2RL.ChWHH
import BA2RL.CseWHH

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! # BA2RL.CseWHH_ok: the joined program belongs to the chart BA2RL.ChWHH (once per chart) -/

namespace BA2RL.CseWHH
open PKL PKL.Fast

theorem cse : cseOK (buildProg1 11 BA2RL.ChWHH.body) (buildOut1 11 BA2RL.ChWHH.outB) prog2 out2 mp = true := by decide +kernel

end BA2RL.CseWHH
