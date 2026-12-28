import PKLF.FastV3
import C7L.ChPB3UP1
import C7L.CsePB3UP1

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! # C7L.CsePB3UP1_ok: the joined program belongs to the chart C7L.ChPB3UP1 (once per chart) -/

namespace C7L.CsePB3UP1
open PKL PKL.Fast

theorem cse : cseOK (buildProg1 14 C7L.ChPB3UP1.body) (buildOut1 14 C7L.ChPB3UP1.outB) prog2 out2 mp = true := by decide +kernel

end C7L.CsePB3UP1
