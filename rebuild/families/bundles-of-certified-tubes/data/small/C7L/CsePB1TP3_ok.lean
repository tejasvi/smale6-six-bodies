import PKLF.FastV3
import C7L.ChPB1TP3
import C7L.CsePB1TP3

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! # C7L.CsePB1TP3_ok: the joined program belongs to the chart C7L.ChPB1TP3 (once per chart) -/

namespace C7L.CsePB1TP3
open PKL PKL.Fast

theorem cse : cseOK (buildProg1 14 C7L.ChPB1TP3.body) (buildOut1 14 C7L.ChPB1TP3.outB) prog2 out2 mp = true := by decide +kernel

end C7L.CsePB1TP3
