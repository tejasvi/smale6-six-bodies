import PKLF.FastV3
import C7L.ChPL2TP1
import C7L.CsePL2TP1

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! # C7L.CsePL2TP1_ok: the joined program belongs to the chart C7L.ChPL2TP1 (once per chart) -/

namespace C7L.CsePL2TP1
open PKL PKL.Fast

theorem cse : cseOK (buildProg1 12 C7L.ChPL2TP1.body) (buildOut1 12 C7L.ChPL2TP1.outB) prog2 out2 mp = true := by decide +kernel

end C7L.CsePL2TP1
