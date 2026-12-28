import PKLF.FastV3
import C7L.ChXO3U
import C7L.CseXO3U

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! # C7L.CseXO3U_ok: the joined program belongs to the chart C7L.ChXO3U (once per chart) -/

namespace C7L.CseXO3U
open PKL PKL.Fast

theorem cse : cseOK (buildProg1 7 C7L.ChXO3U.body) (buildOut1 7 C7L.ChXO3U.outB) prog2 out2 mp = true := by decide +kernel

end C7L.CseXO3U
