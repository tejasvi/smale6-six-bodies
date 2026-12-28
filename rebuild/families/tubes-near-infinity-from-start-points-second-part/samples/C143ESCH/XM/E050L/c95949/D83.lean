import C143ESCH.XM.E050L.c95949.L
import C143ESCH.F1.XmixAsmV2

set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace C143ESCH.XM.E050L.c95949

open C143ESC.Pack C143ESC.XmixAsm

theorem ic136 : C143ESC.XmixAsm.qIXc 3 S0k HSk ns2 ns ts2 C143ESCH.XM.E050L.O.ayQ C143ESCH.XM.E050L.O.byQ 136 = true := by decide +kernel
theorem ic137 : C143ESC.XmixAsm.qIXc 3 S0k HSk ns2 ns ts2 C143ESCH.XM.E050L.O.ayQ C143ESCH.XM.E050L.O.byQ 137 = true := by decide +kernel
theorem ic138 : C143ESC.XmixAsm.qIXc 3 S0k HSk ns2 ns ts2 C143ESCH.XM.E050L.O.ayQ C143ESCH.XM.E050L.O.byQ 138 = true := by decide +kernel
theorem ic139 : C143ESC.XmixAsm.qIXc 3 S0k HSk ns2 ns ts2 C143ESCH.XM.E050L.O.ayQ C143ESCH.XM.E050L.O.byQ 139 = true := by decide +kernel
theorem ic140 : C143ESC.XmixAsm.qIXc 3 S0k HSk ns2 ns ts2 C143ESCH.XM.E050L.O.ayQ C143ESCH.XM.E050L.O.byQ 140 = true := by decide +kernel
theorem ic141 : C143ESC.XmixAsm.qIXc 3 S0k HSk ns2 ns ts2 C143ESCH.XM.E050L.O.ayQ C143ESCH.XM.E050L.O.byQ 141 = true := by decide +kernel
theorem ic142 : C143ESC.XmixAsm.qIXc 3 S0k HSk ns2 ns ts2 C143ESCH.XM.E050L.O.ayQ C143ESCH.XM.E050L.O.byQ 142 = true := by decide +kernel
theorem ic143 : C143ESC.XmixAsm.qIXc 3 S0k HSk ns2 ns ts2 C143ESCH.XM.E050L.O.ayQ C143ESCH.XM.E050L.O.byQ 143 = true := by decide +kernel

theorem gIc17 : AllLt (fun q => C143ESC.XmixAsm.qIXc 3 S0k HSk ns2 ns ts2 C143ESCH.XM.E050L.O.ayQ C143ESCH.XM.E050L.O.byQ q = true) 136 144 := by
  intro i h1 h2
  interval_cases i
  exacts [ic136, ic137, ic138, ic139, ic140, ic141, ic142, ic143]

end C143ESCH.XM.E050L.c95949
