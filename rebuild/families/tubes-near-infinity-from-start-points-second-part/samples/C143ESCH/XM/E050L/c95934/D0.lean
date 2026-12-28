import C143ESCH.XM.E050L.c95934.L
import C143ESCH.F1.XmixAsmV2

set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace C143ESCH.XM.E050L.c95934

open C143ESC.Pack C143ESC.XmixAsm

theorem r0 : C143ESC.CovT7R.covPR 3 S0k HSk ns tsF C143ESCH.XM.E050L.O.ayQ C143ESCH.XM.E050L.O.byQ (C143ESCH.XM.E050L.O.op.getD 0 0) = true := by decide +kernel
theorem r1 : C143ESC.CovT7R.covPR 3 S0k HSk ns tsF C143ESCH.XM.E050L.O.ayQ C143ESCH.XM.E050L.O.byQ (C143ESCH.XM.E050L.O.op.getD 1 0) = true := by decide +kernel
theorem r2 : C143ESC.CovT7R.covPR 3 S0k HSk ns tsF C143ESCH.XM.E050L.O.ayQ C143ESCH.XM.E050L.O.byQ (C143ESCH.XM.E050L.O.op.getD 2 0) = true := by decide +kernel
theorem r3 : C143ESC.CovT7R.covPR 3 S0k HSk ns tsF C143ESCH.XM.E050L.O.ayQ C143ESCH.XM.E050L.O.byQ (C143ESCH.XM.E050L.O.op.getD 3 0) = true := by decide +kernel
theorem r4 : C143ESC.CovT7R.covPR 3 S0k HSk ns tsF C143ESCH.XM.E050L.O.ayQ C143ESCH.XM.E050L.O.byQ (C143ESCH.XM.E050L.O.op.getD 4 0) = true := by decide +kernel
theorem r5 : C143ESC.CovT7R.covPR 3 S0k HSk ns tsF C143ESCH.XM.E050L.O.ayQ C143ESCH.XM.E050L.O.byQ (C143ESCH.XM.E050L.O.op.getD 5 0) = true := by decide +kernel
theorem r6 : C143ESC.CovT7R.covPR 3 S0k HSk ns tsF C143ESCH.XM.E050L.O.ayQ C143ESCH.XM.E050L.O.byQ (C143ESCH.XM.E050L.O.op.getD 6 0) = true := by decide +kernel
theorem r7 : C143ESC.CovT7R.covPR 3 S0k HSk ns tsF C143ESCH.XM.E050L.O.ayQ C143ESCH.XM.E050L.O.byQ (C143ESCH.XM.E050L.O.op.getD 7 0) = true := by decide +kernel

theorem gR0 : AllLt (fun k => C143ESC.CovT7R.covPR 3 S0k HSk ns tsF C143ESCH.XM.E050L.O.ayQ C143ESCH.XM.E050L.O.byQ (C143ESCH.XM.E050L.O.op.getD k 0) = true) 0 8 := by
  intro i h1 h2
  interval_cases i
  exacts [r0, r1, r2, r3, r4, r5, r6, r7]

end C143ESCH.XM.E050L.c95934
