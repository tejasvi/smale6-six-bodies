import K45ESC.Box.KEE000c.L

set_option maxHeartbeats 0
set_option Elab.async false

namespace K45ESC.Box.KEE000c

theorem ok0 : E1ESC.PackE3B.pieceBoxOK m2c h2 H (ns.getD 0 0) = true := by decide +kernel

theorem lat0 : E1ESC.CovLatN.pieceLatOKN LN 0 = true := by decide +kernel

theorem ok1 : E1ESC.PackE3B.pieceBoxOK m2c h2 H (ns.getD 1 0) = true := by decide +kernel

theorem lat1 : E1ESC.CovLatN.pieceLatOKN LN 1 = true := by decide +kernel

theorem ok2 : E1ESC.PackE3B.pieceBoxOK m2c h2 H (ns.getD 2 0) = true := by decide +kernel

theorem lat2 : E1ESC.CovLatN.pieceLatOKN LN 2 = true := by decide +kernel

theorem ok3 : E1ESC.PackE3B.pieceBoxOK m2c h2 H (ns.getD 3 0) = true := by decide +kernel

theorem lat3 : E1ESC.CovLatN.pieceLatOKN LN 3 = true := by decide +kernel

end K45ESC.Box.KEE000c
