import E1ESC.Box.B6m3s10x0.L

set_option maxHeartbeats 0
set_option Elab.async false

namespace E1ESC.Box.B6m3s10x0

theorem ok0 : E1ESCA.PackE31.pieceBoxOK31 m2c h2 H (ns.getD 0 0) = true := by decide +kernel

theorem lat0 : E1ESC.CovLatN.pieceLatOKN LN 0 = true := by decide +kernel

theorem ok1 : E1ESCA.PackE31.pieceBoxOK31 m2c h2 H (ns.getD 1 0) = true := by decide +kernel

theorem lat1 : E1ESC.CovLatN.pieceLatOKN LN 1 = true := by decide +kernel

theorem ok2 : E1ESCA.PackE31.pieceBoxOK31 m2c h2 H (ns.getD 2 0) = true := by decide +kernel

theorem lat2 : E1ESC.CovLatN.pieceLatOKN LN 2 = true := by decide +kernel

end E1ESC.Box.B6m3s10x0
