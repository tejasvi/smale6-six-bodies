import E1ESCR.Box.G083038T57.L

set_option maxHeartbeats 0
set_option Elab.async false

namespace E1ESCR.Box.G083038T57

theorem ok0 : E1ESC.PackE3B.pieceBoxOK m2c h2 H (ns.getD 0 0) = true := by decide +kernel

theorem lat0 : E1ESC.CovLatN.pieceLatOKN LN 0 = true := by decide +kernel

end E1ESCR.Box.G083038T57
