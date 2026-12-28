import K45ESC.Box.AT000.L

set_option maxHeartbeats 0
set_option Elab.async false

namespace K45ESC.Box.AT000

open C143ESC.Pack

theorem ok0 : E39ESC.Pack39T.pieceBoxOK39T m2c h2 H (ns.getD 0 0) = true := by decide +kernel

theorem lat0 : E1ESC.CovLatN.pieceLatOKN LN 0 = true := by decide +kernel

theorem xi0 : decide (H ≤ (decode (ns.getD 0 0)).d.t0.1) = true := by decide +kernel

end K45ESC.Box.AT000
