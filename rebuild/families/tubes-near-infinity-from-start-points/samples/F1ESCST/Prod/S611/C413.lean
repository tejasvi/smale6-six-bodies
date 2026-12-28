import F1ESCST.Prod.S611.L

set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace F1ESCST.Prod.S611

open C143ESC.Pack C143ESC.SlabFin

theorem k413 : slabQL 3 S0 HS ns ayQ byQ 413 0x303 = true := by decide +kernel

end F1ESCST.Prod.S611
