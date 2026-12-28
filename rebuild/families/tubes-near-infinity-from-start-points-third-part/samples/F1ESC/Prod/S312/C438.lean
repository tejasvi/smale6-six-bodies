import F1ESC.Prod.S312.L

set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace F1ESC.Prod.S312

open C143ESC.Pack C143ESC.SlabFin

theorem k438 : slabQL 3 S0 HS ns ayQ byQ 438 0x303 = true := by decide +kernel

end F1ESC.Prod.S312
