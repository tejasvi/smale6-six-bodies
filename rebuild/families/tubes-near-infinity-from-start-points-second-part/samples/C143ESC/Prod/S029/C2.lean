import C143ESC.Prod.S029.L

set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace C143ESC.Prod.S029

open C143ESC.Pack C143ESC.SlabFin

theorem k2 : slabQL 3 S0 HS ns ayQ byQ 2 0x60740b81c06028170380f030181c0781e060203c0f03c0c000 = true := by decide +kernel

end C143ESC.Prod.S029
