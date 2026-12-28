import C143ESC.Prod.S061.L3c

set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace C143ESC.Prod.S061

open C143ESC.Pack C143ESC.SlabFin

theorem wc534 : slabQL6 3 S0 HS nsF2c ayQ byQ 534 0xc0f03c0e03010d832170640781c2e0cc0c000 = true := by decide +kernel

end C143ESC.Prod.S061
