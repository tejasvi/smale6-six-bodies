import NRL1.PP.N5P1o128x1933o8192x215o256x1o128x1o8192x1o256R2RUV1
import NRL1.PP.N5P1o128x1933o8192x215o256x1o128x1o8192x1o256R2P0aV1
import NRL1.PP.N5P1o128x1933o8192x215o256x1o128x1o8192x1o256R2P0bV1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NRL1.PP.D3PTMJ.N5P1o128x1933o8192x215o256x1o128x1o8192x1o256R2

open PTM PTMCore1 SPSP1.D3PTM

theorem pair0_ok : pairOKB (pins LAY_n3d8s184 CS HS) DR0 H0 RU = true := by
  unfold pairOKB
  rw [dr0_ok, ru_ok, hull0_ok, cont0_ok]
  decide +kernel

theorem pairOK0 : PairOK CS HS DR0 H0 RU := pairOK_of_B box_ok pair0_ok

end NRL1.PP.D3PTMJ.N5P1o128x1933o8192x215o256x1o128x1o8192x1o256R2

#print axioms NRL1.PP.D3PTMJ.N5P1o128x1933o8192x215o256x1o128x1o8192x1o256R2.pair0_ok
#print axioms NRL1.PP.D3PTMJ.N5P1o128x1933o8192x215o256x1o128x1o8192x1o256R2.pairOK0
