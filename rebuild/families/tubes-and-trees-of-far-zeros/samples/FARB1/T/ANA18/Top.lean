import FARB1.T.ANA18.Defs
import FARB1.T.ANA18.P0

/-! # FARB1.T.ANA18.Top (farBand1, generated): far zero A over the whole window NA18 (t from 4793/10000 to 4807/10000, s at most 177/2000, |eta| from 49/1000 to 497/10000, s at least 63/2000), one piece from 19 tubes. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FARB1.T.ANA18

open FARB1.Glue FGRRB1.TG NKDSharp.V1

/-- **one far zero over the whole window**: closed window, `TubeFacts`, exactly one zero over every mass, bounded over compact mass sets -/
theorem piece : PieceW (w.M ∩ Kset 250047 8000000000) (TS F t0 root) :=
  tree_winK w hw 250047 8000000000 c0 h0 t0 root (by decide +kernel) ch0 ok0

end FARB1.T.ANA18
