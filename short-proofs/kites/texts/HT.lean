import HF
import T4K

set_option autoImplicit false

/-!
# HT.lean: input 39 with the order four condition of the files PT, T4A to T4K (T4K.lean, T4F.lean)

`pk4a3npcx`: the full proof's `PK4A3NPCX` from `AllEnds` alone.
-/

namespace KSB

open KS KSM

/-- **input 39**: the full proof's `PK4A3NPCX` -/
theorem pk4a3npcx (hA : AllEnds) : KST.PK4A3NPCX :=
  pk4a3npcx_of hA (fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 => KST.Ty.t4_core h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11) (fun hs h => KST.Ty.t4s_sw hs h)

end KSB

#print axioms KSB.pk4a3npcx
