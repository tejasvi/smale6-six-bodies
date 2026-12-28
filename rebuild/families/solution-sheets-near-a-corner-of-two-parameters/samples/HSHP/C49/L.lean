import HpG354L.PackV3
import HSHP.C49.S0
import HSHP.C49.S1
import HSHP.C49.S2
import HSHP.C49.S3

namespace HSHP.C49.L
open HpG354L.PackV1 HpG354L.PackV3

noncomputable def Ls : List (List Nat) := [HSHP.C49.S0.D, HSHP.C49.S1.D, HSHP.C49.S2.D, HSHP.C49.S3.D]
def fl : List Bool := [false, true, true, true]
set_option maxRecDepth 100000 in
theorem hS : ShardsOk Ls fl := shardsOk_cons HSHP.C49.S0.ok (shardsOk_cons HSHP.C49.S1.ok (shardsOk_cons HSHP.C49.S2.ok (shardsOk_cons HSHP.C49.S3.ok (shardsOk_nil []))))

end HSHP.C49.L
