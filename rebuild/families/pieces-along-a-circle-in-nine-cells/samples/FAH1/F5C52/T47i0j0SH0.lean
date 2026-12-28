import FAH1.F5C52.T47i0j0D
import FAH1.F5SplitV3

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 2000000

/-! # T47i0j0SH0 (faceAH1 bsplit_emit_v2): the 8 sheet tests on record group G0. -/

namespace FAH1.F5C52.T47i0j0

open HA1.GK HA1.GK.ACR

theorem sh0 : allB 8 (fun b => fSheetOK G0 b (K b) Rp) = true := by decide +kernel

end FAH1.F5C52.T47i0j0

#print axioms FAH1.F5C52.T47i0j0.sh0
