import FAH1.T5C50.T45b03mppD

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

/-! # T45b03mppA (slotAlg1 fah_emit_ttm_v1): the T_TM tree check of T45b03mpp. -/

namespace FAH1.T5C50.T45b03mpp

open HA1.GK HA1.GK.ACR

theorem tree_ok : ftreeTMB 4 LB T (rootPc4 45 (-4231240368651202111471616) (-604462909807314587353088)) rootH4 = true := by decide +kernel

end FAH1.T5C50.T45b03mpp

#print axioms FAH1.T5C50.T45b03mpp.tree_ok
