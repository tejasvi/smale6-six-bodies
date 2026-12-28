import SlotA1.K4C42.T38b00mpmD
import SlotA1.FahT4All
import SPSP4.SlotKV1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace SlotA1.K4C42.T38b00mpm

open HA1.GK HA1.GK.ACR

theorem leaf_0 : tbLeafOKP3 r0 = true := SPSP4.SlotK.tbLeafOKP3_of_K (by decide +kernel)
theorem leaf_1 : tbLeafOKP3 r1 = true := SPSP4.SlotK.tbLeafOKP3_of_K (by decide +kernel)
theorem leaf_2 : tbLeafOKP3 r2 = true := SPSP4.SlotK.tbLeafOKP3_of_K (by decide +kernel)
theorem leaf_3 : tbLeafOKP3 r3 = true := SPSP4.SlotK.tbLeafOKP3_of_K (by decide +kernel)
theorem leaf_4 : tbLeafOKP3 r4 = true := SPSP4.SlotK.tbLeafOKP3_of_K (by decide +kernel)

theorem l0_ok : tbLeafsOK L0 = true := SlotA1.K4.all_cons_of leaf_0 (SlotA1.K4.all_cons_of leaf_1 (SlotA1.K4.all_cons_of leaf_2 (SlotA1.K4.all_cons_of leaf_3 (SlotA1.K4.all_cons_of leaf_4 (SlotA1.K4.all_nil_of _)))))

end SlotA1.K4C42.T38b00mpm
