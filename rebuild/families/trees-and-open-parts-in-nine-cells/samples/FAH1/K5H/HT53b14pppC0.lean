import FAH1.K5H.HT53b14pppD
import SlotA1.FahT4All
import SlotA1.FahT4Hole
import SPSP4.SlotHoleKV1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace FAH1.K5H.HT53b14ppp

open HA1.GK HA1.GK.ACR

theorem hole_0 : tbHoleOKP3 h0 = true := SPSP4.SlotK.tbHoleOKP3_of_K (by decide +kernel)
theorem hole_1 : tbHoleOKP3 h1 = true := SPSP4.SlotK.tbHoleOKP3_of_K (by decide +kernel)

theorem lh0_ok : LH0.all tbHoleOKP3 = true := SlotA1.K4.all_cons_of hole_0 (SlotA1.K4.all_cons_of hole_1 (SlotA1.K4.all_nil_of _))

end FAH1.K5H.HT53b14ppp
