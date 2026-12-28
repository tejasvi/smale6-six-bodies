import SlotA1.K4H.HT37b20pppD
import SlotA1.FahT4All
import SlotA1.FahT4Hole
import SPSP4.SlotHoleKV1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace SlotA1.K4H.HT37b20ppp

open HA1.GK HA1.GK.ACR

theorem hole_0 : tbHoleOKP3 h0 = true := SPSP4.SlotK.tbHoleOKP3_of_K (by decide +kernel)
theorem hole_1 : tbHoleOKP3 h1 = true := SPSP4.SlotK.tbHoleOKP3_of_K (by decide +kernel)
theorem hole_2 : tbHoleOKP3 h2 = true := SPSP4.SlotK.tbHoleOKP3_of_K (by decide +kernel)
theorem hole_3 : tbHoleOKP3 h3 = true := SPSP4.SlotK.tbHoleOKP3_of_K (by decide +kernel)
theorem hole_4 : tbHoleOKP3 h4 = true := SPSP4.SlotK.tbHoleOKP3_of_K (by decide +kernel)
theorem hole_5 : tbHoleOKP3 h5 = true := SPSP4.SlotK.tbHoleOKP3_of_K (by decide +kernel)
theorem hole_6 : tbHoleOKP3 h6 = true := SPSP4.SlotK.tbHoleOKP3_of_K (by decide +kernel)
theorem hole_7 : tbHoleOKP3 h7 = true := SPSP4.SlotK.tbHoleOKP3_of_K (by decide +kernel)
theorem hole_8 : tbHoleOKP3 h8 = true := SPSP4.SlotK.tbHoleOKP3_of_K (by decide +kernel)
theorem hole_9 : tbHoleOKP3 h9 = true := SPSP4.SlotK.tbHoleOKP3_of_K (by decide +kernel)
theorem hole_10 : tbHoleOKP3 h10 = true := SPSP4.SlotK.tbHoleOKP3_of_K (by decide +kernel)
theorem hole_11 : tbHoleOKP3 h11 = true := SPSP4.SlotK.tbHoleOKP3_of_K (by decide +kernel)
theorem hole_12 : tbHoleOKP3 h12 = true := SPSP4.SlotK.tbHoleOKP3_of_K (by decide +kernel)
theorem hole_13 : tbHoleOKP3 h13 = true := SPSP4.SlotK.tbHoleOKP3_of_K (by decide +kernel)
theorem hole_14 : tbHoleOKP3 h14 = true := SPSP4.SlotK.tbHoleOKP3_of_K (by decide +kernel)
theorem hole_15 : tbHoleOKP3 h15 = true := SPSP4.SlotK.tbHoleOKP3_of_K (by decide +kernel)
theorem hole_16 : tbHoleOKP3 h16 = true := SPSP4.SlotK.tbHoleOKP3_of_K (by decide +kernel)
theorem hole_17 : tbHoleOKP3 h17 = true := SPSP4.SlotK.tbHoleOKP3_of_K (by decide +kernel)
theorem hole_18 : tbHoleOKP3 h18 = true := SPSP4.SlotK.tbHoleOKP3_of_K (by decide +kernel)
theorem hole_19 : tbHoleOKP3 h19 = true := SPSP4.SlotK.tbHoleOKP3_of_K (by decide +kernel)

theorem lh0_ok : LH0.all tbHoleOKP3 = true := SlotA1.K4.all_cons_of hole_0 (SlotA1.K4.all_cons_of hole_1 (SlotA1.K4.all_cons_of hole_2 (SlotA1.K4.all_cons_of hole_3 (SlotA1.K4.all_cons_of hole_4 (SlotA1.K4.all_cons_of hole_5 (SlotA1.K4.all_cons_of hole_6 (SlotA1.K4.all_cons_of hole_7 (SlotA1.K4.all_cons_of hole_8 (SlotA1.K4.all_cons_of hole_9 (SlotA1.K4.all_cons_of hole_10 (SlotA1.K4.all_cons_of hole_11 (SlotA1.K4.all_cons_of hole_12 (SlotA1.K4.all_cons_of hole_13 (SlotA1.K4.all_cons_of hole_14 (SlotA1.K4.all_cons_of hole_15 (SlotA1.K4.all_cons_of hole_16 (SlotA1.K4.all_cons_of hole_17 (SlotA1.K4.all_cons_of hole_18 (SlotA1.K4.all_cons_of hole_19 (SlotA1.K4.all_nil_of _))))))))))))))))))))

end SlotA1.K4H.HT37b20ppp
