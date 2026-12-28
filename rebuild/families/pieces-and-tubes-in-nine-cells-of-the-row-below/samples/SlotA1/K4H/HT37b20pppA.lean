import SlotA1.K4H.HT37b20pppD
import SlotA1.K4H.HT37b20pppC0
import SlotA1.K4H.HT37b20pppC1
import SlotA1.FahT4Hole
import SlotA1.FahF5All

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace SlotA1.K4H.HT37b20ppp

open HA1.GK HA1.GK.ACR L8B.F1.Iv

theorem lh_ok : LH.all tbHoleOKP3 = true := SlotA1.F5.all_append_of lh0_ok (lh1_ok)

theorem recs_ok : holeRecsOK 0 SlotA1.K4P1.T37b20ppp.Tb LH SlotA1.K4P1.T37b20ppp.T (rootPc4 37 604462909807314587353088 (-604462909807314587353088)) rootH4 = true := by decide +kernel

/-- `HoleZ` (the tube zero, `w2 ∈ T_b`) on every hole box of the tree -/
theorem holes_z : ∀ hb ∈ holesOf 2 SlotA1.K4P1.T37b20ppp.T (rootPc4 37 604462909807314587353088 (-604462909807314587353088)) rootH4, HoleZ (betaS0 0) (betaS3 0) (betaS4 0) SlotA1.K4P1.T37b20ppp.Tb
    (fun t => hb.1.getD t 0) (fun t => hb.2.getD t 0) :=
  holes_holeZ 0 SlotA1.K4P1.T37b20ppp.Tb LH lh_ok SlotA1.K4P1.T37b20ppp.T (rootPc4 37 604462909807314587353088 (-604462909807314587353088)) rootH4 recs_ok

end SlotA1.K4H.HT37b20ppp

#print axioms SlotA1.K4H.HT37b20ppp.holes_z
