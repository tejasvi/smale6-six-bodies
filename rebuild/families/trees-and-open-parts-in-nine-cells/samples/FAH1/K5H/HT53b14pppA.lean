import FAH1.K5H.HT53b14pppD
import FAH1.K5H.HT53b14pppC0
import SlotA1.FahT4Hole
import SlotA1.FahF5All

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace FAH1.K5H.HT53b14ppp

open HA1.GK HA1.GK.ACR L8B.F1.Iv

theorem lh_ok : LH.all tbHoleOKP3 = true := lh0_ok

theorem recs_ok : holeRecsOK 0 FAH1.T5C58.T53b14ppp.Tb LH FAH1.T5C58.T53b14ppp.T (rootPc4 53 (-604462909807314587353088) (-604462909807314587353088)) rootH4 = true := by decide +kernel

/-- `HoleZ` (the tube zero, `w2 ∈ T_b`) on every hole box of the tree -/
theorem holes_z : ∀ hb ∈ holesOf 2 FAH1.T5C58.T53b14ppp.T (rootPc4 53 (-604462909807314587353088) (-604462909807314587353088)) rootH4, HoleZ (betaS0 0) (betaS3 0) (betaS4 0) FAH1.T5C58.T53b14ppp.Tb
    (fun t => hb.1.getD t 0) (fun t => hb.2.getD t 0) :=
  holes_holeZ 0 FAH1.T5C58.T53b14ppp.Tb LH lh_ok FAH1.T5C58.T53b14ppp.T (rootPc4 53 (-604462909807314587353088) (-604462909807314587353088)) rootH4 recs_ok

end FAH1.K5H.HT53b14ppp

#print axioms FAH1.K5H.HT53b14ppp.holes_z
