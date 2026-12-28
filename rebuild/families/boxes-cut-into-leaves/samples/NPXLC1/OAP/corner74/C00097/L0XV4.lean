import NPXLC1.OAP.corner74.C00097.L0RecV1
import NPXLC1.OAP.corner74.C00097.RecBV1
import NPXLC1.OptA.TabV4

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NPXLC1.OAP.corner74.C00097.L0

open PTM PTMCore1 SPSP1.D3PTM SPSP3.D3PTMB NPXLC1.OptA NPXLC1.OptA5

theorem hlen : R.length = 6 := by decide +kernel

theorem kinds_ok : R.all (fun r => r.kind == 17) = true := by decide +kernel

theorem side_ok : sideB 19 (fun _ => []) R RU = true := by decide +kernel

theorem sep_ok : sepB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) (pairsOf R.length KSM) = true := by decide +kernel

theorem sepS_ok : sepSB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) (quadsOf R.length KNM SGM) = true := by decide +kernel

theorem aff_ok : affB NPXLC1.OAP.corner74.C00097.B.CS NPXLC1.OAP.corner74.C00097.B.HS CS HS CNA HNA KAF = true := by decide +kernel

theorem t0_ok : crossT0BV LAY_n3d8s184 (decTube LAY_n3d8s184 NPXLC1.OAP.corner74.C00097.B.RU).cen (decTube LAY_n3d8s184 RU).cen CNA HNA KAF BNDU = true := by decide +kernel

theorem r0_ok : R.all (fun r => Nat.ble ((decTube LAY_n3d8s184 r).rad.getD 0 0 + BNDU) ((decTube LAY_n3d8s184 NPXLC1.OAP.corner74.C00097.B.RU).rad.getD 0 0)) = true := by decide +kernel

end NPXLC1.OAP.corner74.C00097.L0

#print axioms NPXLC1.OAP.corner74.C00097.L0.kinds_ok
#print axioms NPXLC1.OAP.corner74.C00097.L0.side_ok
#print axioms NPXLC1.OAP.corner74.C00097.L0.sep_ok
#print axioms NPXLC1.OAP.corner74.C00097.L0.sepS_ok
#print axioms NPXLC1.OAP.corner74.C00097.L0.aff_ok
#print axioms NPXLC1.OAP.corner74.C00097.L0.t0_ok
#print axioms NPXLC1.OAP.corner74.C00097.L0.r0_ok
