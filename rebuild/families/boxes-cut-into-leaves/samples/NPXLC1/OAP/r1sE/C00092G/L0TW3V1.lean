import NPXLC1.OAP.r1sE.C00092G.L0XV3
import NPBS3P.KTCornWP3V3
import NPBS3P.TabCornWP3V3

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NPXLC1.OAP.r1sE.C00092G.L0

open PTM PTMCore1 SPSP1.D3PTM SPSP3.D3PTMB NPXLC1.OptA

theorem t0 : chunkBC LAY_n3d8s184 NPBS3P.KS5.KT_W (pins LAY_n3d8s184 CS HS) R 0 1 = true := by decide +kernel

theorem c1 : chunkBC LAY_n3d8s184 NPBS3P.KS5.KT_W (pins LAY_n3d8s184 CS HS) R 0 1 = true := t0

theorem chunk_all : chunkBC LAY_n3d8s184 NPBS3P.KS5.KT_W (pins LAY_n3d8s184 CS HS) R 0 R.length = true := by
  rw [hlen]
  exact c1

theorem tubeU_ok : tubeBC LAY_n3d8s184 NPBS3P.KS5.KT_W (pins LAY_n3d8s184 CS HS) RU = true := by decide +kernel

theorem menu_ok : menuSideB NPBS3P.CT.TabCornWP3V3.tab_n3d8.specM R = true := by decide +kernel

theorem hks_ok : hksBNb2 R KSM KNM SGM NPBS3P.CT.TabCornWP3V3.tab_n3d8.ckT NPBS3P.CT.TabCornWP3V3.tab_n3d8.xdT = true := by decide +kernel

theorem rule_ok : crossRuleB NPBS3P.CT.TabCornWP3V3.tab_n3d8.ckT NPBS3P.CT.TabCornWP3V3.tab_n3d8.xdT 13 NPXLC1.OAP.r1sE.C00092G.B.R KSX 1 = true := by decide +kernel

end NPXLC1.OAP.r1sE.C00092G.L0

#print axioms NPXLC1.OAP.r1sE.C00092G.L0.chunk_all
#print axioms NPXLC1.OAP.r1sE.C00092G.L0.tubeU_ok
#print axioms NPXLC1.OAP.r1sE.C00092G.L0.menu_ok
#print axioms NPXLC1.OAP.r1sE.C00092G.L0.hks_ok
#print axioms NPXLC1.OAP.r1sE.C00092G.L0.rule_ok
