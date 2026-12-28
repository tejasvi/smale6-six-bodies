import PMSLAB.E2A_PW_b1_U04_a2bRecV1
import PMM.MirPWV1

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace PMSLAB.E2A_PW_b1_U04_a2b
open PTM PTMCore1 PMZ
/-- class 217: the mirror check of its row tube -/
theorem m101 : PMM.PW.chk PTMCut.LAY_n3d4s152 [(nat_lit 3), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 2), (nat_lit 2), (nat_lit 4)] ((nat_lit 24), (nat_lit 12)) (nat_lit 1364824373486127706) CS HS RC101 [(nat_lit 39394124584), (nat_lit 27697489207), (nat_lit 39394494402), (nat_lit 42868122605), (nat_lit 173842908186), (nat_lit 5691086), (nat_lit 1373291879399), (nat_lit 5688247)] = true := by decide +kernel
theorem k101 (hKT : KindsOK LAY_n3d8s184 PMC1.KS3.KT_PW) (hlt : RC101.kind < PMC1.KS3.KT_PW.length) : PMM.KillMQ LAY_n3d8s184 (PMC1.KS3.KT_PW.getD RC101.kind default) CS HS (decTube LAY_n3d8s184 RC101) (fun A => SPSP1.D3PTM.menuB PMZ.PW5.S5 A = true) (PMM.Pos2 (1, 0)) CS HS :=
  PMM.PW.mir ⟨PTMCut.LAY_n3d4s152_ok, by decide, by decide⟩ PTMCut.cut_4_8 rfl box_ok rfl m101 hKT hlt
end PMSLAB.E2A_PW_b1_U04_a2b
#print axioms PMSLAB.E2A_PW_b1_U04_a2b.k101
