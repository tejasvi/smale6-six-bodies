import PKC.F_nt.CV1
import PKS.b082b083v36v37s0v0s1v0

set_option autoImplicit false
set_option linter.all false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! facts of leaf `PKS.b082b083v36v37s0v0s1v0` (pkBridge2, py/leaf_gen_v2.py): same statement `dep_facts` as in the present facts modules -/

namespace PKS.b082b083v36v37s0v0s1v0F

open PTM PTMCore1 PKBR NTCHART1.KindsNEV1 PKS.b082b083v36v37s0v0s1v0

theorem f1 : TubeFactsDC NECK1.LAY_n3d9sc96s256 CS HS K_U_NE (decTubeS NECK1.LAY_n3d9sc96s256 R0) K_FNTep (decTubeS NECK1.LAY_n3d9sc96s256 R1) :=
  leaf_dep PKC.F_nt.CV1.chart_NT box_ok (PKC.U_nt.certU hU) pU (PKC.F_nt.CV1.certJ h1) e1

/-- record `i` with parent `j` -/
theorem dep_facts (_hL : LayOK NECK1.LAY_n3d9sc96s256) {i j : Nat} (hi : i < TS.length) (hj : j < TS.length)
    (hpi : PAR.getD i none = some j) (hpj : PAR.getD j none = none)
    (hki : (TS.getD i default).kind < KT.length) (hkj : (TS.getD j default).kind < KT.length) :
    TubeFactsDC NECK1.LAY_n3d9sc96s256 CS HS (KT.getD (TS.getD j default).kind default) (decTubeS NECK1.LAY_n3d9sc96s256 (TS.getD j default))
      (KT.getD (TS.getD i default).kind default) (decTubeS NECK1.LAY_n3d9sc96s256 (TS.getD i default)) := by
  match i, hi, hpi with
  | 0, _, h => exact absurd h (by intro h; cases h)
  | 1, _, h => cases h; exact f1
  | k + 2, h, _ => exact absurd h (by rw [len_ok]; omega)

end PKS.b082b083v36v37s0v0s1v0F

#print axioms PKS.b082b083v36v37s0v0s1v0F.dep_facts
