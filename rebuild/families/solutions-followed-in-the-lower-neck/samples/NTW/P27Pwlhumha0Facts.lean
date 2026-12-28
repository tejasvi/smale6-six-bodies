import PKC.F_w2.CV4
import NTW.P27Pwlhumha0

set_option autoImplicit false
set_option linter.all false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! facts of leaf `NTW.P27Pwlhumha0` (pkBridge2, py/leaf_gen_v4.py): same statement `dep_facts` as in the present facts modules -/

namespace NTW.P27Pwlhumha0F

open PTM PTMCore1 PKBR NPC5.Kinds9E6 NTW.P27Pwlhumha0

theorem f1 : TubeFactsDC NECK1.LAY_n3d9sc96s256 CS HS K_U (decTubeS NECK1.LAY_n3d9sc96s256 R0) K_FW2K (decTubeS NECK1.LAY_n3d9sc96s256 R1) :=
  leaf_dep PKC.F_w2.CV4.chart_W2K box_ok (PKC.U_nw.certU hU) pU (PKC.F_w2.CV4.certJ h1) e1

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

end NTW.P27Pwlhumha0F

#print axioms NTW.P27Pwlhumha0F.dep_facts
