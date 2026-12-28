/- chart R34EQhR1M1: the nodes 0 to 7 with excluded labels above the pieces of its tree of cases, each with its box. -/
import NSFanMeta6R34EQhR1M1_v1
import NSFanC8Defs_v1
import NSFanDagOKR34EQhR1M1_v1
import FK1.DagEq
import NSFanMergeOKR34EQhR1M1_v1
import NSFanMergeKM_v1
import KDecide_v3

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1000

namespace Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.KM8R34EQhR1M1_c8_0

open Smale6AllMasses.CaseIpB2.NSO2.Fan
open Smale6AllMasses.CaseIpB2.NSO2.Tree

def KM : List (Prod Box Nat) := [
  ((Box.mk (0) (1099511627776) (0) (549755813888) (1044536046387) (1154487209165) (0) (3454217652358) (6908435304715) (7771989717804)), 13582287),
  ((Box.mk (824633720832) (1099511627776) (0) (274877906944) (1044536046387) (1154487209165) (0) (863554413089) (6908435304715) (7016379606351)), 49152),
  ((Box.mk (824633720832) (1099511627776) (0) (274877906944) (1044536046387) (1154487209165) (0) (863554413089) (7016379606351) (7124323907987)), 49152),
  ((Box.mk (824633720832) (1099511627776) (274877906944) (549755813888) (1044536046387) (1154487209165) (0) (863554413089) (6908435304715) (7016379606351)), 49152),
  ((Box.mk (824633720832) (1099511627776) (274877906944) (549755813888) (1044536046387) (1154487209165) (0) (863554413089) (7016379606351) (7124323907987)), 49152),
  ((Box.mk (549755813888) (1099511627776) (0) (549755813888) (1044536046387) (1154487209165) (863554413089) (1727108826179) (6908435304715) (7124323907987)), 49152),
  ((Box.mk (824633720832) (1099511627776) (0) (274877906944) (1044536046387) (1154487209165) (0) (863554413089) (7124323907987) (7232268209623)), 49152),
  ((Box.mk (824633720832) (1099511627776) (0) (274877906944) (1044536046387) (1154487209165) (0) (863554413089) (7232268209623) (7340212511259)), 49152)
]

kcheck kmD_0 : FK1.DA.killAtD Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.DGR34EQhR1M1.chart KM 0
theorem km_0 : killAt6 Smale6AllMasses.CaseIpB2.NSO2.Fan.M6R34EQhR1M1.D6 KM 0 = true :=
  Smale6AllMasses.CaseIpB2.NSO2.Fan.C8M.killAtM_imp Smale6AllMasses.CaseIpB2.NSO2.Fan.M6R34EQhR1M1.D6 Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.MGR34EQhR1M1.M KM 0 Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.MGR34EQhR1M1.mergeOK_ok
    (FK1.DA.killAtD_imp Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.DGR34EQhR1M1.chart Smale6AllMasses.CaseIpB2.NSO2.Fan.M6R34EQhR1M1.D6 Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.MGR34EQhR1M1.M KM 0 Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.DGR34EQhR1M1.dagOK_ok kmD_0)
kcheck kmD_1 : FK1.DA.killAtD Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.DGR34EQhR1M1.chart KM 1
theorem km_1 : killAt6 Smale6AllMasses.CaseIpB2.NSO2.Fan.M6R34EQhR1M1.D6 KM 1 = true :=
  Smale6AllMasses.CaseIpB2.NSO2.Fan.C8M.killAtM_imp Smale6AllMasses.CaseIpB2.NSO2.Fan.M6R34EQhR1M1.D6 Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.MGR34EQhR1M1.M KM 1 Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.MGR34EQhR1M1.mergeOK_ok
    (FK1.DA.killAtD_imp Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.DGR34EQhR1M1.chart Smale6AllMasses.CaseIpB2.NSO2.Fan.M6R34EQhR1M1.D6 Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.MGR34EQhR1M1.M KM 1 Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.DGR34EQhR1M1.dagOK_ok kmD_1)
kcheck kmD_2 : FK1.DA.killAtD Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.DGR34EQhR1M1.chart KM 2
theorem km_2 : killAt6 Smale6AllMasses.CaseIpB2.NSO2.Fan.M6R34EQhR1M1.D6 KM 2 = true :=
  Smale6AllMasses.CaseIpB2.NSO2.Fan.C8M.killAtM_imp Smale6AllMasses.CaseIpB2.NSO2.Fan.M6R34EQhR1M1.D6 Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.MGR34EQhR1M1.M KM 2 Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.MGR34EQhR1M1.mergeOK_ok
    (FK1.DA.killAtD_imp Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.DGR34EQhR1M1.chart Smale6AllMasses.CaseIpB2.NSO2.Fan.M6R34EQhR1M1.D6 Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.MGR34EQhR1M1.M KM 2 Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.DGR34EQhR1M1.dagOK_ok kmD_2)
kcheck kmD_3 : FK1.DA.killAtD Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.DGR34EQhR1M1.chart KM 3
theorem km_3 : killAt6 Smale6AllMasses.CaseIpB2.NSO2.Fan.M6R34EQhR1M1.D6 KM 3 = true :=
  Smale6AllMasses.CaseIpB2.NSO2.Fan.C8M.killAtM_imp Smale6AllMasses.CaseIpB2.NSO2.Fan.M6R34EQhR1M1.D6 Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.MGR34EQhR1M1.M KM 3 Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.MGR34EQhR1M1.mergeOK_ok
    (FK1.DA.killAtD_imp Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.DGR34EQhR1M1.chart Smale6AllMasses.CaseIpB2.NSO2.Fan.M6R34EQhR1M1.D6 Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.MGR34EQhR1M1.M KM 3 Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.DGR34EQhR1M1.dagOK_ok kmD_3)
kcheck kmD_4 : FK1.DA.killAtD Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.DGR34EQhR1M1.chart KM 4
theorem km_4 : killAt6 Smale6AllMasses.CaseIpB2.NSO2.Fan.M6R34EQhR1M1.D6 KM 4 = true :=
  Smale6AllMasses.CaseIpB2.NSO2.Fan.C8M.killAtM_imp Smale6AllMasses.CaseIpB2.NSO2.Fan.M6R34EQhR1M1.D6 Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.MGR34EQhR1M1.M KM 4 Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.MGR34EQhR1M1.mergeOK_ok
    (FK1.DA.killAtD_imp Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.DGR34EQhR1M1.chart Smale6AllMasses.CaseIpB2.NSO2.Fan.M6R34EQhR1M1.D6 Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.MGR34EQhR1M1.M KM 4 Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.DGR34EQhR1M1.dagOK_ok kmD_4)
kcheck kmD_5 : FK1.DA.killAtD Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.DGR34EQhR1M1.chart KM 5
theorem km_5 : killAt6 Smale6AllMasses.CaseIpB2.NSO2.Fan.M6R34EQhR1M1.D6 KM 5 = true :=
  Smale6AllMasses.CaseIpB2.NSO2.Fan.C8M.killAtM_imp Smale6AllMasses.CaseIpB2.NSO2.Fan.M6R34EQhR1M1.D6 Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.MGR34EQhR1M1.M KM 5 Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.MGR34EQhR1M1.mergeOK_ok
    (FK1.DA.killAtD_imp Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.DGR34EQhR1M1.chart Smale6AllMasses.CaseIpB2.NSO2.Fan.M6R34EQhR1M1.D6 Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.MGR34EQhR1M1.M KM 5 Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.DGR34EQhR1M1.dagOK_ok kmD_5)
kcheck kmD_6 : FK1.DA.killAtD Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.DGR34EQhR1M1.chart KM 6
theorem km_6 : killAt6 Smale6AllMasses.CaseIpB2.NSO2.Fan.M6R34EQhR1M1.D6 KM 6 = true :=
  Smale6AllMasses.CaseIpB2.NSO2.Fan.C8M.killAtM_imp Smale6AllMasses.CaseIpB2.NSO2.Fan.M6R34EQhR1M1.D6 Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.MGR34EQhR1M1.M KM 6 Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.MGR34EQhR1M1.mergeOK_ok
    (FK1.DA.killAtD_imp Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.DGR34EQhR1M1.chart Smale6AllMasses.CaseIpB2.NSO2.Fan.M6R34EQhR1M1.D6 Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.MGR34EQhR1M1.M KM 6 Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.DGR34EQhR1M1.dagOK_ok kmD_6)
kcheck kmD_7 : FK1.DA.killAtD Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.DGR34EQhR1M1.chart KM 7
theorem km_7 : killAt6 Smale6AllMasses.CaseIpB2.NSO2.Fan.M6R34EQhR1M1.D6 KM 7 = true :=
  Smale6AllMasses.CaseIpB2.NSO2.Fan.C8M.killAtM_imp Smale6AllMasses.CaseIpB2.NSO2.Fan.M6R34EQhR1M1.D6 Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.MGR34EQhR1M1.M KM 7 Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.MGR34EQhR1M1.mergeOK_ok
    (FK1.DA.killAtD_imp Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.DGR34EQhR1M1.chart Smale6AllMasses.CaseIpB2.NSO2.Fan.M6R34EQhR1M1.D6 Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.MGR34EQhR1M1.M KM 7 Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.DGR34EQhR1M1.dagOK_ok kmD_7)

end Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.KM8R34EQhR1M1_c8_0
