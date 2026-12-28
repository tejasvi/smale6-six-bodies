/- chart R34EQhnRdM0: the pieces 100030 to 100030 of its tree of cases, 6 ends; each with its box, the labels still open there and its own small tree. -/
import NSFanMeta6R34EQhnRdM0_v1
import NSFanC8Defs_v1
import NSFanDagOKR34EQhnRdM0_v1
import FK1.DagH
import NSFanMergeOKR34EQhnRdM0_v1
import NSFanMergeKM_v1
import KDecide_v3

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1000

namespace Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.K8R34EQhnRdM0_c8_100030

open Smale6AllMasses.CaseIpB2.NSO2.Fan
open Smale6AllMasses.CaseIpB2.NSO2.Tree

def CK : List (Prod Box (Prod Nat FTree)) := [
  ((Box.mk (1090921693184) (1099511627776) (962072674304) (970662608896) (1058279941734) (1072023837081) (1565192373724) (1619164524542) (4695577121173) (4722563196582)), (16777215, (.split 3 (1592178449133) (.split 0 (1095216660480) (.kill 16777215 .done) (.kill 16777215 .done)) (.split 2 (1065151889407) (.split 0 (1095216660480) (.kill 16777215 .done) (.kill 16777215 .done)) (.split 0 (1095216660480) (.kill 16777215 .done) (.kill 16777215 .done))))))
]

-- entries 0..0: 6 leaves
kcheck ckD_0 : FK1.DA.chunkRangeOKDH Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.DGR34EQhnRdM0.chart Smale6AllMasses.CaseIpB2.NSO2.Fan.M6R34EQhnRdM0.D6.dom CK 0 1
theorem ck_0 : chunkRangeOK6 Smale6AllMasses.CaseIpB2.NSO2.Fan.M6R34EQhnRdM0.D6 CK 0 1 = true :=
  Smale6AllMasses.CaseIpB2.NSO2.Fan.C8M.chunkRangeOKM_imp Smale6AllMasses.CaseIpB2.NSO2.Fan.M6R34EQhnRdM0.D6 Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.MGR34EQhnRdM0.M CK 0 1 Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.MGR34EQhnRdM0.mergeOK_ok
    (FK1.DA.chunkRangeOKDH_imp Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.DGR34EQhnRdM0.chart Smale6AllMasses.CaseIpB2.NSO2.Fan.M6R34EQhnRdM0.D6 Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.MGR34EQhnRdM0.M CK 0 1 Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.DGR34EQhnRdM0.dagOK_ok ckD_0)

end Smale6AllMasses.CaseIpB2.NSO2.Fan.C8.K8R34EQhnRdM0_c8_100030
