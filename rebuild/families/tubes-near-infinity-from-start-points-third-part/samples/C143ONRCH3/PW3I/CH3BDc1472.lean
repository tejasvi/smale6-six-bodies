import C143ONRCH3.PointWitT0V3
import C143CH3.CH3BDc1472

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-!
C143ONRCH3.PW3I.CH3BDc1472 (c143onrCh3, 2026-12-15; py/gen_pointwit_t0v_v1.py): tight T0V parent witnesses of C143CH3.CH3BDc1472 (box 206813739138154496 351843720888320 49818047220809728 278451319734272)
at the col-3 CH3 leave steps of c143onrCasm1 (seams/ch3_leave_steps_c3t8_v1.tsv): per step `K_c<child>_p<parent>` (chart-0
point anchors), `chk_..` (pwChkNP2, decide +kernel), `W_..` (= pwW2 K_..), `wit_.. ay : VWitOK (a2c / scaleR) (a3c / scaleR)
(T0V.t0V 206813739138154496 351843720888320 49818047220809728 278451319734272 C143CH3.CH3BDc1472.boxTrees ay) W_..` via C143ONRCH3.PointWitT0V3.pw_wit_okNP2 (chart-3 point anchors, non-point seeds). Standard axioms only.
-/

namespace C143ONRCH3.PW3I.CH3BDc1472

open Smale6AllMasses.C143NonReal.TM2Sound
open Smale6AllMasses.C143NonReal.TM2CheckV1
open Smale6AllMasses.C143NonReal.FastCheckV2
open Smale6AllMasses.C143NonReal.FastArithSound
open Smale6AllMasses.C143NonReal.T0PersistBridge
open L8B.Persist
open Smale6AllMasses.C143NonReal.T0ChartTopology
open Smale6AllMasses.C143NonReal.CollarC.TreeG
open Smale6AllMasses.C143NonReal.TM2ArithSound
open Smale6AllMasses.C143NonReal.FastKrawSound
open Smale6AllMasses.C143NonReal.TM2ChartDeriv
open Smale6AllMasses.C143NonReal.T0TubeCert
open Smale6AllMasses.C143NonReal.T0BoxStep
open Smale6AllMasses.C143NonReal.CollarC
open Smale6AllMasses.C143NonReal.CollarC.Chain
open Smale6AllMasses.C143NonReal.CollarC.T0V
open C143ONRCH3.PointWitT0V1
open C143ONRCH3.PointWitT0V2
open C143ONRCH3.PointWitT0V3

noncomputable section

/-- step child 1453 <- parent 1472 (steps row 5), seed (206461895417266176, 49968875018999125) -/
def K_c1453_p1472 : List TM2LeafCert := [TM2LeafCert.mk 3 0 (Vec6CInt.mk (CInt.mk 86129884729651782 0) (CInt.mk 285607320310350404 0) (CInt.mk (-6537471120505002749) 0) (CInt.mk 446181680446941371 0) (CInt.mk (-1437388994251822287) 0) (CInt.mk 795298740229718286 0)) (Vec6CInt.mk (CInt.mk 0 0) (CInt.mk 0 0) (CInt.mk 0 0) (CInt.mk 0 0) (CInt.mk 0 0) (CInt.mk 0 0)) (Vec6CInt.mk (CInt.mk 0 0) (CInt.mk 0 0) (CInt.mk 0 0) (CInt.mk 0 0) (CInt.mk 0 0) (CInt.mk 0 0)) (Vec6CInt.mk (CInt.mk 0 0) (CInt.mk 0 0) (CInt.mk 0 0) (CInt.mk 0 0) (CInt.mk 0 0) (CInt.mk 0 0)) (Vec6CInt.mk (CInt.mk 0 0) (CInt.mk 0 0) (CInt.mk 0 0) (CInt.mk 0 0) (CInt.mk 0 0) (CInt.mk 0 0)) (Vec6CInt.mk (CInt.mk 0 0) (CInt.mk 0 0) (CInt.mk 0 0) (CInt.mk 0 0) (CInt.mk 0 0) (CInt.mk 0 0)) (Vec6Int.mk 13737710726 7471533102 8002032378 170140873 21015051793 4202110017) (YPrec.const (Mat6CInt.mk (Vec6CInt.mk (CInt.mk (-96791217884353165227) 0) (CInt.mk 187015212154579969 0) (CInt.mk 1036806667546513050431 0) (CInt.mk (-42038725585963567058) 0) (CInt.mk 118060025816364288726 0) (CInt.mk (-79782562951462563005) 0)) (Vec6CInt.mk (CInt.mk 32469724145322436505 0) (CInt.mk (-96754257399152277) 0) (CInt.mk (-636236113032857305875) 0) (CInt.mk 15019196165874670697 0) (CInt.mk (-61298178172479489243) 0) (CInt.mk 1928486793536312130 0)) (Vec6CInt.mk (CInt.mk (-34544866177339818506) 0) (CInt.mk 102791470185847474 0) (CInt.mk 675657077997782405826 0) (CInt.mk (-22512641937142202760) 0) (CInt.mk 65122414451560382057 0) (CInt.mk (-2158588132568106381) 0)) (Vec6CInt.mk (CInt.mk (-507933696242507124) 0) (CInt.mk (-37317540092047900) 0) (CInt.mk 14296359256896100088 0) (CInt.mk (-438184120680484931) 0) (CInt.mk 1285596955990219486 0) (CInt.mk 343838087434124241 0)) (Vec6CInt.mk (CInt.mk (-136526807459417374388) 0) (CInt.mk 407871878279993810 0) (CInt.mk 1609428496768360566571 0) (CInt.mk (-89281877734422536133) 0) (CInt.mk 258409553339959057028 0) (CInt.mk (-7345714450294192522) 0)) (Vec6CInt.mk (CInt.mk (-90286956636890235050) 0) (CInt.mk (-43174054811529526) 0) (CInt.mk (-283425920760711855004) 0) (CInt.mk 17949580292782316916 0) (CInt.mk (-27351661325611493378) 0) (CInt.mk 1048850936201446308 0))))]

theorem chk_c1453_p1472 : pwChkNP2 206813739138154496 351843720888320 49818047220809728 278451319734272 C143CH3.CH3BDc1472.boxTrees 206461895417266176 49968875018999125 K_c1453_p1472 = true := by
  decide +kernel

def W_c1453_p1472 : List Vec6CIv := pwW2 K_c1453_p1472

theorem wit_c1453_p1472 (ay : Real) :
    VWitOK (((206461895417266176 : Int) : Real) / scaleR) (((49968875018999125 : Int) : Real) / scaleR)
      (t0V 206813739138154496 351843720888320 49818047220809728 278451319734272 C143CH3.CH3BDc1472.boxTrees ay) W_c1453_p1472 :=
  pw_wit_okNP2 C143CH3.CH3BDc1472.boxTrees_ok 206461895417266176 49968875018999125 K_c1453_p1472 chk_c1453_p1472 ay

end

end C143ONRCH3.PW3I.CH3BDc1472

#print axioms C143ONRCH3.PW3I.CH3BDc1472.wit_c1453_p1472
