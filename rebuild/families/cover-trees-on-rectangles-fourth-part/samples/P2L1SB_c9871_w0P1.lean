/-
 P2L1SB_c9871_w0P1: HpureHRBox certificate for sub-box c9871_w0P1 of node c9871,
box [21241/65536, 21257/65536] x [51745/65536, 51761/65536]; sharded as in HpureHR354 parts (exact T8A mirror).
Mathlib-free, kernel-checked.
-/

import HpureHRBoxKernel_v1
import HpureHR354Helper_v1

namespace P2L1SB

open HpureHRBox HpureHR354

private def c9871_w0P1_dp7_s0 : BoxTree := BoxTree.leaf
private theorem c9871_w0P1_dp7_s0_ok : checkDP7Tree 22272802816 22289580032 54258565120 54275342336 c9871_w0P1_dp7_s0 = true := by decide +kernel
private def c9871_w0P1_t8b_s0 : BoxTree := BoxTree.leaf
private theorem c9871_w0P1_t8b_s0_ok : checkT8BTree 22272802816 22289580032 54258565120 54275342336 c9871_w0P1_t8b_s0 = true := by decide +kernel
private def c9871_w0P1_t8a_s0 : BoxTree := BoxTree.leaf
private theorem c9871_w0P1_t8a_s0_ok : checkT8ATree 22272802816 22289580032 54258565120 54275342336 c9871_w0P1_t8a_s0 = true := by decide +kernel
private def c9871_w0P1_e5_s0 : BoxTree := BoxTree.leaf
private theorem c9871_w0P1_e5_s0_ok : checkE5Tree 22272802816 22289580032 54258565120 54275342336 c9871_w0P1_e5_s0 = true := by decide +kernel
private def c9871_w0P1_e1_s0 : W3Tree := (W3Tree.leaf (CAff2.mk (-221530079493) 0 0 0 (-19619757) 0 0) (CAff2.mk 74298909180 0 0 0 (-3735444) 0 0) (CAff2.mk (-15569690871) 0 0 0 (-1810623) 0 0))
private theorem c9871_w0P1_e1_s0_ok : checkE1Tree 368984457216 22272802816 22289580032 54258565120 54275342336 c9871_w0P1_e1_s0 = true := by decide +kernel
private def c9871_w0P1_e2_s0 : W3Tree := (W3Tree.leaf (CAff2.mk (-154260618598) 0 (-15280103) 0 0 0 0) (CAff2.mk 94625386015 0 (-7327673) 0 0 0 0) (CAff2.mk (-7208341689) 0 (-2558048) 0 0 0 0))
private theorem c9871_w0P1_e2_s0_ok : checkE2Tree 273027170304 22272802816 22289580032 54258565120 54275342336 c9871_w0P1_e2_s0 = true := by decide +kernel
private def c9871_w0P1_pp_s0 : E3Tree := (E3Tree.leaf (CAff2.mk (-38400717111) (-47880019041) 137490 (-3611561) (-417187) 2163314 0) (CAff2.mk (-62651972086) 11235209747 4422 (-3572277) 2531812 1976950 0) (CAff2.mk (-19370503513) 58239976748 (-5049208) 1199111 3235850 (-427184) 0) (CAff2.mk 57924607839 (-23550735998) 3858202 6770694 (-3563170) (-4048590) 0) (CAff2.mk 62498584872 1955568544 1049094 (-785967) (-1787306) 335510 0))
private theorem c9871_w0P1_pp_s0_ok : checkE3Tree 1 1 103079215104 22272802816 22289580032 54258565120 54275342336 c9871_w0P1_pp_s0 = true := by decide +kernel
private def c9871_w0P1_pm_s0 : E3Tree := (E3Tree.leaf (CAff2.mk 15039312164 83865151343 (-4269100) 2853123 3443989 1059060 0) (CAff2.mk 49210209479 (-61386235454) 9486373 3618492 (-4710377) (-3561317) 0) (CAff2.mk 60550500294 (-1577912980) 267698 274140 (-1722257) (-674088) 0) (CAff2.mk (-67474293205) (-40461517232) (-3168594) (-763740) 137289 96865 0) (CAff2.mk (-57325728732) 19560514322 (-2316377) (-5982015) 2851357 3079479 0))
private theorem c9871_w0P1_pm_s0_ok : checkE3Tree 1 (-1) 103079215104 22272802816 22289580032 54258565120 54275342336 c9871_w0P1_pm_s0 = true := by decide +kernel
private def c9871_w0P1_mp_s0 : E3Tree := (E3Tree.leaf (CAff2.mk (-11102405964) (-61911405679) 3820303 1622935 (-2446886) (-248975) 0) (CAff2.mk (-56965743296) 36730785630 200314 (-5992656) 736748 4210809 0) (CAff2.mk (-46568189052) 13786861310 (-3586048) (-772611) 4797920 (-626806) 0) (CAff2.mk 66179276776 14647520192 (-3888098) 1760403 1873602 (-771237) 0) (CAff2.mk 48457061537 (-3253761453) 3453529 3381928 (-4961384) (-2563792) 0))
private theorem c9871_w0P1_mp_s0_ok : checkE3Tree (-1) 1 103079215104 22272802816 22289580032 54258565120 54275342336 c9871_w0P1_mp_s0 = true := by decide +kernel
private def c9871_w0P1_mm_s0 : E3Tree := (E3Tree.leaf (CAff2.mk (-54245223789) (-70227913425) 5410734 1358891 (-4503801) (-2241105) 0) (CAff2.mk (-26462244158) 84700966712 (-4754519) (-6077306) 2923794 5655992 0) (CAff2.mk 73899897486 (-13252269974) 465863 4129129 2080323 (-3240464) 0) (CAff2.mk 51537823196 (-9242139302) 2221507 2539545 (-4855016) (-1129094) 0) (CAff2.mk (-44730252735) 8021355989 (-3343585) (-1950258) 4354699 954672 0))
private theorem c9871_w0P1_mm_s0_ok : checkE3Tree (-1) (-1) 103079215104 22272802816 22289580032 54258565120 54275342336 c9871_w0P1_mm_s0 = true := by decide +kernel
def box_c9871_w0P1 : CellBox := CellBox.mk ((21241 : Rat) / 65536) ((21257 : Rat) / 65536) ((51745 : Rat) / 65536) ((51761 : Rat) / 65536)
def cert_c9871_w0P1 : CertData := CertData.mk 22272802816 22289580032 54258565120 54275342336 c9871_w0P1_dp7_s0 c9871_w0P1_t8b_s0 c9871_w0P1_t8a_s0 c9871_w0P1_e5_s0 368984457216 273027170304 c9871_w0P1_e1_s0 c9871_w0P1_e2_s0 103079215104 103079215104 103079215104 103079215104 c9871_w0P1_pp_s0 c9871_w0P1_pm_s0 c9871_w0P1_mp_s0 c9871_w0P1_mm_s0
theorem box_c9871_w0P1_ok : boxOK box_c9871_w0P1 = true := by decide +kernel
private theorem hdr_c9871_w0P1_ok : (intDivLeRat cert_c9871_w0P1.x2l box_c9871_w0P1.x2lo && ratLeIntDiv box_c9871_w0P1.x2hi cert_c9871_w0P1.x2h && intDivLeRat cert_c9871_w0P1.x3l box_c9871_w0P1.x3lo && ratLeIntDiv box_c9871_w0P1.x3hi cert_c9871_w0P1.x3h && cubicRadOk box_c9871_w0P1.x3hi cert_c9871_w0P1.rE1 && cubicRadOk box_c9871_w0P1.x2hi cert_c9871_w0P1.rE2) = true := by decide +kernel
theorem cert_c9871_w0P1_ok : certsOK box_c9871_w0P1 cert_c9871_w0P1 = true := certsOK_of_parts hdr_c9871_w0P1_ok c9871_w0P1_dp7_s0_ok c9871_w0P1_t8b_s0_ok c9871_w0P1_t8a_s0_ok c9871_w0P1_e5_s0_ok c9871_w0P1_e1_s0_ok c9871_w0P1_e2_s0_ok c9871_w0P1_pp_s0_ok c9871_w0P1_pm_s0_ok c9871_w0P1_mp_s0_ok c9871_w0P1_mm_s0_ok

end P2L1SB
