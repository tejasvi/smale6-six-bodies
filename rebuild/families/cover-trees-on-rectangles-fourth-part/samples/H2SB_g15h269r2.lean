import HpureHRBoxSeal_v1
import HpureGiant354Master_v1
import H2CellHRMixV1
/-
 H2SB_g15h269r2: HpureHRBox certificate for sub-box g15h269r2 of node c9334,
box [7965/8192, 7967/8192] x [3107565/2097152, 48747/32768]; sharded as in HpureHR354 parts (exact T8A mirror).
Mathlib-free, kernel-checked.
-/

import HpureHRBoxKernel_v1
import HpureHR354Helper_v1

namespace H2SB

open HpureHRBox HpureHR354

private def g15h269r2_dp7_s0 : BoxTree := BoxTree.leaf
private theorem g15h269r2_dp7_s0_ok : checkDP7Tree 66815262720 66832039936 101828689920 102229868544 g15h269r2_dp7_s0 = true := by decide +kernel
private def g15h269r2_t8b_s0 : BoxTree := BoxTree.leaf
private theorem g15h269r2_t8b_s0_ok : checkT8BTree 66815262720 66832039936 101828689920 102229868544 g15h269r2_t8b_s0 = true := by decide +kernel
private def g15h269r2_t8a_s0 : BoxTree := BoxTree.leaf
private theorem g15h269r2_t8a_s0_ok : checkT8ATree 66815262720 66832039936 101828689920 102229868544 g15h269r2_t8a_s0 = true := by decide +kernel
private def g15h269r2_e5_s0 : BoxTree := BoxTree.leaf
private theorem g15h269r2_e5_s0_ok : checkE5Tree 66815262720 66832039936 101828689920 102229868544 g15h269r2_e5_s0 = true := by decide +kernel
private def g15h269r2_e1_s0 : W3Tree := (W3Tree.leaf (CAff2.mk (-343269897640) 0 0 0 (-541523241) 0 0) (CAff2.mk 60414993595 0 0 0 (-36993650) 0 0) (CAff2.mk (-23232933652) 0 0 0 (-23251045) 0 0))
private theorem g15h269r2_e1_s0_ok : checkE1Tree 512848035840 66815262720 66832039936 101828689920 102229868544 g15h269r2_e1_s0 = true := by decide +kernel
private def g15h269r2_e2_s0 : W3Tree := (W3Tree.splitX3 (W3Tree.splitX3 (W3Tree.leaf (CAff2.mk (-251763792170) 0 (-20727781) 0 0 0 0) (CAff2.mk 69363221446 0 (-2901460) 0 0 0 0) (CAff2.mk (-18070383260) 0 (-1536583) 0 0 0 0)) (W3Tree.leaf (CAff2.mk (-251763792170) 0 (-20727781) 0 0 0 0) (CAff2.mk 69363221446 0 (-2901460) 0 0 0 0) (CAff2.mk (-18070383260) 0 (-1536583) 0 0 0 0))) (W3Tree.leaf (CAff2.mk (-251763792170) 0 (-20727781) 0 0 0 0) (CAff2.mk 69363221446 0 (-2901460) 0 0 0 0) (CAff2.mk (-18070383260) 0 (-1536583) 0 0 0 0)))
private theorem g15h269r2_e2_s0_ok : checkE2Tree 406654550016 66815262720 66832039936 101828689920 102229868544 g15h269r2_e2_s0 = true := by decide +kernel
private def g15h269r2_pp_s0 : E3Tree := (E3Tree.leaf (CAff2.mk (-38334831467) (-53674258311) 844610 (-1915085) (-14270895) 25438827 0) (CAff2.mk (-55614472565) 5766820407 (-2571566) (-1496794) 65643044 18795888 0) (CAff2.mk (-26506377706) 60397824876 (-2569915) 37976 35830952 2175757 0) (CAff2.mk 59790997788 (-10458051872) 2487118 3664864 (-46064390) (-28252995) 0) (CAff2.mk 60664683950 (-2032335101) 1809753 (-290961) (-41138710) (-18157477) 0))
private theorem g15h269r2_pp_s0_ok : checkE3Tree 1 1 103079215104 66815262720 66832039936 101828689920 102229868544 g15h269r2_pp_s0 = true := by decide +kernel
private def g15h269r2_pm_s0 : E3Tree := (E3Tree.leaf (CAff2.mk 10640737816 102617903724 (-3158342) 921055 51979955 45701581 0) (CAff2.mk (-83828550461) (-46699915720) (-1563703) (-1968406) (-26405088) 10600275 0) (CAff2.mk (-54813244768) 9215435917 (-2642287) (-2119651) 62212631 21516637 0) (CAff2.mk 72463180911 (-62906243037) 5073433 2299129 (-29284462) (-61051392) 0) (CAff2.mk 55537876502 (-2227180883) 2290899 867873 (-58503035) (-16767102) 0))
private theorem g15h269r2_pm_s0_ok : checkE3Tree 1 (-1) 137438953472 66815262720 66832039936 101828689920 102229868544 g15h269r2_pm_s0 = true := by decide +kernel
private def g15h269r2_mp_s0 : E3Tree := (E3Tree.leaf (CAff2.mk (-5597526130) (-53981820384) 1936148 2164758 (-26470728) (-15620513) 0) (CAff2.mk 55571108270 15488390743 (-4782352) (-1343270) 61702538 18871729 0) (CAff2.mk 45764715359 1284935688 5941429 3164774 (-122680150) (-48728502) 0) (CAff2.mk (-51210897897) 26560916005 2738502 (-5509016) (-32322746) 77779486 0) (CAff2.mk (-44527399602) 10647577948 (-5833727) 1522754 119771087 (-32302201) 0))
private theorem g15h269r2_mp_s0_ok : checkE3Tree (-1) 1 103079215104 66815262720 66832039936 101828689920 102229868544 g15h269r2_mp_s0 = true := by decide +kernel
private def g15h269r2_mm_s0 : E3Tree := (E3Tree.leaf (CAff2.mk (-33482495541) 81662243671 (-1645220) (-5601147) 17054687 106624351 0) (CAff2.mk (-49525550170) (-73054906949) 4122650 2712202 (-71732663) (-62741174) 0) (CAff2.mk 79416021656 (-8234869689) (-2543549) 2781904 60235592 (-42805844) 0) (CAff2.mk 46241514052 (-4794912090) 4312818 1019037 (-96129177) (-11319773) 0) (CAff2.mk (-42649489998) 4422445057 (-4246699) (-911995) 90571560 10242440 0))
private theorem g15h269r2_mm_s0_ok : checkE3Tree (-1) (-1) 103079215104 66815262720 66832039936 101828689920 102229868544 g15h269r2_mm_s0 = true := by decide +kernel
def box_g15h269r2 : CellBox := CellBox.mk ((7965 : Rat) / 8192) ((7967 : Rat) / 8192) ((3107565 : Rat) / 2097152) ((48747 : Rat) / 32768)
def cert_g15h269r2 : CertData := CertData.mk 66815262720 66832039936 101828689920 102229868544 g15h269r2_dp7_s0 g15h269r2_t8b_s0 g15h269r2_t8a_s0 g15h269r2_e5_s0 512848035840 406654550016 g15h269r2_e1_s0 g15h269r2_e2_s0 103079215104 137438953472 103079215104 103079215104 g15h269r2_pp_s0 g15h269r2_pm_s0 g15h269r2_mp_s0 g15h269r2_mm_s0
theorem box_g15h269r2_ok : boxOK box_g15h269r2 = true := by decide +kernel
private theorem hdr_g15h269r2_ok : (intDivLeRat cert_g15h269r2.x2l box_g15h269r2.x2lo && ratLeIntDiv box_g15h269r2.x2hi cert_g15h269r2.x2h && intDivLeRat cert_g15h269r2.x3l box_g15h269r2.x3lo && ratLeIntDiv box_g15h269r2.x3hi cert_g15h269r2.x3h && cubicRadOk box_g15h269r2.x3hi cert_g15h269r2.rE1 && cubicRadOk box_g15h269r2.x2hi cert_g15h269r2.rE2) = true := by decide +kernel
theorem cert_g15h269r2_ok : certsOK box_g15h269r2 cert_g15h269r2 = true := certsOK_of_parts hdr_g15h269r2_ok g15h269r2_dp7_s0_ok g15h269r2_t8b_s0_ok g15h269r2_t8a_s0_ok g15h269r2_e5_s0_ok g15h269r2_e1_s0_ok g15h269r2_e2_s0_ok g15h269r2_pp_s0_ok g15h269r2_pm_s0_ok g15h269r2_mp_s0_ok g15h269r2_mm_s0_ok

end H2SB

set_option autoImplicit false

noncomputable section

namespace H2SB

open HpureHRBox HpureGiant354MasterV1

def spec_g15h269r2 : CellBoxSpec := { cid := 0, xLo := 1175426532376772628971520, xHi := 1175721680281951981797376, yLo := 1791389257731788211486720, yHi := 1798446866722239025250304 }
theorem hR_g15h269r2 : CellHRRealW spec_g15h269r2 :=
  cellHRRealW_of_rat_F7_poly spec_g15h269r2 box_g15h269r2.x2lo box_g15h269r2.x2hi box_g15h269r2.x3lo box_g15h269r2.x3hi
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (hR_box box_g15h269r2 cert_g15h269r2 box_g15h269r2_ok cert_g15h269r2_ok)
theorem leaf_g15h269r2 (U : Set ((ℝ × ℝ) × (Fin 7 → ℂ))) :
    H2CellHRMix.HROut (H2CellHRMix.QBox ((7965 : Rat) / 8192) ((7967 : Rat) / 8192) ((3107565 : Rat) / 2097152) ((48747 : Rat) / 32768)) U :=
  H2CellHRMix.hrOut_of_hR_box box_g15h269r2 cert_g15h269r2 box_g15h269r2_ok cert_g15h269r2_ok U

end H2SB

end

#print axioms H2SB.hR_g15h269r2
#print axioms H2SB.leaf_g15h269r2
