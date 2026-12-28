import H2WallLeafV14
import H2CMXpz_c2120R1_c0_dp7_s000
import H2CMXpz_c2120R1_c0_e1_s000
import H2CMXpz_c2120R1_c0_e2_s000
import H2CMXpz_c2120R1_c0_e3_s000
import H2CMXpz_c2120R1_c0_e5_s000
import H2CMXpz_c2120R1_c0_t8a_s000
import H2CMXpz_c2120R1_c0_t8b_s000

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

noncomputable section

namespace H2CMXpz_c2120R1_c0
open L8B.F1.Iv L8B.F1.Geo HpureTM3ProtoV3 HpureHRParDefsV1 H2HRPar6b H2WallLeaf

noncomputable def t8a_tree : HRParTree T8AParLeaf := H2CMXpz_c2120R1_c0_t8a_s000.tr_0
theorem t8a_ok : t8a_tree.checkCover checkT8APar (672937223808924442951680) (680020773533228910772224) (9066943647109718810296320) (9149585060559937601536000) = true :=
  H2CMXpz_c2120R1_c0_t8a_s000.tr_0_ok

noncomputable def t8b_tree : HRParTree T8BParLeaf := H2CMXpz_c2120R1_c0_t8b_s000.tr_0
theorem t8b_ok : t8b_tree.checkCover checkT8BPar (672937223808924442951680) (680020773533228910772224) (9066943647109718810296320) (9149585060559937601536000) = true :=
  H2CMXpz_c2120R1_c0_t8b_s000.tr_0_ok

noncomputable def dp7_tree : HRParTree DP7ParLeaf := H2CMXpz_c2120R1_c0_dp7_s000.tr_0
theorem dp7_ok : dp7_tree.checkCover checkDP7Par (672937223808924442951680) (680020773533228910772224) (9066943647109718810296320) (9149585060559937601536000) = true :=
  H2CMXpz_c2120R1_c0_dp7_s000.tr_0_ok

noncomputable def e5_tree : HRParTree E5ParLeaf := H2CMXpz_c2120R1_c0_e5_s000.tr_0
theorem e5_ok : e5_tree.checkCover checkE5Par (672937223808924442951680) (680020773533228910772224) (9066943647109718810296320) (9149585060559937601536000) = true :=
  H2CMXpz_c2120R1_c0_e5_s000.tr_0_ok

noncomputable def e1_tree : HRParTree E1ParLeaf := H2CMXpz_c2120R1_c0_e1_s000.tr_0
theorem e1_ok : e1_tree.checkCover checkE1Par (672937223808924442951680) (680020773533228910772224) (9066943647109718810296320) (9149585060559937601536000) = true :=
  H2CMXpz_c2120R1_c0_e1_s000.tr_0_ok

noncomputable def e2_tree : HRParTree E2ParLeaf := H2CMXpz_c2120R1_c0_e2_s000.tr_0
theorem e2_ok : e2_tree.checkCover checkE2Par (672937223808924442951680) (680020773533228910772224) (9066943647109718810296320) (9149585060559937601536000) = true :=
  H2CMXpz_c2120R1_c0_e2_s000.tr_0_ok

noncomputable def e3_tree : HRParTree E3UParLeaf := H2CMXpz_c2120R1_c0_e3_s000.tr_0
theorem e3_ok : e3_tree.checkCover checkE3UPar (672937223808924442951680) (680020773533228910772224) (9066943647109718810296320) (9149585060559937601536000) = true :=
  H2CMXpz_c2120R1_c0_e3_s000.tr_0_ok

noncomputable def cert : ParBand7Cert :=
  { xLo := 672937223808924442951680, xHi := 680020773533228910772224, tLo := 9066943647109718810296320, tHi := 9149585060559937601536000, t8a := t8a_tree, t8b := t8b_tree, dp7 := dp7_tree, e5 := e5_tree, e1 := e1_tree, e2 := e2_tree, e3 := e3_tree }
theorem cert_ok : checkPB7 cert = true :=
  pb7_of_parts cert (by decide) t8a_ok t8b_ok dp7_ok e5_ok e1_ok e2_ok e3_ok

theorem leaf (U : Set ((ℝ × ℝ) × (Fin 7 → ℂ))) : H2CellHRMix.HROut (H2CellHRMix.QBox (285/512 : ℚ) (9/16 : ℚ) (129/16 : ℚ) (65/8 : ℚ)) U :=
  H2WallLeaf.hrOut_box_pure cert cert_ok (by norm_num) (by simp only [cert, HpureTM3SoundV3.scR, L8B.F1.Iv.SC]; norm_num) (by simp only [cert, HpureTM3SoundV3.scR, L8B.F1.Iv.SC]; norm_num) (by simp only [cert, HpureTM3SoundV3.scR, L8B.F1.Iv.SC]; norm_num) (by simp only [cert, HpureTM3SoundV3.scR, L8B.F1.Iv.SC]; norm_num) U

end H2CMXpz_c2120R1_c0
