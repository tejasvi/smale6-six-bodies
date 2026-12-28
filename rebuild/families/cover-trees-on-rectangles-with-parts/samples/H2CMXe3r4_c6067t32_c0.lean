import H2WallLeafV14
import H2CMXe3r4_c6067t32_c0_dp7_s000
import H2CMXe3r4_c6067t32_c0_e1_s000
import H2CMXe3r4_c6067t32_c0_e2_s000
import H2CMXe3r4_c6067t32_c0_e3_s000
import H2CMXe3r4_c6067t32_c0_e5_s000
import H2CMXe3r4_c6067t32_c0_t8a_s000
import H2CMXe3r4_c6067t32_c0_t8b_s000

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

noncomputable section

namespace H2CMXe3r4_c6067t32_c0
open L8B.F1.Iv L8B.F1.Geo HpureTM3ProtoV3 HpureHRParDefsV1 H2HRPar6b H2WallLeaf

noncomputable def t8a_tree : HRParTree T8AParLeaf := H2CMXe3r4_c6067t32_c0_t8a_s000.tr_0
theorem t8a_ok : t8a_tree.checkCover checkT8APar (528905046081400263933952) (604462909807314587353088) (8311365009850575576104960) (8462480737302404222943232) = true :=
  H2CMXe3r4_c6067t32_c0_t8a_s000.tr_0_ok

noncomputable def t8b_tree : HRParTree T8BParLeaf := H2CMXe3r4_c6067t32_c0_t8b_s000.tr_0
theorem t8b_ok : t8b_tree.checkCover checkT8BPar (528905046081400263933952) (604462909807314587353088) (8311365009850575576104960) (8462480737302404222943232) = true :=
  H2CMXe3r4_c6067t32_c0_t8b_s000.tr_0_ok

noncomputable def dp7_tree : HRParTree DP7ParLeaf := H2CMXe3r4_c6067t32_c0_dp7_s000.tr_0
theorem dp7_ok : dp7_tree.checkCover checkDP7Par (528905046081400263933952) (604462909807314587353088) (8311365009850575576104960) (8462480737302404222943232) = true :=
  H2CMXe3r4_c6067t32_c0_dp7_s000.tr_0_ok

noncomputable def e5_tree : HRParTree E5ParLeaf := H2CMXe3r4_c6067t32_c0_e5_s000.tr_0
theorem e5_ok : e5_tree.checkCover checkE5Par (528905046081400263933952) (604462909807314587353088) (8311365009850575576104960) (8462480737302404222943232) = true :=
  H2CMXe3r4_c6067t32_c0_e5_s000.tr_0_ok

noncomputable def e1_tree : HRParTree E1ParLeaf := H2CMXe3r4_c6067t32_c0_e1_s000.tr_0
theorem e1_ok : e1_tree.checkCover checkE1Par (528905046081400263933952) (604462909807314587353088) (8311365009850575576104960) (8462480737302404222943232) = true :=
  H2CMXe3r4_c6067t32_c0_e1_s000.tr_0_ok

noncomputable def e2_tree : HRParTree E2ParLeaf := H2CMXe3r4_c6067t32_c0_e2_s000.tr_0
theorem e2_ok : e2_tree.checkCover checkE2Par (528905046081400263933952) (604462909807314587353088) (8311365009850575576104960) (8462480737302404222943232) = true :=
  H2CMXe3r4_c6067t32_c0_e2_s000.tr_0_ok

noncomputable def e3_tree : HRParTree E3UParLeaf := (HRParTree.splitX (566683977944357425643520) (HRParTree.splitT (8386922873576489899524096) H2CMXe3r4_c6067t32_c0_e3_s000.tr_0 H2CMXe3r4_c6067t32_c0_e3_s000.tr_1) (HRParTree.splitT (8386922873576489899524096) (HRParTree.splitX (585573443875836006498304) H2CMXe3r4_c6067t32_c0_e3_s000.tr_2 (HRParTree.splitT (8349143941713532737814528) (HRParTree.splitX (595018176841575296925696) H2CMXe3r4_c6067t32_c0_e3_s000.tr_3 (HRParTree.splitT (8330254475782054156959744) H2CMXe3r4_c6067t32_c0_e3_s000.tr_4 H2CMXe3r4_c6067t32_c0_e3_s000.tr_5)) (HRParTree.splitX (595018176841575296925696) H2CMXe3r4_c6067t32_c0_e3_s000.tr_6 (HRParTree.splitT (8368033407645011318669312) H2CMXe3r4_c6067t32_c0_e3_s000.tr_7 H2CMXe3r4_c6067t32_c0_e3_s000.tr_8)))) (HRParTree.splitX (585573443875836006498304) H2CMXe3r4_c6067t32_c0_e3_s000.tr_9 (HRParTree.splitT (8424701805439447061233664) H2CMXe3r4_c6067t32_c0_e3_s000.tr_10 H2CMXe3r4_c6067t32_c0_e3_s000.tr_11))))
theorem e3_ok : e3_tree.checkCover checkE3UPar (528905046081400263933952) (604462909807314587353088) (8311365009850575576104960) (8462480737302404222943232) = true :=
  (hrParCover_splitX (by decide) (by decide) (hrParCover_splitT (by decide) (by decide) H2CMXe3r4_c6067t32_c0_e3_s000.tr_0_ok H2CMXe3r4_c6067t32_c0_e3_s000.tr_1_ok) (hrParCover_splitT (by decide) (by decide) (hrParCover_splitX (by decide) (by decide) H2CMXe3r4_c6067t32_c0_e3_s000.tr_2_ok (hrParCover_splitT (by decide) (by decide) (hrParCover_splitX (by decide) (by decide) H2CMXe3r4_c6067t32_c0_e3_s000.tr_3_ok (hrParCover_splitT (by decide) (by decide) H2CMXe3r4_c6067t32_c0_e3_s000.tr_4_ok H2CMXe3r4_c6067t32_c0_e3_s000.tr_5_ok)) (hrParCover_splitX (by decide) (by decide) H2CMXe3r4_c6067t32_c0_e3_s000.tr_6_ok (hrParCover_splitT (by decide) (by decide) H2CMXe3r4_c6067t32_c0_e3_s000.tr_7_ok H2CMXe3r4_c6067t32_c0_e3_s000.tr_8_ok)))) (hrParCover_splitX (by decide) (by decide) H2CMXe3r4_c6067t32_c0_e3_s000.tr_9_ok (hrParCover_splitT (by decide) (by decide) H2CMXe3r4_c6067t32_c0_e3_s000.tr_10_ok H2CMXe3r4_c6067t32_c0_e3_s000.tr_11_ok))))

noncomputable def cert : ParBand7Cert :=
  { xLo := 528905046081400263933952, xHi := 604462909807314587353088, tLo := 8311365009850575576104960, tHi := 8462480737302404222943232, t8a := t8a_tree, t8b := t8b_tree, dp7 := dp7_tree, e5 := e5_tree, e1 := e1_tree, e2 := e2_tree, e3 := e3_tree }
theorem cert_ok : checkPB7 cert = true :=
  pb7_of_parts cert (by decide) t8a_ok t8b_ok dp7_ok e5_ok e1_ok e2_ok e3_ok

theorem leaf (U : Set ((ℝ × ℝ) × (Fin 7 → ℂ))) : H2CellHRMix.HROut (H2CellHRMix.QBox (7/16 : ℚ) (1/2 : ℚ) (59/8 : ℚ) (119/16 : ℚ)) U :=
  H2WallLeaf.hrOut_box_pure cert cert_ok (by norm_num) (by simp only [cert, HpureTM3SoundV3.scR, L8B.F1.Iv.SC]; norm_num) (by simp only [cert, HpureTM3SoundV3.scR, L8B.F1.Iv.SC]; norm_num) (by simp only [cert, HpureTM3SoundV3.scR, L8B.F1.Iv.SC]; norm_num) (by simp only [cert, HpureTM3SoundV3.scR, L8B.F1.Iv.SC]; norm_num) U

end H2CMXe3r4_c6067t32_c0
