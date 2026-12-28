import H2WallLeafV14
import C13W_c8909A00_c0_dp7_s000
import C13W_c8909A00_c0_e1_s000
import C13W_c8909A00_c0_e2_s000
import C13W_c8909A00_c0_e3_s000
import C13W_c8909A00_c0_e5_s000
import C13W_c8909A00_c0_t8a_s000
import C13W_c8909A00_c0_t8b_s000

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

noncomputable section

namespace C13W_c8909A00_c0
open L8B.F1.Iv L8B.F1.Geo HpureTM3ProtoV3 HpureHRParDefsV1 H2HRPar6b H2WallLeaf

noncomputable def t8a_tree : HRParTree T8AParLeaf := C13W_c8909A00_c0_t8a_s000.tr_0
theorem t8a_ok : t8a_tree.checkCover checkT8APar (1208925819614629174706176) (1211287002856063997313024) (656704089024060037529600) (689465506498968201199616) = true :=
  C13W_c8909A00_c0_t8a_s000.tr_0_ok

noncomputable def t8b_tree : HRParTree T8BParLeaf := C13W_c8909A00_c0_t8b_s000.tr_0
theorem t8b_ok : t8b_tree.checkCover checkT8BPar (1208925819614629174706176) (1211287002856063997313024) (656704089024060037529600) (689465506498968201199616) = true :=
  C13W_c8909A00_c0_t8b_s000.tr_0_ok

noncomputable def dp7_tree : HRParTree DP7ParLeaf := C13W_c8909A00_c0_dp7_s000.tr_0
theorem dp7_ok : dp7_tree.checkCover checkDP7Par (1208925819614629174706176) (1211287002856063997313024) (656704089024060037529600) (689465506498968201199616) = true :=
  C13W_c8909A00_c0_dp7_s000.tr_0_ok

noncomputable def e5_tree : HRParTree E5ParLeaf := C13W_c8909A00_c0_e5_s000.tr_0
theorem e5_ok : e5_tree.checkCover checkE5Par (1208925819614629174706176) (1211287002856063997313024) (656704089024060037529600) (689465506498968201199616) = true :=
  C13W_c8909A00_c0_e5_s000.tr_0_ok

noncomputable def e1_tree : HRParTree E1ParLeaf := C13W_c8909A00_c0_e1_s000.tr_0
theorem e1_ok : e1_tree.checkCover checkE1Par (1208925819614629174706176) (1211287002856063997313024) (656704089024060037529600) (689465506498968201199616) = true :=
  C13W_c8909A00_c0_e1_s000.tr_0_ok

noncomputable def e2_tree : HRParTree E2ParLeaf := C13W_c8909A00_c0_e2_s000.tr_0
theorem e2_ok : e2_tree.checkCover checkE2Par (1208925819614629174706176) (1211287002856063997313024) (656704089024060037529600) (689465506498968201199616) = true :=
  C13W_c8909A00_c0_e2_s000.tr_0_ok

noncomputable def e3_tree : HRParTree E3UParLeaf := C13W_c8909A00_c0_e3_s000.tr_0
theorem e3_ok : e3_tree.checkCover checkE3UPar (1208925819614629174706176) (1211287002856063997313024) (656704089024060037529600) (689465506498968201199616) = true :=
  C13W_c8909A00_c0_e3_s000.tr_0_ok

noncomputable def cert : ParBand7Cert :=
  { xLo := 1208925819614629174706176, xHi := 1211287002856063997313024, tLo := 656704089024060037529600, tHi := 689465506498968201199616, t8a := t8a_tree, t8b := t8b_tree, dp7 := dp7_tree, e5 := e5_tree, e1 := e1_tree, e2 := e2_tree, e3 := e3_tree }
theorem cert_ok : checkPB7 cert = true :=
  pb7_of_parts cert (by decide) t8a_ok t8b_ok dp7_ok e5_ok e1_ok e2_ok e3_ok

theorem leaf (U : Set ((ℝ × ℝ) × (Fin 7 → ℂ))) : H2CellHRMix.HROut (H2CellHRMix.QBox (1/1 : ℚ) (513/512 : ℚ) (6329/4096 : ℚ) (201/128 : ℚ)) U :=
  H2WallLeaf.hrOut_box_pure cert cert_ok (by norm_num) (by simp only [cert, HpureTM3SoundV3.scR, L8B.F1.Iv.SC]; norm_num) (by simp only [cert, HpureTM3SoundV3.scR, L8B.F1.Iv.SC]; norm_num) (by simp only [cert, HpureTM3SoundV3.scR, L8B.F1.Iv.SC]; norm_num) (by simp only [cert, HpureTM3SoundV3.scR, L8B.F1.Iv.SC]; norm_num) U

end C13W_c8909A00_c0
