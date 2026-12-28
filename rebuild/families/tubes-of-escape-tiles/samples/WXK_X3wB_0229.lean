import WXD_X3wB_0229_rp
import WXD_X3wB_0229_rm
import WXD_X3wB_0229_ip
import WXD_X3wB_0229_im
import WallTubeE1XKillChk_p1hE1f1_v1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option Elab.async false

/-! WXK_X3wB_0229 (p1hE1f1, py/emit_xkill_v1.py): M3 mass kill of the X-variant E1 tube column e1x3_wallB row 229 (all tile certificates
of the arms rp rm ip im): `tilesCol` and `kill_all : forall T in tilesCol, WallTubeE1XK.chkKillM3X T = true`. -/

namespace WXK_X3wB_0229
open WallTube WallTubeE1XK

noncomputable def tiles_rp : List TTile := [WXD_X3wB_0229_rp.T0_0, WXD_X3wB_0229_rp.T0_1, WXD_X3wB_0229_rp.T0_2, WXD_X3wB_0229_rp.T0_3, WXD_X3wB_0229_rp.T0_4, WXD_X3wB_0229_rp.T0_5, WXD_X3wB_0229_rp.T0_6, WXD_X3wB_0229_rp.T0_7, WXD_X3wB_0229_rp.T1_0, WXD_X3wB_0229_rp.T1_1, WXD_X3wB_0229_rp.T1_2, WXD_X3wB_0229_rp.T1_3, WXD_X3wB_0229_rp.T1_4, WXD_X3wB_0229_rp.T1_5, WXD_X3wB_0229_rp.T1_6, WXD_X3wB_0229_rp.T1_7, WXD_X3wB_0229_rp.T2_0, WXD_X3wB_0229_rp.T2_1, WXD_X3wB_0229_rp.T2_2, WXD_X3wB_0229_rp.T2_3, WXD_X3wB_0229_rp.T3_0, WXD_X3wB_0229_rp.T3_1, WXD_X3wB_0229_rp.T3_2, WXD_X3wB_0229_rp.T3_3, WXD_X3wB_0229_rp.T4_0, WXD_X3wB_0229_rp.T4_1, WXD_X3wB_0229_rp.T4_2, WXD_X3wB_0229_rp.T4_3, WXD_X3wB_0229_rp.T5_0, WXD_X3wB_0229_rp.T5_1, WXD_X3wB_0229_rp.T6_0, WXD_X3wB_0229_rp.T6_1, WXD_X3wB_0229_rp.T7_0, WXD_X3wB_0229_rp.T7_1, WXD_X3wB_0229_rp.T8_0, WXD_X3wB_0229_rp.T9_0, WXD_X3wB_0229_rp.T10_0, WXD_X3wB_0229_rp.T11_0, WXD_X3wB_0229_rp.T12_0, WXD_X3wB_0229_rp.T13_0, WXD_X3wB_0229_rp.T14_0, WXD_X3wB_0229_rp.T15_0, WXD_X3wB_0229_rp.T16_0, WXD_X3wB_0229_rp.T17_0, WXD_X3wB_0229_rp.T18_0, WXD_X3wB_0229_rp.T19_0, WXD_X3wB_0229_rp.T20_0, WXD_X3wB_0229_rp.T21_0, WXD_X3wB_0229_rp.T22_0, WXD_X3wB_0229_rp.T23_0, WXD_X3wB_0229_rp.T24_0]
noncomputable def tiles_rm : List TTile := [WXD_X3wB_0229_rm.T0_0, WXD_X3wB_0229_rm.T0_1, WXD_X3wB_0229_rm.T0_2, WXD_X3wB_0229_rm.T0_3, WXD_X3wB_0229_rm.T0_4, WXD_X3wB_0229_rm.T0_5, WXD_X3wB_0229_rm.T0_6, WXD_X3wB_0229_rm.T0_7, WXD_X3wB_0229_rm.T1_0, WXD_X3wB_0229_rm.T1_1, WXD_X3wB_0229_rm.T1_2, WXD_X3wB_0229_rm.T1_3, WXD_X3wB_0229_rm.T1_4, WXD_X3wB_0229_rm.T1_5, WXD_X3wB_0229_rm.T1_6, WXD_X3wB_0229_rm.T1_7, WXD_X3wB_0229_rm.T2_0, WXD_X3wB_0229_rm.T2_1, WXD_X3wB_0229_rm.T2_2, WXD_X3wB_0229_rm.T2_3, WXD_X3wB_0229_rm.T3_0, WXD_X3wB_0229_rm.T3_1, WXD_X3wB_0229_rm.T3_2, WXD_X3wB_0229_rm.T3_3, WXD_X3wB_0229_rm.T4_0, WXD_X3wB_0229_rm.T4_1, WXD_X3wB_0229_rm.T4_2, WXD_X3wB_0229_rm.T4_3, WXD_X3wB_0229_rm.T5_0, WXD_X3wB_0229_rm.T5_1, WXD_X3wB_0229_rm.T6_0, WXD_X3wB_0229_rm.T6_1, WXD_X3wB_0229_rm.T7_0, WXD_X3wB_0229_rm.T7_1, WXD_X3wB_0229_rm.T8_0, WXD_X3wB_0229_rm.T9_0, WXD_X3wB_0229_rm.T10_0, WXD_X3wB_0229_rm.T11_0, WXD_X3wB_0229_rm.T12_0, WXD_X3wB_0229_rm.T13_0, WXD_X3wB_0229_rm.T14_0, WXD_X3wB_0229_rm.T15_0, WXD_X3wB_0229_rm.T16_0, WXD_X3wB_0229_rm.T17_0, WXD_X3wB_0229_rm.T18_0, WXD_X3wB_0229_rm.T19_0, WXD_X3wB_0229_rm.T20_0, WXD_X3wB_0229_rm.T21_0, WXD_X3wB_0229_rm.T21_1, WXD_X3wB_0229_rm.T21_2, WXD_X3wB_0229_rm.T21_3, WXD_X3wB_0229_rm.T22_0, WXD_X3wB_0229_rm.T22_1, WXD_X3wB_0229_rm.T23_0, WXD_X3wB_0229_rm.T24_0]
noncomputable def tiles_ip : List TTile := [WXD_X3wB_0229_ip.T0_0, WXD_X3wB_0229_ip.T0_1, WXD_X3wB_0229_ip.T0_2, WXD_X3wB_0229_ip.T0_3, WXD_X3wB_0229_ip.T0_4, WXD_X3wB_0229_ip.T0_5, WXD_X3wB_0229_ip.T0_6, WXD_X3wB_0229_ip.T0_7, WXD_X3wB_0229_ip.T1_0, WXD_X3wB_0229_ip.T1_1, WXD_X3wB_0229_ip.T1_2, WXD_X3wB_0229_ip.T1_3, WXD_X3wB_0229_ip.T1_4, WXD_X3wB_0229_ip.T1_5, WXD_X3wB_0229_ip.T1_6, WXD_X3wB_0229_ip.T1_7, WXD_X3wB_0229_ip.T2_0, WXD_X3wB_0229_ip.T2_1, WXD_X3wB_0229_ip.T2_2, WXD_X3wB_0229_ip.T2_3, WXD_X3wB_0229_ip.T3_0, WXD_X3wB_0229_ip.T3_1, WXD_X3wB_0229_ip.T3_2, WXD_X3wB_0229_ip.T3_3, WXD_X3wB_0229_ip.T4_0, WXD_X3wB_0229_ip.T4_1, WXD_X3wB_0229_ip.T4_2, WXD_X3wB_0229_ip.T4_3, WXD_X3wB_0229_ip.T5_0, WXD_X3wB_0229_ip.T5_1, WXD_X3wB_0229_ip.T6_0, WXD_X3wB_0229_ip.T6_1, WXD_X3wB_0229_ip.T7_0, WXD_X3wB_0229_ip.T7_1, WXD_X3wB_0229_ip.T8_0, WXD_X3wB_0229_ip.T9_0, WXD_X3wB_0229_ip.T10_0, WXD_X3wB_0229_ip.T11_0, WXD_X3wB_0229_ip.T12_0, WXD_X3wB_0229_ip.T13_0, WXD_X3wB_0229_ip.T14_0, WXD_X3wB_0229_ip.T15_0, WXD_X3wB_0229_ip.T16_0, WXD_X3wB_0229_ip.T17_0, WXD_X3wB_0229_ip.T18_0, WXD_X3wB_0229_ip.T19_0, WXD_X3wB_0229_ip.T20_0, WXD_X3wB_0229_ip.T20_1, WXD_X3wB_0229_ip.T21_0, WXD_X3wB_0229_ip.T22_0, WXD_X3wB_0229_ip.T23_0, WXD_X3wB_0229_ip.T23_1, WXD_X3wB_0229_ip.T24_0, WXD_X3wB_0229_ip.T24_1, WXD_X3wB_0229_ip.T25_0, WXD_X3wB_0229_ip.T25_1, WXD_X3wB_0229_ip.T25_2, WXD_X3wB_0229_ip.T25_3, WXD_X3wB_0229_ip.T25_4, WXD_X3wB_0229_ip.T25_5, WXD_X3wB_0229_ip.T25_6, WXD_X3wB_0229_ip.T25_7]
noncomputable def tiles_im : List TTile := [WXD_X3wB_0229_im.T0_0, WXD_X3wB_0229_im.T0_1, WXD_X3wB_0229_im.T0_2, WXD_X3wB_0229_im.T0_3, WXD_X3wB_0229_im.T0_4, WXD_X3wB_0229_im.T0_5, WXD_X3wB_0229_im.T0_6, WXD_X3wB_0229_im.T0_7, WXD_X3wB_0229_im.T1_0, WXD_X3wB_0229_im.T1_1, WXD_X3wB_0229_im.T1_2, WXD_X3wB_0229_im.T1_3, WXD_X3wB_0229_im.T1_4, WXD_X3wB_0229_im.T1_5, WXD_X3wB_0229_im.T1_6, WXD_X3wB_0229_im.T1_7, WXD_X3wB_0229_im.T2_0, WXD_X3wB_0229_im.T2_1, WXD_X3wB_0229_im.T2_2, WXD_X3wB_0229_im.T2_3, WXD_X3wB_0229_im.T3_0, WXD_X3wB_0229_im.T3_1, WXD_X3wB_0229_im.T3_2, WXD_X3wB_0229_im.T3_3, WXD_X3wB_0229_im.T4_0, WXD_X3wB_0229_im.T4_1, WXD_X3wB_0229_im.T4_2, WXD_X3wB_0229_im.T4_3, WXD_X3wB_0229_im.T5_0, WXD_X3wB_0229_im.T5_1, WXD_X3wB_0229_im.T6_0, WXD_X3wB_0229_im.T6_1, WXD_X3wB_0229_im.T7_0, WXD_X3wB_0229_im.T7_1, WXD_X3wB_0229_im.T8_0, WXD_X3wB_0229_im.T9_0, WXD_X3wB_0229_im.T10_0, WXD_X3wB_0229_im.T11_0, WXD_X3wB_0229_im.T12_0, WXD_X3wB_0229_im.T13_0, WXD_X3wB_0229_im.T14_0, WXD_X3wB_0229_im.T15_0, WXD_X3wB_0229_im.T16_0, WXD_X3wB_0229_im.T17_0, WXD_X3wB_0229_im.T18_0, WXD_X3wB_0229_im.T19_0, WXD_X3wB_0229_im.T20_0, WXD_X3wB_0229_im.T20_1, WXD_X3wB_0229_im.T21_0, WXD_X3wB_0229_im.T22_0, WXD_X3wB_0229_im.T23_0, WXD_X3wB_0229_im.T23_1, WXD_X3wB_0229_im.T24_0, WXD_X3wB_0229_im.T25_0, WXD_X3wB_0229_im.T25_1]
noncomputable def tilesCol : List TTile := tiles_rp ++ tiles_rm ++ tiles_ip ++ tiles_im

theorem kill_rp : tiles_rp.all chkKillM3X = true := by decide +kernel
theorem kill_rm : tiles_rm.all chkKillM3X = true := by decide +kernel
theorem kill_ip : tiles_ip.all chkKillM3X = true := by decide +kernel
theorem kill_im : tiles_im.all chkKillM3X = true := by decide +kernel

theorem kill_all : ∀ T ∈ tilesCol, chkKillM3X T = true := by
  intro T hT
  simp only [tilesCol, List.mem_append] at hT
  rcases hT with (((h0 | h1) | h2) | h3)
  · exact List.all_eq_true.mp kill_rp T h0
  · exact List.all_eq_true.mp kill_rm T h1
  · exact List.all_eq_true.mp kill_ip T h2
  · exact List.all_eq_true.mp kill_im T h3

end WXK_X3wB_0229

#print axioms WXK_X3wB_0229.kill_all
