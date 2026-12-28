import H2E2MixHRV1
import H2E3O_c8319R12_2_s000
import H2E3O_c8319R12_2_s001
import H2E3O_c8319R12_2_s002
import H2E3O_c8319R12_2_s003
import H2E3O_c8319R12_2_s004
import H2E3O_c8319R12_2_s005
import H2E3O_c8319R12_2_s006
import H2E3O_c8319R12_2_s007
import H2E3O_c8319R12_2_s008
import H2E3O_c8319R12_2_s009
import H2E3O_c8319R12_2_s010
import H2E3O_c8319R12_2_s011
import H2E3O_c8319R12_2_s012
import H2E3O_c8319R12_2_s013
import H2E3O_c8319R12_2_s014
import H2E3O_c8319R12_2_s015
import H2E3O_c8319R12_2_s016
import H2E3O_c8319R12_2_s017
import H2E3O_c8319R12_2_s018
import H2E3O_c8319R12_2_s019
import H2E3O_c8319R12_2_s020
import H2E3O_c8319R12_2_s021
import H2E3O_c8319R12_2_s022
import H2E3O_c8319R12_2_s023
import H2E3O_c8319R12_2_s024
import H2E3O_c8319R12_2_s025
import H2E3O_c8319R12_2_s026
import H2E3O_c8319R12_2_s027
import H2E3O_c8319R12_2_s028
import H2E3O_c8319R12_2_s029
import H2E3O_c8319R12_2_s030
import H2E3O_c8319R12_2_s031
import H2E3O_c8319R12_2_s032
import H2E3O_c8319R12_2_s033
import H2E3O_c8319R12_2_s034
import H2E3O_c8319R12_2_s035
import H2E3O_c8319R12_2_s036
import H2E3O_c8319R12_2_s037
import H2E3O_c8319R12_2_s038
import H2E3O_c8319R12_2_s039
import H2E3O_c8319R12_2_s040
import H2E3O_c8319R12_2_s041
import H2E3O_c8319R12_2_s042
import H2E3O_c8319R12_2_s043
import H2E3O_c8319R12_2_s044
import H2E3O_c8319R12_2_s045
import H2E3O_c8319R12_2_s046
import H2E3O_c8319R12_2_s047

set_option autoImplicit false
set_option Elab.async false

noncomputable section

namespace H2E3O_c8319R12_2

open L8B.F1.Iv L8B.F1.Geo HpureTM3ProtoV3 HpureTM3SoundV3 HpureHRParDefsV1 HpureHRParSoundV1 HpureHRProjLimitV1
open private hrParTree_checkCover_sound from HpureHRParSound_v1

/-! H2E3O_c8319R12_2 (hpH2, gen_e3open_v1): NoE3 on l094port's e3-open leaf c8319R12_2 (cell c8319) = [1/4, 16531/65536] x [429/128, 859/256] from one E3U cone tree
on the band x in [1/4, 16531/65536], x3 - x2 in [203117/65536, 795/256]. -/

noncomputable def tree : HRParTree E3UParLeaf := (HRParTree.splitX (303587290593074945720320) (HRParTree.splitT (3750564334950515470237696) (HRParTree.splitX (302909372748366119698432) H2E3O_c8319R12_2_s000.tr_e3_0 (HRParTree.splitT (3748705825485089232912384) (HRParTree.splitX (303248331670720532709376) H2E3O_c8319R12_2_s000.tr_e3_1 (HRParTree.splitT (3747776570752376114249728) (HRParTree.splitX (303417811131897739214848) H2E3O_c8319R12_2_s000.tr_e3_2 (HRParTree.splitT (3747311943386019554918400) (HRParTree.splitX (303502550862486342467584) H2E3O_c8319R12_2_s001.tr_e3_3 H2E3O_c8319R12_2_s002.tr_e3_4) H2E3O_c8319R12_2_s003.tr_e3_5)) (HRParTree.splitX (303417811131897739214848) H2E3O_c8319R12_2_s003.tr_e3_6 (HRParTree.splitT (3748241198118732673581056) H2E3O_c8319R12_2_s004.tr_e3_7 H2E3O_c8319R12_2_s005.tr_e3_8)))) (HRParTree.splitX (303248331670720532709376) H2E3O_c8319R12_2_s005.tr_e3_9 H2E3O_c8319R12_2_s006.tr_e3_10))) H2E3O_c8319R12_2_s007.tr_e3_11) (HRParTree.splitT (3750564334950515470237696) (HRParTree.splitX (304265208437783771742208) (HRParTree.splitT (3748705825485089232912384) (HRParTree.splitX (303926249515429358731264) (HRParTree.splitT (3747776570752376114249728) (HRParTree.splitX (303756770054252152225792) (HRParTree.splitT (3747311943386019554918400) H2E3O_c8319R12_2_s008.tr_e3_12 H2E3O_c8319R12_2_s009.tr_e3_13) H2E3O_c8319R12_2_s010.tr_e3_14) (HRParTree.splitX (303756770054252152225792) (HRParTree.splitT (3748241198118732673581056) (HRParTree.splitX (303672030323663548973056) H2E3O_c8319R12_2_s010.tr_e3_15 H2E3O_c8319R12_2_s011.tr_e3_16) H2E3O_c8319R12_2_s012.tr_e3_17) H2E3O_c8319R12_2_s013.tr_e3_18)) H2E3O_c8319R12_2_s013.tr_e3_19) (HRParTree.splitX (303926249515429358731264) (HRParTree.splitT (3749635080217802351575040) (HRParTree.splitX (303756770054252152225792) (HRParTree.splitT (3749170452851445792243712) H2E3O_c8319R12_2_s014.tr_e3_20 (HRParTree.splitX (303672030323663548973056) H2E3O_c8319R12_2_s015.tr_e3_21 H2E3O_c8319R12_2_s016.tr_e3_22)) (HRParTree.splitT (3749170452851445792243712) H2E3O_c8319R12_2_s017.tr_e3_23 H2E3O_c8319R12_2_s018.tr_e3_24)) (HRParTree.splitX (303756770054252152225792) (HRParTree.splitT (3750099707584158910906368) H2E3O_c8319R12_2_s019.tr_e3_25 H2E3O_c8319R12_2_s020.tr_e3_26) (HRParTree.splitT (3750099707584158910906368) H2E3O_c8319R12_2_s021.tr_e3_27 (HRParTree.splitX (303841509784840755478528) H2E3O_c8319R12_2_s022.tr_e3_28 H2E3O_c8319R12_2_s023.tr_e3_29)))) H2E3O_c8319R12_2_s024.tr_e3_30)) H2E3O_c8319R12_2_s025.tr_e3_31) (HRParTree.splitX (304265208437783771742208) (HRParTree.splitT (3752422844415941707563008) (HRParTree.splitX (303926249515429358731264) (HRParTree.splitT (3751493589683228588900352) (HRParTree.splitX (303756770054252152225792) H2E3O_c8319R12_2_s025.tr_e3_32 (HRParTree.splitT (3751028962316872029569024) H2E3O_c8319R12_2_s026.tr_e3_33 H2E3O_c8319R12_2_s027.tr_e3_34)) (HRParTree.splitX (303756770054252152225792) H2E3O_c8319R12_2_s027.tr_e3_35 (HRParTree.splitT (3751958217049585148231680) H2E3O_c8319R12_2_s028.tr_e3_36 H2E3O_c8319R12_2_s029.tr_e3_37))) (HRParTree.splitT (3751493589683228588900352) (HRParTree.splitX (304095728976606565236736) (HRParTree.splitT (3751028962316872029569024) H2E3O_c8319R12_2_s030.tr_e3_38 H2E3O_c8319R12_2_s031.tr_e3_39) H2E3O_c8319R12_2_s032.tr_e3_40) (HRParTree.splitX (304095728976606565236736) (HRParTree.splitT (3751958217049585148231680) H2E3O_c8319R12_2_s032.tr_e3_41 H2E3O_c8319R12_2_s033.tr_e3_42) H2E3O_c8319R12_2_s034.tr_e3_43))) (HRParTree.splitX (303926249515429358731264) H2E3O_c8319R12_2_s035.tr_e3_44 (HRParTree.splitT (3753352099148654826225664) (HRParTree.splitX (304095728976606565236736) (HRParTree.splitT (3752887471782298266894336) H2E3O_c8319R12_2_s036.tr_e3_45 H2E3O_c8319R12_2_s037.tr_e3_46) (HRParTree.splitT (3752887471782298266894336) H2E3O_c8319R12_2_s038.tr_e3_47 H2E3O_c8319R12_2_s039.tr_e3_48)) (HRParTree.splitX (304095728976606565236736) (HRParTree.splitT (3753816726515011385556992) H2E3O_c8319R12_2_s040.tr_e3_49 H2E3O_c8319R12_2_s041.tr_e3_50) (HRParTree.splitT (3753816726515011385556992) H2E3O_c8319R12_2_s042.tr_e3_51 (HRParTree.splitX (304180468707195168489472) H2E3O_c8319R12_2_s043.tr_e3_52 H2E3O_c8319R12_2_s044.tr_e3_53)))))) (HRParTree.splitT (3752422844415941707563008) H2E3O_c8319R12_2_s045.tr_e3_54 (HRParTree.splitX (304604167360138184753152) (HRParTree.splitT (3753352099148654826225664) H2E3O_c8319R12_2_s045.tr_e3_55 (HRParTree.splitX (304434687898960978247680) H2E3O_c8319R12_2_s046.tr_e3_56 H2E3O_c8319R12_2_s047.tr_e3_57)) H2E3O_c8319R12_2_s047.tr_e3_58)))))

theorem tree_ok : tree.checkCover checkE3UPar (302231454903657293676544) (304943126282492597764096) (3746847316019662995587072) (3754281353881367944888320) = true :=
  (hrParCover_splitX (by decide) (by decide) (hrParCover_splitT (by decide) (by decide) (hrParCover_splitX (by decide) (by decide) H2E3O_c8319R12_2_s000.tr_e3_0_ok (hrParCover_splitT (by decide) (by decide) (hrParCover_splitX (by decide) (by decide) H2E3O_c8319R12_2_s000.tr_e3_1_ok (hrParCover_splitT (by decide) (by decide) (hrParCover_splitX (by decide) (by decide) H2E3O_c8319R12_2_s000.tr_e3_2_ok (hrParCover_splitT (by decide) (by decide) (hrParCover_splitX (by decide) (by decide) H2E3O_c8319R12_2_s001.tr_e3_3_ok H2E3O_c8319R12_2_s002.tr_e3_4_ok) H2E3O_c8319R12_2_s003.tr_e3_5_ok)) (hrParCover_splitX (by decide) (by decide) H2E3O_c8319R12_2_s003.tr_e3_6_ok (hrParCover_splitT (by decide) (by decide) H2E3O_c8319R12_2_s004.tr_e3_7_ok H2E3O_c8319R12_2_s005.tr_e3_8_ok)))) (hrParCover_splitX (by decide) (by decide) H2E3O_c8319R12_2_s005.tr_e3_9_ok H2E3O_c8319R12_2_s006.tr_e3_10_ok))) H2E3O_c8319R12_2_s007.tr_e3_11_ok) (hrParCover_splitT (by decide) (by decide) (hrParCover_splitX (by decide) (by decide) (hrParCover_splitT (by decide) (by decide) (hrParCover_splitX (by decide) (by decide) (hrParCover_splitT (by decide) (by decide) (hrParCover_splitX (by decide) (by decide) (hrParCover_splitT (by decide) (by decide) H2E3O_c8319R12_2_s008.tr_e3_12_ok H2E3O_c8319R12_2_s009.tr_e3_13_ok) H2E3O_c8319R12_2_s010.tr_e3_14_ok) (hrParCover_splitX (by decide) (by decide) (hrParCover_splitT (by decide) (by decide) (hrParCover_splitX (by decide) (by decide) H2E3O_c8319R12_2_s010.tr_e3_15_ok H2E3O_c8319R12_2_s011.tr_e3_16_ok) H2E3O_c8319R12_2_s012.tr_e3_17_ok) H2E3O_c8319R12_2_s013.tr_e3_18_ok)) H2E3O_c8319R12_2_s013.tr_e3_19_ok) (hrParCover_splitX (by decide) (by decide) (hrParCover_splitT (by decide) (by decide) (hrParCover_splitX (by decide) (by decide) (hrParCover_splitT (by decide) (by decide) H2E3O_c8319R12_2_s014.tr_e3_20_ok (hrParCover_splitX (by decide) (by decide) H2E3O_c8319R12_2_s015.tr_e3_21_ok H2E3O_c8319R12_2_s016.tr_e3_22_ok)) (hrParCover_splitT (by decide) (by decide) H2E3O_c8319R12_2_s017.tr_e3_23_ok H2E3O_c8319R12_2_s018.tr_e3_24_ok)) (hrParCover_splitX (by decide) (by decide) (hrParCover_splitT (by decide) (by decide) H2E3O_c8319R12_2_s019.tr_e3_25_ok H2E3O_c8319R12_2_s020.tr_e3_26_ok) (hrParCover_splitT (by decide) (by decide) H2E3O_c8319R12_2_s021.tr_e3_27_ok (hrParCover_splitX (by decide) (by decide) H2E3O_c8319R12_2_s022.tr_e3_28_ok H2E3O_c8319R12_2_s023.tr_e3_29_ok)))) H2E3O_c8319R12_2_s024.tr_e3_30_ok)) H2E3O_c8319R12_2_s025.tr_e3_31_ok) (hrParCover_splitX (by decide) (by decide) (hrParCover_splitT (by decide) (by decide) (hrParCover_splitX (by decide) (by decide) (hrParCover_splitT (by decide) (by decide) (hrParCover_splitX (by decide) (by decide) H2E3O_c8319R12_2_s025.tr_e3_32_ok (hrParCover_splitT (by decide) (by decide) H2E3O_c8319R12_2_s026.tr_e3_33_ok H2E3O_c8319R12_2_s027.tr_e3_34_ok)) (hrParCover_splitX (by decide) (by decide) H2E3O_c8319R12_2_s027.tr_e3_35_ok (hrParCover_splitT (by decide) (by decide) H2E3O_c8319R12_2_s028.tr_e3_36_ok H2E3O_c8319R12_2_s029.tr_e3_37_ok))) (hrParCover_splitT (by decide) (by decide) (hrParCover_splitX (by decide) (by decide) (hrParCover_splitT (by decide) (by decide) H2E3O_c8319R12_2_s030.tr_e3_38_ok H2E3O_c8319R12_2_s031.tr_e3_39_ok) H2E3O_c8319R12_2_s032.tr_e3_40_ok) (hrParCover_splitX (by decide) (by decide) (hrParCover_splitT (by decide) (by decide) H2E3O_c8319R12_2_s032.tr_e3_41_ok H2E3O_c8319R12_2_s033.tr_e3_42_ok) H2E3O_c8319R12_2_s034.tr_e3_43_ok))) (hrParCover_splitX (by decide) (by decide) H2E3O_c8319R12_2_s035.tr_e3_44_ok (hrParCover_splitT (by decide) (by decide) (hrParCover_splitX (by decide) (by decide) (hrParCover_splitT (by decide) (by decide) H2E3O_c8319R12_2_s036.tr_e3_45_ok H2E3O_c8319R12_2_s037.tr_e3_46_ok) (hrParCover_splitT (by decide) (by decide) H2E3O_c8319R12_2_s038.tr_e3_47_ok H2E3O_c8319R12_2_s039.tr_e3_48_ok)) (hrParCover_splitX (by decide) (by decide) (hrParCover_splitT (by decide) (by decide) H2E3O_c8319R12_2_s040.tr_e3_49_ok H2E3O_c8319R12_2_s041.tr_e3_50_ok) (hrParCover_splitT (by decide) (by decide) H2E3O_c8319R12_2_s042.tr_e3_51_ok (hrParCover_splitX (by decide) (by decide) H2E3O_c8319R12_2_s043.tr_e3_52_ok H2E3O_c8319R12_2_s044.tr_e3_53_ok)))))) (hrParCover_splitT (by decide) (by decide) H2E3O_c8319R12_2_s045.tr_e3_54_ok (hrParCover_splitX (by decide) (by decide) (hrParCover_splitT (by decide) (by decide) H2E3O_c8319R12_2_s045.tr_e3_55_ok (hrParCover_splitX (by decide) (by decide) H2E3O_c8319R12_2_s046.tr_e3_56_ok H2E3O_c8319R12_2_s047.tr_e3_57_ok)) H2E3O_c8319R12_2_s047.tr_e3_58_ok)))))

/-- **NoE3 on the leaf box** -/
theorem noE3 : ∀ x ∈ Set.Icc (1/4 : ℝ) (16531/65536 : ℝ), ∀ y ∈ Set.Icc (429/128 : ℝ) (859/256 : ℝ), NoE3 x y := by
  intro x hx y hy
  have hsc : HpureTM3SoundV3.scR = (1208925819614629174706176 : ℝ) := by simp only [HpureTM3SoundV3.scR, L8B.F1.Iv.SC]; norm_num
  have key := hrParTree_checkCover_sound (P := fun x t => NoE3 x (x + t))
    (fun x2c hw2 tc hwt w _ _ hc u v hu hv => checkE3UPar_sound x2c hw2 tc hwt w hc u v hu hv)
    tree (302231454903657293676544) (304943126282492597764096) (3746847316019662995587072) (3754281353881367944888320) tree_ok x (y - x)
    (by rw [hsc, Set.mem_Icc]; constructor <;> push_cast <;> linarith [hx.1, hx.2])
    (by rw [hsc, Set.mem_Icc]; constructor <;> push_cast <;> linarith [hx.1, hx.2, hy.1, hy.2])
  have e : x + (y - x) = y := by ring
  rw [e] at key
  exact key

end H2E3O_c8319R12_2

#print axioms H2E3O_c8319R12_2.noE3
