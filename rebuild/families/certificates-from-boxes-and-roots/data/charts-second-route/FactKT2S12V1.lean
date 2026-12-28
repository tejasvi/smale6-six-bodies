import FRS1C5P.FactSingUS12V1

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FRS1C5P.FactKT2S12

open PTM PTMCore1

noncomputable def KP_FT2 : List Node := [.pv 0, .pv 1, .pv 2, .pv 3, .pv 4, .fv 0, .fv 1, .fv 2, .fv 3, .fv 4, .fv 5, .cst (Int.negSucc (nathex% "aebfffffffffffffffffffff")) (Int.ofNat (nat_lit 0)), .cst (Int.ofNat (nathex% "1384000000000000000000000")) (Int.ofNat (nat_lit 0)), .cst (Int.ofNat (nathex% "168000000000000000000000")) (Int.ofNat (nat_lit 0)), .mul 13 13, .mul 1 14, .mul 1 1, .mul 1 2, .mul 2 2, .mul 1 4, .mul 1 4, .mul 21 1, .mul 9 10, .mul 1 21, .sub 13 1, .mul 12 14, .mul 1 24, .add 15 1, .cst (Int.ofNat (nathex% "1000000000000000000000000")) (Int.ofNat (nat_lit 0)), .sub 1 8, .cst (Int.ofNat (nathex% "800000000000000000000000")) (Int.ofNat (nat_lit 0)), .mul 2 1, .mul 13 8, .mul 1 3, .sub 3 1, .add 4 2, .mul 17 9, .sub 9 1, .mul 1 1, .mul 1 2, .add 2 12, .mul 1 1, .mul 1 2, .add 4 1, .cst (Int.ofNat (nat_lit 0)) (Int.ofNat (nathex% "1000000000000000000000000")), .mul 1 42, .mul 27 42, .add 2 1, .norm 1, .mul 49 49, .mul 1 34, .mul 48 48, .mul 4 4, .mul 2 1, .mul 49 49, .mul 49 49, .mul 49 49, .mul 49 49, .mul 2 51, .mul 2 51, .sub 53 55, .norm 1, .sub 54 56, .norm 1, .mul 57 59, .sub 9 1, .add 1 12, .norm 1, .mul 60 62, .sub 12 1, .add 1 15, .norm 1, .mul 16 18, .mul 22 17, .mul 58 20, .sub 24 1, .mul 3 1, .mul 27 1, .add 6 1, .mul 1 12, .norm 1, .mul 24 26, .mul 30 25, .mul 67 28, .sub 32 1, .mul 3 1, .mul 36 1, .add 6 1, .mul 1 17, .norm 1, .mul 29 27, .mul 38 1, .mul 39 1, .mul 41 41, .mul 1 31, .mul 1 15, .mul 62 1, .mul 46 46, .mul 1 37, .mul 1 10, .mul 65 1, .add 5 1, .add 10 1, .norm 1, .mul 50 49, .mul 14 52, .mul 3 2, .neg 1, .mul 57 50, .mul 75 1, .mul 1 55, .mul 59 52, .mul 77 1, .mul 1 59, .add 4 1, .mul 1 10, .mul 67 1, .add 10 1, .norm 1, .mul 14 15, .mul 69 115, .mul 87 1, .mul 70 116, .mul 88 1, .add 3 1, .mul 76 1, .add 1 98, .norm 1, .mul 85 10, .mul 90 2, .mul 1 11, .sub 3 1, .norm 1, .neg 5, .sub 1 4, .norm 1, .mul 136 119, .mul 1 132, .mul 1 1, .mul 1 2, .sub 112 1, .mul 5 135, .mul 1 1, .mul 1 2, .sub 116 1, .mul 111 87, .mul 111 87, .add 2 1, .sub 138 1, .mul 1 44, .mul 100 1, .add 48 1, .norm 1]

noncomputable def KO_FT2 : List Nat := [132, 135, 48, 3, 140, 5, 6, 61, 63, 144, 35, 152, 105]

theorem len_KP_FT2 : KP_FT2.length = 153 := by decide +kernel

noncomputable def K_FT2 : Kind := ⟨6, FRS1C5P.FactKS12.FP_F, FRS1C5P.FactKS12.FO_F, FRS1C5P.FactSingUS12.JP_F, FRS1C5P.FactSingUS12.JO_F, KP_FT2, KO_FT2, [], [], [5]⟩

noncomputable def KT2 : List Kind := [FRS1C5P.FactUS12.K_U, FRS1C5P.FactSingUS12.K_F, K_FT2]

theorem K_FT2_jb : kindJB NECK1.LAY_n3d9sc96s256 K_FT2 = true := by decide +kernel

theorem KT2_ok_d3 : kindsB FRS1C5P.LAY_n3d3sc96s256 KT2 = true := by
  have hU : kindJB FRS1C5P.LAY_n3d3sc96s256 FRS1C5P.FactUS12.K_U = true := (FRS1C5P.KindLay.kindJB_congr (ly := FRS1C5P.LAY_n3d3sc96s256) (ly' := NECK1.LAY_n3d9sc96s256) rfl rfl _).trans FRS1C5P.FactUS12.K_U_jb
  have hF : kindJB FRS1C5P.LAY_n3d3sc96s256 FRS1C5P.FactSingUS12.K_F = true := (FRS1C5P.KindLay.kindJB_congr (ly := FRS1C5P.LAY_n3d3sc96s256) (ly' := NECK1.LAY_n3d9sc96s256) rfl rfl _).trans FRS1C5P.FactSingUS12.K_F_jb
  have hT : kindJB FRS1C5P.LAY_n3d3sc96s256 K_FT2 = true := (FRS1C5P.KindLay.kindJB_congr (ly := FRS1C5P.LAY_n3d3sc96s256) (ly' := NECK1.LAY_n3d9sc96s256) rfl rfl _).trans K_FT2_jb
  unfold kindsB KT2; simp only [List.all_cons, List.all_nil, hU, hF, hT, Bool.and_true]

theorem KT2_ok_d4 : kindsB FRS1C5P.LAY_n3d4sc96s256 KT2 = true := by
  have hU : kindJB FRS1C5P.LAY_n3d4sc96s256 FRS1C5P.FactUS12.K_U = true := (FRS1C5P.KindLay.kindJB_congr (ly := FRS1C5P.LAY_n3d4sc96s256) (ly' := NECK1.LAY_n3d9sc96s256) rfl rfl _).trans FRS1C5P.FactUS12.K_U_jb
  have hF : kindJB FRS1C5P.LAY_n3d4sc96s256 FRS1C5P.FactSingUS12.K_F = true := (FRS1C5P.KindLay.kindJB_congr (ly := FRS1C5P.LAY_n3d4sc96s256) (ly' := NECK1.LAY_n3d9sc96s256) rfl rfl _).trans FRS1C5P.FactSingUS12.K_F_jb
  have hT : kindJB FRS1C5P.LAY_n3d4sc96s256 K_FT2 = true := (FRS1C5P.KindLay.kindJB_congr (ly := FRS1C5P.LAY_n3d4sc96s256) (ly' := NECK1.LAY_n3d9sc96s256) rfl rfl _).trans K_FT2_jb
  unfold kindsB KT2; simp only [List.all_cons, List.all_nil, hU, hF, hT, Bool.and_true]

theorem KT2_ok_d5 : kindsB FRS1C5P.LAY_n3d5sc96s256 KT2 = true := by
  have hU : kindJB FRS1C5P.LAY_n3d5sc96s256 FRS1C5P.FactUS12.K_U = true := (FRS1C5P.KindLay.kindJB_congr (ly := FRS1C5P.LAY_n3d5sc96s256) (ly' := NECK1.LAY_n3d9sc96s256) rfl rfl _).trans FRS1C5P.FactUS12.K_U_jb
  have hF : kindJB FRS1C5P.LAY_n3d5sc96s256 FRS1C5P.FactSingUS12.K_F = true := (FRS1C5P.KindLay.kindJB_congr (ly := FRS1C5P.LAY_n3d5sc96s256) (ly' := NECK1.LAY_n3d9sc96s256) rfl rfl _).trans FRS1C5P.FactSingUS12.K_F_jb
  have hT : kindJB FRS1C5P.LAY_n3d5sc96s256 K_FT2 = true := (FRS1C5P.KindLay.kindJB_congr (ly := FRS1C5P.LAY_n3d5sc96s256) (ly' := NECK1.LAY_n3d9sc96s256) rfl rfl _).trans K_FT2_jb
  unfold kindsB KT2; simp only [List.all_cons, List.all_nil, hU, hF, hT, Bool.and_true]

theorem KT2_ok_d6 : kindsB FRS1C5P.LAY_n3d6sc96s256 KT2 = true := by
  have hU : kindJB FRS1C5P.LAY_n3d6sc96s256 FRS1C5P.FactUS12.K_U = true := (FRS1C5P.KindLay.kindJB_congr (ly := FRS1C5P.LAY_n3d6sc96s256) (ly' := NECK1.LAY_n3d9sc96s256) rfl rfl _).trans FRS1C5P.FactUS12.K_U_jb
  have hF : kindJB FRS1C5P.LAY_n3d6sc96s256 FRS1C5P.FactSingUS12.K_F = true := (FRS1C5P.KindLay.kindJB_congr (ly := FRS1C5P.LAY_n3d6sc96s256) (ly' := NECK1.LAY_n3d9sc96s256) rfl rfl _).trans FRS1C5P.FactSingUS12.K_F_jb
  have hT : kindJB FRS1C5P.LAY_n3d6sc96s256 K_FT2 = true := (FRS1C5P.KindLay.kindJB_congr (ly := FRS1C5P.LAY_n3d6sc96s256) (ly' := NECK1.LAY_n3d9sc96s256) rfl rfl _).trans K_FT2_jb
  unfold kindsB KT2; simp only [List.all_cons, List.all_nil, hU, hF, hT, Bool.and_true]

theorem KT2_ok_d9 : kindsB NECK1.LAY_n3d9sc96s256 KT2 = true := by
  have hU : kindJB NECK1.LAY_n3d9sc96s256 FRS1C5P.FactUS12.K_U = true := (FRS1C5P.KindLay.kindJB_congr (ly := NECK1.LAY_n3d9sc96s256) (ly' := NECK1.LAY_n3d9sc96s256) rfl rfl _).trans FRS1C5P.FactUS12.K_U_jb
  have hF : kindJB NECK1.LAY_n3d9sc96s256 FRS1C5P.FactSingUS12.K_F = true := (FRS1C5P.KindLay.kindJB_congr (ly := NECK1.LAY_n3d9sc96s256) (ly' := NECK1.LAY_n3d9sc96s256) rfl rfl _).trans FRS1C5P.FactSingUS12.K_F_jb
  have hT : kindJB NECK1.LAY_n3d9sc96s256 K_FT2 = true := (FRS1C5P.KindLay.kindJB_congr (ly := NECK1.LAY_n3d9sc96s256) (ly' := NECK1.LAY_n3d9sc96s256) rfl rfl _).trans K_FT2_jb
  unfold kindsB KT2; simp only [List.all_cons, List.all_nil, hU, hF, hT, Bool.and_true]

end FRS1C5P.FactKT2S12

#print axioms FRS1C5P.FactKT2S12.K_FT2_jb
#print axioms FRS1C5P.FactKT2S12.KT2_ok_d3
#print axioms FRS1C5P.FactKT2S12.KT2_ok_d4
#print axioms FRS1C5P.FactKT2S12.KT2_ok_d5
#print axioms FRS1C5P.FactKT2S12.KT2_ok_d6
#print axioms FRS1C5P.FactKT2S12.KT2_ok_d9
