/- unit GLUE module UG000_00276 of slab 000 (1 units; KillUP4, N4 hole leaves) -/
import NSVUVTree_v4
import NSVUPPack6_v1
import NSO2WPackGlue_v2
import NSO2WPackGlue_v3
import UK000_07592
import UK000_07593

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
set_option maxHeartbeats 0

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.UG000_00276

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.TreeG
open Smale6AllMasses.CaseIpB2.NSO2W
open Smale6AllMasses.CaseIpB2.NSVUP.Pack6

noncomputable def U_4071c : Box6 := ({ a0 := 274877906944, b0 := 343597383680, a1 := 4749549108510, b1 := 5181326500104, a2 := 0, b2 := 21990232556, a3 := 601295421440, b3 := 618475290624, a4 := (-824633720832), b4 := (-549755813888), a5 := (-1099511627776), b5 := (-824633720832) } : Box6)
def Pm_U000_4071c_m000 (j : Nat) : Prop := Smale6AllMasses.CaseIpB2.NSVUT.TreeUV2.KillUP (Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m000.EL.getD j (Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m000.R, 0)).1
theorem leaf_U000_4071c_m000 (j : Nat) (h : Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m000.ok j = true) : Pm_U000_4071c_m000 j :=
  Smale6AllMasses.CaseIpB2.NSVUT.TreeUV2.treeRootAll 0 _ _ (PackW.eq_of_okB _ h)
theorem root_U000_4071c_m000 : Smale6AllMasses.CaseIpB2.NSVUT.TreeUV2.KillUP Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m000.R :=
  Smale6AllMasses.CaseIpB2.NSVUT.TreeUV2.treeChunk 0 Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m000.R 255 (by decide) Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m000.T0 Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m000.EL (by decide +kernel)
    (PackW.mem_of_allR Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m000.EL (Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m000.R, 0) (fun x => Smale6AllMasses.CaseIpB2.NSVUT.TreeUV2.KillUP x.1) 1 (by decide +kernel)
    (PackW.allR_one Pm_U000_4071c_m000 0 (leaf_U000_4071c_m000 0 Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m000.c0)))
def Pm_U000_4071c_m001 (j : Nat) : Prop := Smale6AllMasses.CaseIpB2.NSVUT.TreeUV2.KillUP (Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m001.EL.getD j (Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m001.R, 0)).1
theorem leaf_U000_4071c_m001 (j : Nat) (h : Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m001.ok j = true) : Pm_U000_4071c_m001 j :=
  Smale6AllMasses.CaseIpB2.NSVUT.TreeUV2.treeRootAll 0 _ _ (PackW.eq_of_okB _ h)
theorem root_U000_4071c_m001 : Smale6AllMasses.CaseIpB2.NSVUT.TreeUV2.KillUP Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m001.R :=
  Smale6AllMasses.CaseIpB2.NSVUT.TreeUV2.treeChunk 0 Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m001.R 255 (by decide) Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m001.T0 Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m001.EL (by decide +kernel)
    (PackW.mem_of_allR Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m001.EL (Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m001.R, 0) (fun x => Smale6AllMasses.CaseIpB2.NSVUT.TreeUV2.KillUP x.1) 1 (by decide +kernel)
    (PackW.allR_one Pm_U000_4071c_m001 0 (leaf_U000_4071c_m001 0 Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m001.c0)))
def Pm_U000_4071c_m002 (j : Nat) : Prop := Smale6AllMasses.CaseIpB2.NSVUT.TreeUV2.KillUP (Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m002.EL.getD j (Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m002.R, 0)).1
theorem leaf_U000_4071c_m002 (j : Nat) (h : Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m002.ok j = true) : Pm_U000_4071c_m002 j :=
  Smale6AllMasses.CaseIpB2.NSVUT.TreeUV2.treeRootAll 0 _ _ (PackW.eq_of_okB _ h)
theorem root_U000_4071c_m002 : Smale6AllMasses.CaseIpB2.NSVUT.TreeUV2.KillUP Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m002.R :=
  Smale6AllMasses.CaseIpB2.NSVUT.TreeUV2.treeChunk 0 Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m002.R 255 (by decide) Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m002.T0 Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m002.EL (by decide +kernel)
    (PackW.mem_of_allR Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m002.EL (Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m002.R, 0) (fun x => Smale6AllMasses.CaseIpB2.NSVUT.TreeUV2.KillUP x.1) 1 (by decide +kernel)
    (PackW.allR_one Pm_U000_4071c_m002 0 (leaf_U000_4071c_m002 0 Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m002.c0)))
def Pm_U000_4071c_m003 (j : Nat) : Prop := Smale6AllMasses.CaseIpB2.NSVUT.TreeUV2.KillUP (Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m003.EL.getD j (Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m003.R, 0)).1
theorem leaf_U000_4071c_m003 (j : Nat) (h : Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m003.ok j = true) : Pm_U000_4071c_m003 j :=
  Smale6AllMasses.CaseIpB2.NSVUT.TreeUV2.treeRootAll 0 _ _ (PackW.eq_of_okB _ h)
theorem root_U000_4071c_m003 : Smale6AllMasses.CaseIpB2.NSVUT.TreeUV2.KillUP Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m003.R :=
  Smale6AllMasses.CaseIpB2.NSVUT.TreeUV2.treeChunk 0 Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m003.R 255 (by decide) Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m003.T0 Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m003.EL (by decide +kernel)
    (PackW.mem_of_allR Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m003.EL (Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m003.R, 0) (fun x => Smale6AllMasses.CaseIpB2.NSVUT.TreeUV2.KillUP x.1) 1 (by decide +kernel)
    (PackW.allR_one Pm_U000_4071c_m003 0 (leaf_U000_4071c_m003 0 Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m003.c0)))
def Pm_U000_4071c_m004 (j : Nat) : Prop := Smale6AllMasses.CaseIpB2.NSVUT.TreeUV2.KillUP (Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m004.EL.getD j (Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m004.R, 0)).1
theorem leaf_U000_4071c_m004 (j : Nat) (h : Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m004.ok j = true) : Pm_U000_4071c_m004 j :=
  Smale6AllMasses.CaseIpB2.NSVUT.TreeUV2.treeRootAll 0 _ _ (PackW.eq_of_okB _ h)
theorem root_U000_4071c_m004 : Smale6AllMasses.CaseIpB2.NSVUT.TreeUV2.KillUP Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m004.R :=
  Smale6AllMasses.CaseIpB2.NSVUT.TreeUV2.treeChunk 0 Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m004.R 255 (by decide) Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m004.T0 Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m004.EL (by decide +kernel)
    (PackW.mem_of_allR Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m004.EL (Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m004.R, 0) (fun x => Smale6AllMasses.CaseIpB2.NSVUT.TreeUV2.KillUP x.1) 1 (by decide +kernel)
    (PackW.allR_one Pm_U000_4071c_m004 0 (leaf_U000_4071c_m004 0 Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m004.c0)))
def Pm_U000_4071c_m005 (j : Nat) : Prop := Smale6AllMasses.CaseIpB2.NSVUT.TreeUV2.KillUP (Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m005.EL.getD j (Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m005.R, 0)).1
theorem leaf_U000_4071c_m005 (j : Nat) (h : Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m005.ok j = true) : Pm_U000_4071c_m005 j :=
  Smale6AllMasses.CaseIpB2.NSVUT.TreeUV2.treeRootAll 0 _ _ (PackW.eq_of_okB _ h)
theorem root_U000_4071c_m005 : Smale6AllMasses.CaseIpB2.NSVUT.TreeUV2.KillUP Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m005.R :=
  Smale6AllMasses.CaseIpB2.NSVUT.TreeUV2.treeChunk 0 Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m005.R 255 (by decide) Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m005.T0 Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m005.EL (by decide +kernel)
    (PackW.mem_of_allR Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m005.EL (Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m005.R, 0) (fun x => Smale6AllMasses.CaseIpB2.NSVUT.TreeUV2.KillUP x.1) 1 (by decide +kernel)
    (PackW.allR_one Pm_U000_4071c_m005 0 (leaf_U000_4071c_m005 0 Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m005.c0)))
def Pm_U000_4071c_m006 (j : Nat) : Prop := Smale6AllMasses.CaseIpB2.NSVUT.TreeUV2.KillUP (Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m006.EL.getD j (Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m006.R, 0)).1
theorem leaf_U000_4071c_m006 (j : Nat) (h : Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m006.ok j = true) : Pm_U000_4071c_m006 j :=
  Smale6AllMasses.CaseIpB2.NSVUT.TreeUV2.treeRootAll 0 _ _ (PackW.eq_of_okB _ h)
theorem root_U000_4071c_m006 : Smale6AllMasses.CaseIpB2.NSVUT.TreeUV2.KillUP Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m006.R :=
  Smale6AllMasses.CaseIpB2.NSVUT.TreeUV2.treeChunk 0 Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m006.R 255 (by decide) Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m006.T0 Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m006.EL (by decide +kernel)
    (PackW.mem_of_allR Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m006.EL (Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m006.R, 0) (fun x => Smale6AllMasses.CaseIpB2.NSVUT.TreeUV2.KillUP x.1) 1 (by decide +kernel)
    (PackW.allR_one Pm_U000_4071c_m006 0 (leaf_U000_4071c_m006 0 Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m006.c0)))
def Pm_U000_4071c_m007 (j : Nat) : Prop := Smale6AllMasses.CaseIpB2.NSVUT.TreeUV2.KillUP (Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m007.EL.getD j (Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m007.R, 0)).1
theorem leaf_U000_4071c_m007 (j : Nat) (h : Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m007.ok j = true) : Pm_U000_4071c_m007 j :=
  Smale6AllMasses.CaseIpB2.NSVUT.TreeUV2.treeRootAll 0 _ _ (PackW.eq_of_okB _ h)
theorem root_U000_4071c_m007 : Smale6AllMasses.CaseIpB2.NSVUT.TreeUV2.KillUP Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m007.R :=
  Smale6AllMasses.CaseIpB2.NSVUT.TreeUV2.treeChunk 0 Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m007.R 255 (by decide) Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m007.T0 Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m007.EL (by decide +kernel)
    (PackW.mem_of_allR Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m007.EL (Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m007.R, 0) (fun x => Smale6AllMasses.CaseIpB2.NSVUT.TreeUV2.KillUP x.1) 1 (by decide +kernel)
    (PackW.allR_one Pm_U000_4071c_m007 0 (leaf_U000_4071c_m007 0 Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m007.c0)))
noncomputable def T_4071c : NSTree := unpackT6 (nat_lit 0x881818188181813)
noncomputable def EL_4071c : List (Prod Box6 Nat) := (Smale6AllMasses.CaseIpB2.NSWV.GbUVDF.ChkB2.treeCheck 0 U_4071c 255 T_4071c).2
def PU_4071c (k : Nat) : Prop := Smale6AllMasses.CaseIpB2.NSVUT.TreeUV4.KillUP4 (EL_4071c.getD k (U_4071c, 0)).1
theorem uroot_4071c : Smale6AllMasses.CaseIpB2.NSVUT.TreeUV4.KillUP4 U_4071c :=
  Smale6AllMasses.CaseIpB2.NSVUT.TreeUV4.treeChunk4 0 U_4071c 255 (by decide) T_4071c EL_4071c (by decide +kernel)
    (PackW.mem_of_allR EL_4071c (U_4071c, 0) (fun x => Smale6AllMasses.CaseIpB2.NSVUT.TreeUV4.KillUP4 x.1) 8 (by decide +kernel)
    (PackW.allR_split PU_4071c 0 4 4 4 8 rfl rfl
    (PackW.allR_split PU_4071c 0 2 2 2 4 rfl rfl
    (PackW.allR_split PU_4071c 0 1 1 1 2 rfl rfl
    (PackW.allR_one PU_4071c 0 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVUT.TreeUV4.KillUP4 B) _ _ (by decide +kernel : (EL_4071c.getD 0 (U_4071c, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m000.R) (Smale6AllMasses.CaseIpB2.NSVUT.TreeUV4.of2 _ root_U000_4071c_m000)))
    (PackW.allR_one PU_4071c 1 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVUT.TreeUV4.KillUP4 B) _ _ (by decide +kernel : (EL_4071c.getD 1 (U_4071c, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m001.R) (Smale6AllMasses.CaseIpB2.NSVUT.TreeUV4.of2 _ root_U000_4071c_m001))))
    (PackW.allR_split PU_4071c 2 1 1 3 2 rfl rfl
    (PackW.allR_one PU_4071c 2 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVUT.TreeUV4.KillUP4 B) _ _ (by decide +kernel : (EL_4071c.getD 2 (U_4071c, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m002.R) (Smale6AllMasses.CaseIpB2.NSVUT.TreeUV4.of2 _ root_U000_4071c_m002)))
    (PackW.allR_one PU_4071c 3 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVUT.TreeUV4.KillUP4 B) _ _ (by decide +kernel : (EL_4071c.getD 3 (U_4071c, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m003.R) (Smale6AllMasses.CaseIpB2.NSVUT.TreeUV4.of2 _ root_U000_4071c_m003)))))
    (PackW.allR_split PU_4071c 4 2 2 6 4 rfl rfl
    (PackW.allR_split PU_4071c 4 1 1 5 2 rfl rfl
    (PackW.allR_one PU_4071c 4 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVUT.TreeUV4.KillUP4 B) _ _ (by decide +kernel : (EL_4071c.getD 4 (U_4071c, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m004.R) (Smale6AllMasses.CaseIpB2.NSVUT.TreeUV4.of2 _ root_U000_4071c_m004)))
    (PackW.allR_one PU_4071c 5 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVUT.TreeUV4.KillUP4 B) _ _ (by decide +kernel : (EL_4071c.getD 5 (U_4071c, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m005.R) (Smale6AllMasses.CaseIpB2.NSVUT.TreeUV4.of2 _ root_U000_4071c_m005))))
    (PackW.allR_split PU_4071c 6 1 1 7 2 rfl rfl
    (PackW.allR_one PU_4071c 6 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVUT.TreeUV4.KillUP4 B) _ _ (by decide +kernel : (EL_4071c.getD 6 (U_4071c, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m006.R) (Smale6AllMasses.CaseIpB2.NSVUT.TreeUV4.of2 _ root_U000_4071c_m006)))
    (PackW.allR_one PU_4071c 7 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVUT.TreeUV4.KillUP4 B) _ _ (by decide +kernel : (EL_4071c.getD 7 (U_4071c, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_4071c_m007.R) (Smale6AllMasses.CaseIpB2.NSVUT.TreeUV4.of2 _ root_U000_4071c_m007)))))))

end Smale6AllMasses.CaseIpB2.NSO2.Cert.UG000_00276

