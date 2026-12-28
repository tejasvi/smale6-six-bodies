/- unit GLUE module UG000_00608 of slab 000 (BIG unit 401ae5f4, 5366 modules, 13 sub-glues) -/
import NSVUVTree_v4
import NSVUPPack6_v1
import NSO2WPackGlue_v2
import NSO2WPackGlue_v3
import UG000_00608_s012
import UK000_09638

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
set_option maxHeartbeats 0

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.UG000_00608

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.TreeG
open Smale6AllMasses.CaseIpB2.NSO2W
open Smale6AllMasses.CaseIpB2.NSVUP.Pack6

noncomputable def U_401ae5f4 : Box6 := ({ a0 := 137438953472, b0 := 206158430208, a1 := 5127354326154, b1 := 5181326500104, a2 := 0, b2 := 21990232556, a3 := 549755813888, b3 := 558345748480, a4 := (-206158430208), b4 := (-188978561024), a5 := (-584115552256), b5 := (-566935683072) } : Box6)
def Pm_U000_401ae5f4_m000 (j : Nat) : Prop := Smale6AllMasses.CaseIpB2.NSVUT.TreeUV2.KillUP (Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_401ae5f4_m000.EL.getD j (Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_401ae5f4_m000.R, 0)).1
theorem leaf_U000_401ae5f4_m000 (j : Nat) (h : Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_401ae5f4_m000.ok j = true) : Pm_U000_401ae5f4_m000 j :=
  Smale6AllMasses.CaseIpB2.NSVUT.TreeUV2.treeRootAll 0 _ _ (PackW.eq_of_okB _ h)
theorem root_U000_401ae5f4_m000 : Smale6AllMasses.CaseIpB2.NSVUT.TreeUV2.KillUP Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_401ae5f4_m000.R :=
  Smale6AllMasses.CaseIpB2.NSVUT.TreeUV2.treeChunk 0 Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_401ae5f4_m000.R 255 (by decide) Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_401ae5f4_m000.T0 Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_401ae5f4_m000.EL (by decide +kernel)
    (PackW.mem_of_allR Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_401ae5f4_m000.EL (Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_401ae5f4_m000.R, 0) (fun x => Smale6AllMasses.CaseIpB2.NSVUT.TreeUV2.KillUP x.1) 1 (by decide +kernel)
    (PackW.allR_one Pm_U000_401ae5f4_m000 0 (leaf_U000_401ae5f4_m000 0 Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_401ae5f4_m000.c0)))
def Pm_U000_401ae5f4_m001 (j : Nat) : Prop := Smale6AllMasses.CaseIpB2.NSVUT.TreeUV2.KillUP (Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_401ae5f4_m001.EL.getD j (Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_401ae5f4_m001.R, 0)).1
theorem leaf_U000_401ae5f4_m001 (j : Nat) (h : Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_401ae5f4_m001.ok j = true) : Pm_U000_401ae5f4_m001 j :=
  Smale6AllMasses.CaseIpB2.NSVUT.TreeUV2.treeRootAll 0 _ _ (PackW.eq_of_okB _ h)
theorem root_U000_401ae5f4_m001 : Smale6AllMasses.CaseIpB2.NSVUT.TreeUV2.KillUP Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_401ae5f4_m001.R :=
  Smale6AllMasses.CaseIpB2.NSVUT.TreeUV2.treeChunk 0 Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_401ae5f4_m001.R 255 (by decide) Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_401ae5f4_m001.T0 Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_401ae5f4_m001.EL (by decide +kernel)
    (PackW.mem_of_allR Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_401ae5f4_m001.EL (Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_401ae5f4_m001.R, 0) (fun x => Smale6AllMasses.CaseIpB2.NSVUT.TreeUV2.KillUP x.1) 1 (by decide +kernel)
    (PackW.allR_one Pm_U000_401ae5f4_m001 0 (leaf_U000_401ae5f4_m001 0 Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_401ae5f4_m001.c0)))
noncomputable def T_401ae5f4 : NSTree := unpackT6 (nat_lit 0x88801)
noncomputable def EL_401ae5f4 : List (Prod Box6 Nat) := (Smale6AllMasses.CaseIpB2.NSWV.GbUVDF.ChkB2.treeCheck 0 U_401ae5f4 255 T_401ae5f4).2
def PU_401ae5f4 (k : Nat) : Prop := Smale6AllMasses.CaseIpB2.NSVUT.TreeUV4.KillUP4 (EL_401ae5f4.getD k (U_401ae5f4, 0)).1
theorem uroot_401ae5f4 : Smale6AllMasses.CaseIpB2.NSVUT.TreeUV4.KillUP4 U_401ae5f4 :=
  Smale6AllMasses.CaseIpB2.NSVUT.TreeUV4.treeChunk4 0 U_401ae5f4 255 (by decide) T_401ae5f4 EL_401ae5f4 (by decide +kernel)
    (PackW.mem_of_allR EL_401ae5f4 (U_401ae5f4, 0) (fun x => Smale6AllMasses.CaseIpB2.NSVUT.TreeUV4.KillUP4 x.1) 3 (by decide +kernel)
    (PackW.allR_split PU_401ae5f4 0 1 2 1 3 rfl rfl
    (PackW.allR_one PU_401ae5f4 0 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVUT.TreeUV4.KillUP4 B) _ _ (by decide +kernel : (EL_401ae5f4.getD 0 (U_401ae5f4, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_401ae5f4_m000.R) (Smale6AllMasses.CaseIpB2.NSVUT.TreeUV4.of2 _ root_U000_401ae5f4_m000)))
    (PackW.allR_split PU_401ae5f4 1 1 1 2 2 rfl rfl
    (PackW.allR_one PU_401ae5f4 1 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVUT.TreeUV4.KillUP4 B) _ _ (by decide +kernel : (EL_401ae5f4.getD 1 (U_401ae5f4, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_401ae5f4_m001.R) (Smale6AllMasses.CaseIpB2.NSVUT.TreeUV4.of2 _ root_U000_401ae5f4_m001)))
    (PackW.allR_one PU_401ae5f4 2 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVUT.TreeUV4.KillUP4 B) _ _ (by decide +kernel : (EL_401ae5f4.getD 2 (U_401ae5f4, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.UG000_00608_s012.ROOT) Smale6AllMasses.CaseIpB2.NSO2.Cert.UG000_00608_s012.root)))))

end Smale6AllMasses.CaseIpB2.NSO2.Cert.UG000_00608

