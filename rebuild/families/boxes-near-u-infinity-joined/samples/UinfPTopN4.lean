/- GLOBAL TOP over rootUT (8 slab tops) and uinfP_slot : NSVPol.UinfPSlotHN4 -/
import NSVUVTree_v4
import NSVUPPack6_v1
import NSO2WPackGlue_v2
import NSO2WPackGlue_v3
import NSVUVAsm_v4
import UT000_S
import UT001_S
import UT010_S
import UT011_S
import UT100_S
import UT101_S
import UT110_S
import UT111_S

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
set_option maxHeartbeats 0

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.UinfPTopN4

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.TreeG
open Smale6AllMasses.CaseIpB2.NSO2W
open Smale6AllMasses.CaseIpB2.NSVUP.Pack6

noncomputable def ROOT : Box6 := ({ a0 := 0, b0 := 1099511627776, a1 := 3454216933728, b1 := 6908436066480, a2 := 0, b2 := 21990232556, a3 := 549755813888, b3 := 1099511627776, a4 := (-1099511627776), b4 := 1099511627776, a5 := (-1099511627776), b5 := 1099511627776 } : Box6)
noncomputable def T1 : NSTree := unpackT6 (nat_lit 0x883883388388333)
noncomputable def E1 : List (Prod Box6 Nat) := (Smale6AllMasses.CaseIpB2.NSWV.GbUVDF.ChkB2.treeCheck 0 ROOT 255 T1).2
def PT (k : Nat) : Prop := Smale6AllMasses.CaseIpB2.NSVUT.TreeUV4.KillUP4 (E1.getD k (ROOT, 0)).1
theorem root : Smale6AllMasses.CaseIpB2.NSVUT.TreeUV4.KillUP4 ROOT :=
  Smale6AllMasses.CaseIpB2.NSVUT.TreeUV4.treeChunk4 0 ROOT 255 (by decide) T1 E1 (by decide +kernel)
    (PackW.mem_of_allR E1 (ROOT, 0) (fun x => Smale6AllMasses.CaseIpB2.NSVUT.TreeUV4.KillUP4 x.1) 8 (by decide +kernel)
    (PackW.allR_split PT 0 4 4 4 8 rfl rfl
    (PackW.allR_split PT 0 2 2 2 4 rfl rfl
    (PackW.allR_split PT 0 1 1 1 2 rfl rfl
    (PackW.allR_one PT 0 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVUT.TreeUV4.KillUP4 B) _ _ (by decide +kernel : (E1.getD 0 (ROOT, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.UT000_S.ROOT) Smale6AllMasses.CaseIpB2.NSO2.Cert.UT000_S.root))
    (PackW.allR_one PT 1 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVUT.TreeUV4.KillUP4 B) _ _ (by decide +kernel : (E1.getD 1 (ROOT, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.UT001_S.ROOT) Smale6AllMasses.CaseIpB2.NSO2.Cert.UT001_S.root)))
    (PackW.allR_split PT 2 1 1 3 2 rfl rfl
    (PackW.allR_one PT 2 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVUT.TreeUV4.KillUP4 B) _ _ (by decide +kernel : (E1.getD 2 (ROOT, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.UT010_S.ROOT) Smale6AllMasses.CaseIpB2.NSO2.Cert.UT010_S.root))
    (PackW.allR_one PT 3 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVUT.TreeUV4.KillUP4 B) _ _ (by decide +kernel : (E1.getD 3 (ROOT, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.UT011_S.ROOT) Smale6AllMasses.CaseIpB2.NSO2.Cert.UT011_S.root))))
    (PackW.allR_split PT 4 2 2 6 4 rfl rfl
    (PackW.allR_split PT 4 1 1 5 2 rfl rfl
    (PackW.allR_one PT 4 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVUT.TreeUV4.KillUP4 B) _ _ (by decide +kernel : (E1.getD 4 (ROOT, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.UT100_S.ROOT) Smale6AllMasses.CaseIpB2.NSO2.Cert.UT100_S.root))
    (PackW.allR_one PT 5 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVUT.TreeUV4.KillUP4 B) _ _ (by decide +kernel : (E1.getD 5 (ROOT, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.UT101_S.ROOT) Smale6AllMasses.CaseIpB2.NSO2.Cert.UT101_S.root)))
    (PackW.allR_split PT 6 1 1 7 2 rfl rfl
    (PackW.allR_one PT 6 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVUT.TreeUV4.KillUP4 B) _ _ (by decide +kernel : (E1.getD 6 (ROOT, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.UT110_S.ROOT) Smale6AllMasses.CaseIpB2.NSO2.Cert.UT110_S.root))
    (PackW.allR_one PT 7 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVUT.TreeUV4.KillUP4 B) _ _ (by decide +kernel : (E1.getD 7 (ROOT, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.UT111_S.ROOT) Smale6AllMasses.CaseIpB2.NSO2.Cert.UT111_S.root))))))

theorem root_rootUT : Smale6AllMasses.CaseIpB2.NSVUT.TreeUV4.KillUP4 Smale6AllMasses.CaseIpB2.NSVUT.AsmUV.rootUT := by
  have e : ROOT = Smale6AllMasses.CaseIpB2.NSVUT.AsmUV.rootUT := by decide
  exact e ▸ root

/-- the UinfP member slot with the seam hole v4 = N3 u N3' as an exit (family slot v13 hP) -/
theorem uinfP_slot : Smale6AllMasses.CaseIpB2.NSVPol.UinfPSlotHN4 :=
  Smale6AllMasses.CaseIpB2.NSVUT.AsmUV4.uinfP_slotHN4 root_rootUT

end Smale6AllMasses.CaseIpB2.NSO2.Cert.UinfPTopN4

