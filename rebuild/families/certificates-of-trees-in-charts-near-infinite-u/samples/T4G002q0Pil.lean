/- T4G002q0Pil: statements about some boxes, from the statements of the files that it imports. -/
import NSVT4QSound_v3
import NSNFBox_v1
import NSO2WPackGlue_v3
import KDecide_v3
import T4G002q0N000G
import T4G002q0N001G
import T4G002q0N002G
import T4G002q0N003G
import T4G002q0N004G
import T4G002q0N005G
import T4G002q0N006G

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G002q0

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2W
open Smale6AllMasses.CaseIpB2.NSVPol
open Smale6AllMasses.CaseIpB2.NSDFormGb

def pbox : Box := { a0 := 549755813888, b0 := 687194767360, a1 := 824633720832, b1 := 962072674304, a2 := 4317772065445, b2 := 4749549271994, a3 := 0, b3 := 1264438371942, a4 := 0, b4 := 1264438371942 }
noncomputable def T1 : NSTree := unpackT (nat_lit 0x8888888344334)
noncomputable def E1 : List (Prod Box Nat) := (Smale6AllMasses.CaseIpB2.NSWV.T4Q3.treeCheckG 0 pbox 255 T1).2
def PT (k : Nat) : Prop := Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT (E1.getD k (pbox, 0)).1
theorem pilot_K : Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT pbox :=
  Smale6AllMasses.CaseIpB2.NSVPol.T4Q3.chunkG pbox T1 E1 kdecide%
    (PackW.mem_of_allR E1 (pbox, 0) (fun x => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT x.1) 7 kdecide%
    (PackW.allR_split PT 0 3 4 3 7 rfl rfl
    (PackW.allR_split PT 0 1 2 1 3 rfl rfl
    (PackW.allR_one PT 0 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT B) _ _ (kdecide% : (E1.getD 0 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000G.uroot))
    (PackW.allR_split PT 1 1 1 2 2 rfl rfl
    (PackW.allR_one PT 1 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT B) _ _ (kdecide% : (E1.getD 1 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N001G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N001G.uroot))
    (PackW.allR_one PT 2 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT B) _ _ (kdecide% : (E1.getD 2 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N002G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N002G.uroot))))
    (PackW.allR_split PT 3 2 2 5 4 rfl rfl
    (PackW.allR_split PT 3 1 1 4 2 rfl rfl
    (PackW.allR_one PT 3 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT B) _ _ (kdecide% : (E1.getD 3 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N003G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N003G.uroot))
    (PackW.allR_one PT 4 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT B) _ _ (kdecide% : (E1.getD 4 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N004G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N004G.uroot)))
    (PackW.allR_split PT 5 1 1 6 2 rfl rfl
    (PackW.allR_one PT 5 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT B) _ _ (kdecide% : (E1.getD 5 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N005G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N005G.uroot))
    (PackW.allR_one PT 6 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT B) _ _ (kdecide% : (E1.getD 6 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N006G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N006G.uroot))))))

theorem pilot_T4G002q0 : Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT pbox := pilot_K

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G002q0

#print axioms Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G002q0.pilot_T4G002q0
