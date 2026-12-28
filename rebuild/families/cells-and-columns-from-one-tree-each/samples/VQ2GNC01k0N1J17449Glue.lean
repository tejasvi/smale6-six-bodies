/- VQ2GNC01k0N1J17449: the statement for the whole box pbox, from the 4 files that it imports. -/
import TMQNC01D7Root_v1
import NSNFBoxW_v1
import NSO2WPackGlue_v3
import KDecide_v3
import VQ2GNC01k0N1J17449G000
import VQ2GNC01k0N1J17449G001
import VQ2GNC01k0N1J17449G002
import VQ2GNC01k0N1J17449G003

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.VQ2GNC01k0N1J17449

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2W
open Smale6AllMasses.CaseIpB2.NSDFormGb

def pbox : Box := { a0 := 1099511627776, b0 := 2199023255552, a1 := 274877906944, b1 := 412316860416, a2 := 687194767360, b2 := 824633720832, a3 := 687194767360, b3 := 824633720832, a4 := 549755813888, b4 := 687194767360 }
noncomputable def T1 : NSTree := unpackT (nat_lit 0x8828080)
noncomputable def E1 : List (Prod Box Nat) := (F2fbTMQ.C01D7.tcNQ 0 pbox 255 T1).2
def PT (k : Nat) : Prop := Smale6AllMasses.CaseIpB2.NSVQ3NS.C01D7.KB (E1.getD k (pbox, 0)).1
theorem pilot_K : Smale6AllMasses.CaseIpB2.NSVQ3NS.C01D7.KB pbox :=
  F2fbTMQ.C01D7.chunkGQ pbox T1 E1 kdecide%
    (PackW.mem_of_allR E1 (pbox, 0) (fun x => Smale6AllMasses.CaseIpB2.NSVQ3NS.C01D7.KB x.1) 4 kdecide%
    (PackW.allR_split PT 0 2 2 2 4 rfl rfl
    (PackW.allR_split PT 0 1 1 1 2 rfl rfl
    (PackW.allR_one PT 0 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVQ3NS.C01D7.KB B) _ _ (kdecide% : (E1.getD 0 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.VQ2GNC01k0N1J17449G000.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.VQ2GNC01k0N1J17449G000.uroot))
    (PackW.allR_one PT 1 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVQ3NS.C01D7.KB B) _ _ (kdecide% : (E1.getD 1 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.VQ2GNC01k0N1J17449G001.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.VQ2GNC01k0N1J17449G001.uroot)))
    (PackW.allR_split PT 2 1 1 3 2 rfl rfl
    (PackW.allR_one PT 2 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVQ3NS.C01D7.KB B) _ _ (kdecide% : (E1.getD 2 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.VQ2GNC01k0N1J17449G002.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.VQ2GNC01k0N1J17449G002.uroot))
    (PackW.allR_one PT 3 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVQ3NS.C01D7.KB B) _ _ (kdecide% : (E1.getD 3 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.VQ2GNC01k0N1J17449G003.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.VQ2GNC01k0N1J17449G003.uroot)))))

theorem rootsOK_VQ2GNC01k0N1J17449 :
    forall i, i < 1 -> 17449 * 1 + i < (8 * 2 ^ 0 / 8 * 25088) -> forall qc, qc < 3 -> Smale6AllMasses.CaseIpB2.NSO2.Iface.RootOK (Smale6AllMasses.CaseIpB2.NSO2.Bulk.BulkHand9Qi 0 1) 0 1 qc (Smale6AllMasses.CaseIpB2.NSO2.BulkRoots2.rootBoxM 0 0 8 (17449 * 1 + i)) :=
  Smale6AllMasses.CaseIpB2.NSVQ3NS.C01D7.rootsOK_of 0 8 17449 _ (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVQ3NS.C01D7.KB B) _ _ (kdecide% : Smale6AllMasses.CaseIpB2.NSO2.BulkRoots2.rootBoxM 0 0 8 (17449 * 1 + 0) = pbox) pilot_K)

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.VQ2GNC01k0N1J17449

#print axioms Smale6AllMasses.CaseIpB2.NSO2.SlabCert.VQ2GNC01k0N1J17449.rootsOK_VQ2GNC01k0N1J17449
