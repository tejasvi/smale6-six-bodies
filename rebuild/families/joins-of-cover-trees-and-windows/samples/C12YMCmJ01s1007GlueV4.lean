/- C12YMCmJ01s1007GlueV4: from the certificates of the tree C12YMCmJ01s1007 to the statements about its boxes, from the last piece to the first.
   ok_c<k> is the statement about piece number k. -/
import C12YMBoxCMV2
import C12YMCmJ01s1007_0

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.C12YMCmJ01s1007

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.P3YS.C12YMCmChk
open Smale6AllMasses.CaseIpB2.NSO2.C12YM.BoxCM2

theorem ok_c0 (hst : Smale6AllMasses.CaseIpB2.NSO2.C12YM.BoxCM2.StageZ) : forall e, Nat.testBit 255 e = true -> Smale6AllMasses.CaseIpB2.NSO2.C12YM.BoxCM2.KillOKZ (1) (33 / 32) (fun _ => False) box_c0 :=
  Smale6AllMasses.CaseIpB2.NSO2.C12YM.BoxCM2.treeCheckAll_sound_Z (1 : Real) (33 / 32 : Real) hst (fun _ => False) 0 box_c0 255 tree_c0 [] cert_c0 (by intro x hx; simp at hx)

theorem root_C12YMCmJ01s1007 (hst : Smale6AllMasses.CaseIpB2.NSO2.C12YM.BoxCM2.StageZ) : forall e, e < 8 -> Smale6AllMasses.CaseIpB2.NSO2.C12YM.BoxCM2.KillOKZ (1) (33 / 32) (fun _ => False) box_c0 :=
  fun e he => ok_c0 hst e (Smale6AllMasses.CaseIpB2.NSO2.C12YM.BoxCM2.testBit_255 e he)

end Smale6AllMasses.CaseIpB2.NSO2.Cert.C12YMCmJ01s1007

#print axioms Smale6AllMasses.CaseIpB2.NSO2.Cert.C12YMCmJ01s1007.root_C12YMCmJ01s1007
