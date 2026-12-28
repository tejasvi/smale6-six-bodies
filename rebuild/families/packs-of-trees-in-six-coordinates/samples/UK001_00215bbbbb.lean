/- UK001_00215bbbbb: certificates of 1 trees of boxes,
   each in a namespace of its own. -/
import NSO2GbUVDFChkB_v2
import NSVUPPack6_v1
import NSO2WPackGlue_v2

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.U001_9f_m422

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.TreeG
open Smale6AllMasses.CaseIpB2.NSO2W
open Smale6AllMasses.CaseIpB2.NSVUP.Pack6

noncomputable def R : Box6 := ({ a0 := 549755813888, b0 := 824633720832, a1 := 5181326500104, b1 := 6044881283292, a2 := 0, b2 := 21990232556, a3 := 652835028992, b3 := 687194767360, a4 := 0, b4 := 549755813888, a5 := 0, b5 := 549755813888 } : Box6)
noncomputable def T0 : NSTree := unpackT6 (nat_lit 0x8)
noncomputable def EL : List (Prod Box6 Nat) := (Smale6AllMasses.CaseIpB2.NSWV.GbUVDF.ChkB2.treeCheck 0 R 255 T0).2
noncomputable def TR : List Nat := [nat_lit 0x317]
noncomputable def ok (j : Nat) : Bool := PackW.okB (Smale6AllMasses.CaseIpB2.NSWV.GbUVDF.ChkB2.treeCheck 0 (EL.getD j (R, 0)).1 255 (unpackT6 (TR.getD j 0)))

theorem c0 : ok 0 = true := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.U001_9f_m422
