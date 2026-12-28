/- H5PqF1_104_m000: a certificate for a tree of boxes.  R is the first box, T0 the tree of its cuts down to 73 boxes, and TR has
   for each of these the small tree of cases that is left there; Lean's kernel runs all their tests, in 10 steps.
   The theorem on R stands in the module that joins the certificates. -/
import NSO2H5U0Q2FChkF_v5
import NSO2PackDefs_v1
import NSO2WPackGlue_v2
import KDecide_v3

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.H5PqF1_104_m000

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2W

noncomputable def R : Box := (Box.mk 0 549755813888 0 1099511627776 0 863554413089 (-879609302221) (-769658139444) (-439804651111) (-329853488334))
noncomputable def T0 : NSTree := unpackT (nat_lit 0x8828188281288282188188121882818828128828822188188121483882882288288224831882818828128828822188288221882818188281812881882214838828822882882248312)
noncomputable def EL : List (Prod Box Nat) := (Smale6AllMasses.CaseIpB2.NSWV.H5U0Q2F.ChkF.treeCheck 0 R 255 T0).2
noncomputable def TR : List Nat := [nat_lit 0x7,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x7,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x7,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x7,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25,
  nat_lit 0x6ff25]
noncomputable def okAt (k : Nat) : Bool := PackW.okB (Smale6AllMasses.CaseIpB2.NSWV.H5U0Q2F.ChkF.treeCheck 0 (EL.getD k (R, 0)).1 255 (unpackT (TR.getD k 0)))
noncomputable def okRange (s c : Nat) : Bool := (List.range c).all (fun i => okAt (s + i))

kcheck ch0 : okRange 0 8
kcheck ch1 : okRange 8 8
kcheck ch2 : okRange 16 8
kcheck ch3 : okRange 24 8
kcheck ch4 : okRange 32 8
kcheck ch5 : okRange 40 8
kcheck ch6 : okRange 48 8
kcheck ch7 : okRange 56 8
kcheck ch8 : okRange 64 8
kcheck ch9 : okRange 72 1

end Smale6AllMasses.CaseIpB2.NSO2.Cert.H5PqF1_104_m000
