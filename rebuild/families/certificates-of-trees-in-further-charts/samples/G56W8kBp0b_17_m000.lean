/- G56W8kBp0b_17_m000: a certificate for a tree of boxes.  R is the first box, T0 the tree of its cuts down to 52 boxes, and TR has
   for each of these the small tree of cases that is left there; Lean's kernel runs all their tests, in 52 steps.
   Trees are packed into numbers, one digit (base 16) after the other, the first lowest.
   The theorem on R stands in the module that joins the certificates. -/
import NSO2SUi2WpkAndChk_v5
import NSO2PackDefs_v1
import NSO2WPackGlue_v2
import KDecide_v3

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.G56W8kBp0b_17_m000

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2W

noncomputable def R : Box := (Box.mk 687194767360 755914244096 180388626432 270582939648 549755813888 824633720832 (-25769803776) (-12884901888) 15032385536 25769803776)
noncomputable def T0 : NSTree := unpackT (nat_lit 0x8838832882188382882108880488038848328838832188483884832883883210488834888342884884218883488428848842103)
noncomputable def EL : List (Prod Box Nat) := (Smale6AllMasses.CaseIpB2.NSWV.SUi2Wpk.AndChk5.treeCheck 0 R 255 T0).2
noncomputable def TR : List Nat := [nat_lit 0x6ff25,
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
noncomputable def okAt (k : Nat) : Bool := PackW.okB (Smale6AllMasses.CaseIpB2.NSWV.SUi2Wpk.AndChk5.treeCheck 0 (EL.getD k (R, 0)).1 255 (unpackT (TR.getD k 0)))
noncomputable def okRange (s c : Nat) : Bool := (List.range c).all (fun i => okAt (s + i))

kcheck ch0 : okRange 0 1
kcheck ch1 : okRange 1 1
kcheck ch2 : okRange 2 1
kcheck ch3 : okRange 3 1
kcheck ch4 : okRange 4 1
kcheck ch5 : okRange 5 1
kcheck ch6 : okRange 6 1
kcheck ch7 : okRange 7 1
kcheck ch8 : okRange 8 1
kcheck ch9 : okRange 9 1
kcheck ch10 : okRange 10 1
kcheck ch11 : okRange 11 1
kcheck ch12 : okRange 12 1
kcheck ch13 : okRange 13 1
kcheck ch14 : okRange 14 1
kcheck ch15 : okRange 15 1
kcheck ch16 : okRange 16 1
kcheck ch17 : okRange 17 1
kcheck ch18 : okRange 18 1
kcheck ch19 : okRange 19 1
kcheck ch20 : okRange 20 1
kcheck ch21 : okRange 21 1
kcheck ch22 : okRange 22 1
kcheck ch23 : okRange 23 1
kcheck ch24 : okRange 24 1
kcheck ch25 : okRange 25 1
kcheck ch26 : okRange 26 1
kcheck ch27 : okRange 27 1
kcheck ch28 : okRange 28 1
kcheck ch29 : okRange 29 1
kcheck ch30 : okRange 30 1
kcheck ch31 : okRange 31 1
kcheck ch32 : okRange 32 1
kcheck ch33 : okRange 33 1
kcheck ch34 : okRange 34 1
kcheck ch35 : okRange 35 1
kcheck ch36 : okRange 36 1
kcheck ch37 : okRange 37 1
kcheck ch38 : okRange 38 1
kcheck ch39 : okRange 39 1
kcheck ch40 : okRange 40 1
kcheck ch41 : okRange 41 1
kcheck ch42 : okRange 42 1
kcheck ch43 : okRange 43 1
kcheck ch44 : okRange 44 1
kcheck ch45 : okRange 45 1
kcheck ch46 : okRange 46 1
kcheck ch47 : okRange 47 1
kcheck ch48 : okRange 48 1
kcheck ch49 : okRange 49 1
kcheck ch50 : okRange 50 1
kcheck ch51 : okRange 51 1

end Smale6AllMasses.CaseIpB2.NSO2.Cert.G56W8kBp0b_17_m000
