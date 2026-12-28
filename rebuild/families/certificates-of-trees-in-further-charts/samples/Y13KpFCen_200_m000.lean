/- Y13KpFCen_200_m000: a certificate for a tree of boxes.  R is the first box, T0 the tree of its cuts down to 16 boxes, and TR has
   for each of these the small tree of cases that is left there; Lean's kernel runs all their tests, in 16 steps.
   The theorem on R stands in the module that joins the certificates. -/
import NSO2Y13KpFChkH_v1
import NSVUPPack6_v1
import NSO2WPackGlue_v2

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Y13KpFCen_200_m000

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.TreeG
open Smale6AllMasses.CaseIpB2.NSO2W
open Smale6AllMasses.CaseIpB2.NSVUP.Pack6

noncomputable def R : Box6 := ({ a0 := 0, b0 := 439804651110, a1 := 4672924418048, b1 := 4913442586624, a2 := 0, b2 := 206158430208, a3 := 549755813888, b3 := 584115552256, a4 := 0, b4 := 549755813888, a5 := (-1099511627776), b5 := 0 } : Box6)
noncomputable def T0 : NSTree := unpackT6 (nat_lit 0x8808803880880338808803880880333)
noncomputable def EL : List (Prod Box6 Nat) := (Smale6AllMasses.CaseIpB2.NSWV.Y13KpF.ChkH.treeCheck 0 R 255 T0).2
noncomputable def TR : List Nat := [nat_lit 0x6ff251176ff25a46ff25a6ff251176ff25a46ff251176ff25a406ff25a0,
  nat_lit 0x6ff251176ff25a46ff25a,
  nat_lit 0x6ff251176ff25a46ff25a6ff251176ff25a46ff251176ff25a406ff25a0,
  nat_lit 0x6ff251176ff25a46ff25a,
  nat_lit 0x6ff251176ff25a46ff25a6ff251176ff25a46ff251176ff25a406ff25a0,
  nat_lit 0x6ff251176ff25a46ff25a,
  nat_lit 0x6ff251176ff25a46ff25a6ff251176ff25a46ff251176ff25a406ff25a0,
  nat_lit 0x6ff251176ff25a46ff25a,
  nat_lit 0x6ff251176ff25a46ff25a6ff251176ff25a46ff251176ff25a406ff25a0,
  nat_lit 0x6ff251176ff25a46ff25a,
  nat_lit 0x6ff251176ff25a46ff25a6ff251176ff25a46ff251176ff25a406ff25a0,
  nat_lit 0x6ff251176ff25a46ff25a,
  nat_lit 0x6ff251176ff25a46ff25a6ff251176ff25a46ff251176ff25a406ff25a0,
  nat_lit 0x6ff251176ff25a46ff25a,
  nat_lit 0x6ff251176ff25a46ff25a6ff251176ff25a46ff251176ff25a406ff25a0,
  nat_lit 0x6ff251176ff25a46ff25a]
noncomputable def ok (j : Nat) : Bool := PackW.okB (Smale6AllMasses.CaseIpB2.NSWV.Y13KpF.ChkH.treeCheck 0 (EL.getD j (R, 0)).1 255 (unpackT6 (TR.getD j 0)))

theorem c0 : ok 0 = true := by decide +kernel
theorem c1 : ok 1 = true := by decide +kernel
theorem c2 : ok 2 = true := by decide +kernel
theorem c3 : ok 3 = true := by decide +kernel
theorem c4 : ok 4 = true := by decide +kernel
theorem c5 : ok 5 = true := by decide +kernel
theorem c6 : ok 6 = true := by decide +kernel
theorem c7 : ok 7 = true := by decide +kernel
theorem c8 : ok 8 = true := by decide +kernel
theorem c9 : ok 9 = true := by decide +kernel
theorem c10 : ok 10 = true := by decide +kernel
theorem c11 : ok 11 = true := by decide +kernel
theorem c12 : ok 12 = true := by decide +kernel
theorem c13 : ok 13 = true := by decide +kernel
theorem c14 : ok 14 = true := by decide +kernel
theorem c15 : ok 15 = true := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Y13KpFCen_200_m000
