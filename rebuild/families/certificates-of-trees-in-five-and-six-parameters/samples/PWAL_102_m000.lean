/- PWAL_102_m000: a certificate for a tree of boxes.  R is the first box, T0 the tree of its cuts down to 8 boxes, and TR has
   for each of these the small tree of cases that is left there; Lean's kernel runs all their tests, in 8 steps.
   The theorem on R stands in the module that joins the certificates. -/
import NSO2UinfPWAAndChk4_v7
import NSWVFastUinfPWA4_v7
import NSVUPPack6_v1
import NSO2WPackGlue_v2

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.PWAL_102_m000

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.TreeG
open Smale6AllMasses.CaseIpB2.NSO2W
open Smale6AllMasses.CaseIpB2.NSVUP.Pack6

noncomputable def R : Box6 := ({ a0 := 0, b0 := 343597383680, a1 := (-549755813888), b1 := 0, a2 := 549755813888, b2 := 566935683072, a3 := 0, b3 := 21474836480, a4 := (-1099511627776), b4 := (-549755813888), a5 := (-1099511627776), b5 := (-549755813888) } : Box6)
noncomputable def T0 : NSTree := unpackT6 (nat_lit 0x884884288488421)
noncomputable def EL : List (Prod Box6 Nat) := (Smale6AllMasses.CaseIpB2.NSWV.UinfPWA.AndChk4.treeCheck 0 R 255 T0).2
noncomputable def TR : List Nat := [nat_lit 0x6ff2507a,
  nat_lit 0x6ff256ff2546ff25a,
  nat_lit 0x6ff2507a,
  nat_lit 0x6ff256ff2546ff25a,
  nat_lit 0x6ff2507a,
  nat_lit 0x6ff256ff2546ff25a,
  nat_lit 0x6ff2507a,
  nat_lit 0x6ff256ff2546ff25a]
noncomputable def ok (j : Nat) : Bool := PackW.okB (Smale6AllMasses.CaseIpB2.NSWV.UinfPWA.AndChk4.treeCheck 0 (EL.getD j (R, 0)).1 255 (unpackT6 (TR.getD j 0)))

theorem c0 : ok 0 = true := by unfold ok; rw [Smale6AllMasses.CaseIpB2.NSWV.Fast.UinfPWA.treeCheck_eq]; decide +kernel
theorem c1 : ok 1 = true := by unfold ok; rw [Smale6AllMasses.CaseIpB2.NSWV.Fast.UinfPWA.treeCheck_eq]; decide +kernel
theorem c2 : ok 2 = true := by unfold ok; rw [Smale6AllMasses.CaseIpB2.NSWV.Fast.UinfPWA.treeCheck_eq]; decide +kernel
theorem c3 : ok 3 = true := by unfold ok; rw [Smale6AllMasses.CaseIpB2.NSWV.Fast.UinfPWA.treeCheck_eq]; decide +kernel
theorem c4 : ok 4 = true := by unfold ok; rw [Smale6AllMasses.CaseIpB2.NSWV.Fast.UinfPWA.treeCheck_eq]; decide +kernel
theorem c5 : ok 5 = true := by unfold ok; rw [Smale6AllMasses.CaseIpB2.NSWV.Fast.UinfPWA.treeCheck_eq]; decide +kernel
theorem c6 : ok 6 = true := by unfold ok; rw [Smale6AllMasses.CaseIpB2.NSWV.Fast.UinfPWA.treeCheck_eq]; decide +kernel
theorem c7 : ok 7 = true := by unfold ok; rw [Smale6AllMasses.CaseIpB2.NSWV.Fast.UinfPWA.treeCheck_eq]; decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.PWAL_102_m000
