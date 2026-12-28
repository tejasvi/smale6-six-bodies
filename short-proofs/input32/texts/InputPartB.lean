import Input32
import L32PartA
noncomputable section

set_option autoImplicit false

/-! # InputPartB: the sentence `L32PartA.PartB` (the premises of input 32 and the strip give `False`), and back to `CaseOnF` -/

namespace P32F

theorem partB : L32PartA.PartB :=
  fun A B m P lam c0 sig hD hlam hH hT hDz hty hsK hL _ => input32 A B m P lam c0 sig hD hlam hH hT hDz hty hsK hL trivial

example : MinkK2.Vx.CaseOnF C127Asm.epsMT_pmmppp 1 (-1) 1 1 (-1) (fun _ => True) := L32PartA.caseOnF_of_partB partB

end P32F

example : L32PartA.PartB := P32F.partB

set_option pp.fullNames true
#print L32PartA.PartB
#print L32PartA.Strip
#check @P32F.partB
#check @P32F.input32
#print axioms P32F.partB
#print axioms P32F.input32
