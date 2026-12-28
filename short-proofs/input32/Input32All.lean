import Input32

set_option autoImplicit false

/-! # Input32All: the case of input 32 for every condition on the region

`P32F.input32` is the case with the condition that is always true. The condition enters `CaseOnF` only as its last premise, so the case
holds for every condition `X`. Input 32 of the full proof, `GBC127A1.MinkB.F.ResidPiecesC2F`, is the conjunction of six such cases, each with a
condition of its own; `inputs/INPUT_32_c127c6_resid.txt` shows them. This file was written for the release. -/

theorem P32F.input32_all (X : List ℝ → Prop) :
    MinkK2.Vx.CaseOnF C127Asm.epsMT_pmmppp 1 (-1) 1 1 (-1) X :=
  fun A B m P lam c0 sig hD hlam hH hT hDz hty hsK hL _ =>
    P32F.input32 A B m P lam c0 sig hD hlam hH hT hDz hty hsK hL trivial

#check @P32F.input32_all
#print axioms P32F.input32_all
