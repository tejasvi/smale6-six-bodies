import L32Defs
import PartA8

set_option autoImplicit false

/-! # L32PartA: part A of input 32 in the words of L32Defs, and part B as ONE sentence

* `del_eq`: `C127Asm.Del` (written out case by case) is `P32A.Del` (the `det3` form); the one equality that
  `P32A.hyp_of_main` asks for.
* `Strip`: the conclusion of `P32A.partA_caseOnF` (= `P32A.partA_inner`), in the words of L32Defs (`P32A.Q A B k l = (A l - A k) * (B l - B k)`).
* `partA_ours`: `P32A.partA_caseOnF` with the premises of `MinkK2.Vx.CaseOnF C127Asm.epsMT_pmmppp 1 (-1) 1 1 (-1)` in their own
  text; proof: `P32A.hyp_of_main` and `P32A.partA_inner`.
* `PartB`: WHAT THE STRIP HAS TO GIVE: every premise of that `CaseOnF` (the premise `X (cpt A B)` with `X = fun _ => True` says
  nothing and is left out) together with `Strip` gives `False`.
* `caseOnF_of_partB : PartB → MinkK2.Vx.CaseOnF C127Asm.epsMT_pmmppp 1 (-1) 1 1 (-1) (fun _ => True)`.
* `caseOnF_true_any`: that case gives the same `CaseOnF` for EVERY region filter `X` (all six conjuncts of input 32's
  `GBC127A1.MinkB.F.ResidPiecesC2F` are such cases). -/

namespace L32PartA

/-- `C127Asm.Del` is `P32A.Del`. -/
theorem del_eq (A B : Fin 4 → ℝ) (k : Fin 4) : C127Asm.Del A B k = P32A.Del A B k := by
  fin_cases k
  · show -B 1 * A 2 + B 1 * A 3 + B 2 * A 1 - B 2 * A 3 - B 3 * A 1 + B 3 * A 2 =
      (A 2 - A 1) * (B 3 - B 1) - (A 3 - A 1) * (B 2 - B 1)
    ring
  · show B 0 * A 2 - B 0 * A 3 - B 2 * A 0 + B 2 * A 3 + B 3 * A 0 - B 3 * A 2 =
      -((A 2 - A 0) * (B 3 - B 0) - (A 3 - A 0) * (B 2 - B 0))
    ring
  · show -B 0 * A 1 + B 0 * A 3 + B 1 * A 0 - B 1 * A 3 - B 3 * A 0 + B 3 * A 1 =
      (A 1 - A 0) * (B 3 - B 0) - (A 3 - A 0) * (B 1 - B 0)
    ring
  · show B 0 * A 1 - B 0 * A 2 - B 1 * A 0 + B 1 * A 2 + B 2 * A 0 - B 2 * A 1 =
      -((A 1 - A 0) * (B 2 - B 0) - (A 2 - A 0) * (B 1 - B 0))
    ring

/-- The strip: the conclusion of `P32A.partA_caseOnF` in the words of L32Defs. -/
def Strip (A B m : Fin 4 → ℝ) (P : Fin 4 → Fin 4 → ℝ) (lam : ℝ) : Prop :=
  ((617/1000)^2 * ((A 1 - A 0) * (B 1 - B 0)) ≤ (A 2 - A 1) * (B 2 - B 1) ∧
      (A 3 - A 1) * (B 3 - B 1) ≤ (7/10)^2 * ((A 1 - A 0) * (B 1 - B 0))) ∧
    (lam < P 0 1 ^ 3 ∧ P 0 1 ^ 3 ≤ (1 + 2/1000) * lam) ∧
    ((998/1000) * m 1 ≤ m 0 ∧ m 0 ≤ (1003/1000) * m 1 ∧ m 2 ≤ m 0/1000 ∧ m 3 ≤ m 0/1000) ∧
    (C127Asm.mBarA m A < A 1 ∧ A 0 < C127Asm.mBarA m A)

/-- **Part A** (`P32A.partA_caseOnF`) with the premises in the words of L32Defs. -/
theorem partA_ours (A B m : Fin 4 → ℝ) (P : Fin 4 → Fin 4 → ℝ) (lam c0 sig : ℝ)
    (hD : C127Asm.MinkChainData C127Asm.epsMT_pmmppp A B m P lam c0) (hlam : lam = 1 / (m 0 + m 1 + m 2 + m 3))
    (hT : C127Asm.T1Poly m A)
    (hDz : ∀ k l, k ≠ l → m k * m l * (P k l ^ 3 - lam) = sig * C127Asm.Del A B k * C127Asm.Del A B l)
    (hty : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 < ε * 1 * C127Asm.Del A B 0 ∧ 0 < ε * (-1) * C127Asm.Del A B 1 ∧
      0 < ε * 1 * C127Asm.Del A B 2 ∧ 0 < ε * 1 * C127Asm.Del A B 3)
    (hsK : 0 < (-1) * sig) : Strip A B m P lam := by
  obtain ⟨h01, h12, h23, hm, hc0, -, hQ, heps, -, -, -⟩ := hD
  exact P32A.partA_inner
    (P32A.hyp_of_main (D := C127Asm.Del A B) (fun k => del_eq A B k) h01 h12 h23 hm hc0 hQ heps hlam hT hDz hty hsK)

/-- **PART B: what the strip has to give.** Every premise of
`MinkK2.Vx.CaseOnF C127Asm.epsMT_pmmppp 1 (-1) 1 1 (-1) (fun _ => True)` and the strip give `False`. -/
def PartB : Prop :=
  ∀ (A B m : Fin 4 → ℝ) (P : Fin 4 → Fin 4 → ℝ) (lam c0 sig : ℝ),
    C127Asm.MinkChainData C127Asm.epsMT_pmmppp A B m P lam c0 →
    lam = 1 / (m 0 + m 1 + m 2 + m 3) → C127Asm.HoldR m P → C127Asm.T1Poly m A →
    (∀ k l, k ≠ l → m k * m l * (P k l ^ 3 - lam) = sig * C127Asm.Del A B k * C127Asm.Del A B l) →
    (∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 < ε * 1 * C127Asm.Del A B 0 ∧ 0 < ε * (-1) * C127Asm.Del A B 1 ∧
      0 < ε * 1 * C127Asm.Del A B 2 ∧ 0 < ε * 1 * C127Asm.Del A B 3) →
    0 < (-1) * sig → MinkK2.Vx.CoreLinkF A B m P c0 → Strip A B m P lam → False

/-- **Part B gives the case of input 32.** -/
theorem caseOnF_of_partB (hB : PartB) :
    MinkK2.Vx.CaseOnF C127Asm.epsMT_pmmppp 1 (-1) 1 1 (-1) (fun _ => True) := by
  intro A B m P lam c0 sig hD hlam hH hT hDz hty hsK hL _
  exact hB A B m P lam c0 sig hD hlam hH hT hDz hty hsK hL (partA_ours A B m P lam c0 sig hD hlam hT hDz hty hsK)

/-- The case with `X = fun _ => True` gives the case for every region filter `X`. -/
theorem caseOnF_true_any {eps : Fin 4 → Fin 4 → ℝ} {t0 t1 t2 t3 sK : ℝ}
    (h : MinkK2.Vx.CaseOnF eps t0 t1 t2 t3 sK (fun _ => True)) (X : List ℝ → Prop) :
    MinkK2.Vx.CaseOnF eps t0 t1 t2 t3 sK X := by
  intro A B m P lam c0 sig h1 h2 h3 h4 h5 h6 h7 h8 _
  exact h A B m P lam c0 sig h1 h2 h3 h4 h5 h6 h7 h8 trivial

end L32PartA

set_option pp.fullNames true in
#print L32PartA.PartB
set_option pp.fullNames true in
#print L32PartA.Strip
#check @L32PartA.caseOnF_of_partB
#check @L32PartA.partA_ours
#print axioms L32PartA.del_eq
#print axioms L32PartA.partA_ours
#print axioms L32PartA.caseOnF_of_partB
#print axioms L32PartA.caseOnF_true_any
