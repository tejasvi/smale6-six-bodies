import PTMFast_v1
noncomputable section

set_option autoImplicit false

/-!
# The fast evaluation equals `PTM.evalP` (`PTMFastEq_v1.lean`)

Function-level equalities, so `rw [← tubeCheckF_eq]` turns a leaf goal `PTM.tubeCheck .. = true` into the fast
check without touching the arguments. Core Lean only.
-/

namespace PTMF

open PTM PT

theorem getR_nil (n : Nat) : getR [] n = zero := rfl

theorem getR_cons_zero (h : CM) (t : List CM) : getR (h :: t) 0 = h := rfl

theorem getR_cons_succ (h : CM) (t : List CM) (j : Nat) : getR (h :: t) (j + 1) = getR t j := rfl

theorem getR_eq (l : List CM) (n : Nat) : getR l n = l.getD n zero := by
  induction l generalizing n with
  | nil => rw [getR_nil]; simp
  | cons h t ih =>
    cases n with
    | zero => rw [getR_cons_zero]; simp
    | succ j => rw [getR_cons_succ, ih]; simp

theorem getBF_eq : getBF = getB := by
  funext l x
  simp only [getBF, getB, getR_eq]

theorem stepF_eq : stepF = step := by
  funext ly fins pins seeds acc nd
  cases nd <;> simp only [stepF, step, getBF_eq]

theorem evalPF_eq : evalPF = evalP := by
  funext ly prog fins pins seeds
  simp only [evalPF, evalP, stepF_eq]

theorem lenR_eq (l : List CM) : lenR l = l.length := by
  induction l with
  | nil => rfl
  | cons h t ih => show Nat.add (lenR t) 1 = (h :: t).length; rw [ih]; rfl

theorem nodeAtF_eq : nodeAtF = nodeAt := by
  funext res k
  simp only [nodeAtF, nodeAt, getR_eq, lenR_eq]

theorem tubeCheckF_eq : tubeCheckF = tubeCheck := by
  funext ly Fp Fo Jp Jo cenD rad YD pins seedD
  simp only [tubeCheckF, tubeCheck, evalPF_eq, nodeAtF_eq]

end PTMF

#print axioms PTMF.evalPF_eq
#print axioms PTMF.tubeCheckF_eq
