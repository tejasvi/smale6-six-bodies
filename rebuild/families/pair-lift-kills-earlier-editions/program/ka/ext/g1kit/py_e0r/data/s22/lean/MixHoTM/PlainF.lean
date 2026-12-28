import MixHoTM.SLPSem
import MixHoTM.Check
import MixFact.FactoredV1

set_option autoImplicit false

/-! # MixHoTM.PlainF (s22, 2026-12-11): the plain lift coordinates of a factored point as a program

`toPlainF z c` for `c = 1 .. 5` (`e, d35, d12 = e r12, d13 = d35 r13, d23 = e (d35 r23)`) as the outputs of one straight-line
program over the unknowns `z 0 .. z 5` at env slots `3 .. 8` (`envOf 3 6`). The program reads no parameter, so it serves every
class and both factored charts (rho3 or kappa). For the static plain hulls of a certificate (lean6eng8a / s18:
evaluate over the box env). Standard axioms only. -/

namespace MixHoTM.PlainF

open MixHoTM.V0 MixHoTM.Sem MixHoTM.Chk MixFact

def prog : List Ins := [.var 4, .var 5, .var 6, .var 7, .var 8, .mul 0 2, .mul 1 3, .mul 1 4, .mul 0 7]
def out : List Nat := [0, 1, 5, 6, 8]

theorem plain1 (par z : Nat → ℂ) : rget (ceval (envOf 3 6 par z) prog) (out.getD 0 0) = toPlainF z 1 := by
  rw [toPlainF_1]; rfl
theorem plain2 (par z : Nat → ℂ) : rget (ceval (envOf 3 6 par z) prog) (out.getD 1 0) = toPlainF z 2 := by
  rw [toPlainF_2]; rfl
theorem plain3 (par z : Nat → ℂ) : rget (ceval (envOf 3 6 par z) prog) (out.getD 2 0) = toPlainF z 3 := by
  rw [toPlainF_3]; rfl
theorem plain4 (par z : Nat → ℂ) : rget (ceval (envOf 3 6 par z) prog) (out.getD 3 0) = toPlainF z 4 := by
  rw [toPlainF_4]; rfl
theorem plain5 (par z : Nat → ℂ) : rget (ceval (envOf 3 6 par z) prog) (out.getD 4 0) = toPlainF z 5 := by
  rw [toPlainF_5]; rfl

/-- all five at once: output `c - 1` is the plain coordinate `c` -/
theorem plain_c (par z : Nat → ℂ) (c : Nat) (h1 : 1 ≤ c) (h5 : c ≤ 5) :
    rget (ceval (envOf 3 6 par z) prog) (out.getD (c - 1) 0) = toPlainF z c := by
  interval_cases c
  · exact plain1 par z
  · exact plain2 par z
  · exact plain3 par z
  · exact plain4 par z
  · exact plain5 par z

end MixHoTM.PlainF

#print axioms MixHoTM.PlainF.plain_c
