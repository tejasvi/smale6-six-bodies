import PTMDefs_v1
import PTMCore_v1
noncomputable section

set_option autoImplicit false

/-!
# PTM semantic evaluator (`PTMSemDefs_v1.lean`)

The complex-valued meaning of a term program, shared by the model soundness (`PTMSem_v1`, S7) and the
differentiation soundness (S8, `diffP` of `PTMDiff_v1`). `semP SC b fins pins prog` folds the program exactly as
`evalP` does (results newest first, back-references `x - 1`, defaults `0`), with
* `bv i ↦ b i` (base point), `fv j ↦ fins[j]` (fibre point), `pv k ↦ pins[k]` (parameter values),
* `cst a c ↦ (a + c i) / 2 ^ SC`, `smul k x ↦ k * x`, `rcp x r ↦ x⁻¹` (the seed only matters for the model),
  `norm x ↦ x`.
-/

namespace PTM

/-- one step of the complex evaluator -/
noncomputable def semStep (SC : ℕ) (b : ℕ → ℂ) (fins pins : List ℂ) (acc : List ℂ) : Node → List ℂ
  | .bv i => b i :: acc
  | .fv j => fins.getD j 0 :: acc
  | .pv k => pins.getD k 0 :: acc
  | .cst a c => (((a : ℂ) + (c : ℂ) * Complex.I) / 2 ^ SC) :: acc
  | .add x y => (acc.getD (x - 1) 0 + acc.getD (y - 1) 0) :: acc
  | .sub x y => (acc.getD (x - 1) 0 - acc.getD (y - 1) 0) :: acc
  | .neg x => (-acc.getD (x - 1) 0) :: acc
  | .mul x y => (acc.getD (x - 1) 0 * acc.getD (y - 1) 0) :: acc
  | .smul k x => ((k : ℂ) * acc.getD (x - 1) 0) :: acc
  | .rcp x _ => (acc.getD (x - 1) 0)⁻¹ :: acc
  | .norm x => acc.getD (x - 1) 0 :: acc

/-- complex values of all nodes, newest first -/
noncomputable def semP (SC : ℕ) (b : ℕ → ℂ) (fins pins : List ℂ) (prog : List Node) : List ℂ :=
  prog.foldl (semStep SC b fins pins) []

/-- the value of node `k` (absolute index, `0` = first node) -/
noncomputable def semAt (SC : ℕ) (b : ℕ → ℂ) (fins pins : List ℂ) (prog : List Node) (k : ℕ) : ℂ :=
  let r := semP SC b fins pins prog
  r.getD (r.length - 1 - k) 0

end PTM
