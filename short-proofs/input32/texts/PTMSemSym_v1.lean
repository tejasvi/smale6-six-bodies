import PTMSemDefs_v1
noncomputable section

set_option autoImplicit false

/-!
# PTM: symbolic values of program nodes (`PTMSemSym_v1.lean`)

Reflection for the per-system identities `semAt prog k = formula`, at default limits.
* `SE`: expression trees over the inputs (`bv i`, `fv j`, `pv k`, constants) with `add, sub, neg, mul, smul, inv`.
* `symP prog`, `symAt prog k`: the computable fold that mirrors `semP`, `semAt` on trees.
* `SE.eval SC b fins pins`: the complex value of a tree.
* `semAt_eq_eval`: `semAt SC b fins pins prog k = (symAt prog k).eval SC b fins pins`, for every program.
For a concrete program the kernel computes the tree (`symAt KP 37 = tree` by `decide +kernel`), then
`simp only [SE.eval]` and `ring` prove the identity. No deep `rfl` on the complex side.
-/

namespace PTM

/-- expression trees: the symbolic value of a program node -/
inductive SE where
  | bv (i : Nat)
  | fv (j : Nat)
  | pv (k : Nat)
  | cst (a c : Int)
  | add (x y : SE)
  | sub (x y : SE)
  | neg (x : SE)
  | mul (x y : SE)
  | smul (k : Int) (x : SE)
  | inv (x : SE)
deriving DecidableEq

/-- the default tree, of value `0` -/
def SE.zero : SE := .cst 0 0

/-- one step of the symbolic evaluator (mirror of `semStep`) -/
def symStep (acc : List SE) : Node → List SE
  | .bv i => .bv i :: acc
  | .fv j => .fv j :: acc
  | .pv k => .pv k :: acc
  | .cst a c => .cst a c :: acc
  | .add x y => .add (acc.getD (x - 1) SE.zero) (acc.getD (y - 1) SE.zero) :: acc
  | .sub x y => .sub (acc.getD (x - 1) SE.zero) (acc.getD (y - 1) SE.zero) :: acc
  | .neg x => .neg (acc.getD (x - 1) SE.zero) :: acc
  | .mul x y => .mul (acc.getD (x - 1) SE.zero) (acc.getD (y - 1) SE.zero) :: acc
  | .smul k x => .smul k (acc.getD (x - 1) SE.zero) :: acc
  | .rcp x _ => .inv (acc.getD (x - 1) SE.zero) :: acc
  | .norm x => acc.getD (x - 1) SE.zero :: acc

/-- symbolic values of all nodes, newest first -/
def symP (prog : List Node) : List SE := prog.foldl symStep []

/-- the symbolic value of node `k` (absolute index, `0` = first node) -/
def symAt (prog : List Node) (k : Nat) : SE :=
  let r := symP prog
  r.getD (r.length - 1 - k) SE.zero

/-- the complex value of a tree -/
noncomputable def SE.eval (SC : ℕ) (b : ℕ → ℂ) (fins pins : List ℂ) : SE → ℂ
  | .bv i => b i
  | .fv j => fins.getD j 0
  | .pv k => pins.getD k 0
  | .cst a c => ((a : ℂ) + (c : ℂ) * Complex.I) / 2 ^ SC
  | .add x y => x.eval SC b fins pins + y.eval SC b fins pins
  | .sub x y => x.eval SC b fins pins - y.eval SC b fins pins
  | .neg x => -x.eval SC b fins pins
  | .mul x y => x.eval SC b fins pins * y.eval SC b fins pins
  | .smul k x => (k : ℂ) * x.eval SC b fins pins
  | .inv x => (x.eval SC b fins pins)⁻¹

section

variable (SC : ℕ) (b : ℕ → ℂ) (fins pins : List ℂ)

theorem SE.eval_zero : SE.zero.eval SC b fins pins = 0 := by
  simp [SE.zero, SE.eval]

theorem getD_map_eval (acc : List SE) (k : ℕ) :
    (acc.map (SE.eval SC b fins pins)).getD k 0 = (acc.getD k SE.zero).eval SC b fins pins := by
  induction acc generalizing k with
  | nil => exact (SE.eval_zero SC b fins pins).symm
  | cons a acc ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [List.map_cons, List.getD_cons_succ, List.getD_cons_succ]
      exact ih k

theorem semStep_map (acc : List SE) (nd : Node) :
    semStep SC b fins pins (acc.map (SE.eval SC b fins pins)) nd =
      (symStep acc nd).map (SE.eval SC b fins pins) := by
  cases nd <;> simp only [semStep, symStep, List.map_cons, SE.eval, getD_map_eval]

theorem semP_fold (prog : List Node) (acc : List SE) :
    prog.foldl (semStep SC b fins pins) (acc.map (SE.eval SC b fins pins)) =
      (prog.foldl symStep acc).map (SE.eval SC b fins pins) := by
  induction prog generalizing acc with
  | nil => rfl
  | cons nd prog ih =>
    rw [List.foldl_cons, List.foldl_cons, semStep_map]
    exact ih _

theorem semP_eq_map (prog : List Node) :
    semP SC b fins pins prog = (symP prog).map (SE.eval SC b fins pins) :=
  semP_fold SC b fins pins prog []

/-- the value of a program node is the value of its symbolic tree -/
theorem semAt_eq_eval (prog : List Node) (k : ℕ) :
    semAt SC b fins pins prog k = (symAt prog k).eval SC b fins pins := by
  show (semP SC b fins pins prog).getD ((semP SC b fins pins prog).length - 1 - k) 0 =
    ((symP prog).getD ((symP prog).length - 1 - k) SE.zero).eval SC b fins pins
  rw [semP_eq_map, List.length_map, getD_map_eval]

end

end PTM

#print axioms PTM.semAt_eq_eval
