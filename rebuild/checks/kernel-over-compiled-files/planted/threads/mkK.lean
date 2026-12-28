import Lean
open Lean
/- mkK.lean OUTDIR: planted modules for the way with many threads (PT). KA is right: 2,000 theorems, the file holds the later ones first. All others are wrong in one place, and no two threads may be fooled by them -/
def thm (n : Name) (t v : Expr) : ConstantInfo := .thmInfo { name := n, levelParams := [], type := t, value := v, all := [n] }
def save (dir : String) (m : Name) (cs : Array ConstantInfo) (imps : Array Import := #[{ module := `Init }]) : IO Unit :=
  saveModuleData s!"{dir}/{m}.olean" m { isModule := false, imports := imps, constNames := cs.map (·.name), constants := cs, extraConstNames := #[], entries := #[] }
def FalseE := mkConst ``False
def TrueE := mkConst ``True
/-- `k i : True ∧ .. ` : each theorem uses the one before it: k (i+1) := (fun h => h) (k i) -/
def row (n : Nat) (pre : Name) (first : Expr) (ty : Expr) : Array ConstantInfo := Id.run do
  let mut a := #[]
  for i in [0:n] do
    let v := if i == 0 then first else mkApp (.lam `h ty (.bvar 0) .default) (mkConst (pre.num (i - 1)))
    a := a.push (thm (pre.num i) ty v)
  return a
unsafe def change (f : String) (g : ConstantInfo → ConstantInfo) (dir : String) (m : Name) : IO Unit := do
  let (d, _) ← readModuleData f
  let cs := d.constants.map g
  saveModuleData s!"{dir}/{m}.olean" m { d with constants := cs, constNames := cs.map (·.name) }
unsafe def main (a : List String) : IO Unit := do
  let d := a.head!
  let good := row 2000 `ka (mkConst ``True.intro) TrueE
  save d `KA good.reverse
  save d `KB good
  -- a circle of two, of itself, and of 2,000
  save d `KC1 #[thm `a FalseE (mkConst `b), thm `b FalseE (mkConst `a)]
  save d `KC2 #[thm `a FalseE (mkConst `a)]
  save d `KC3 (row 2000 `kc (mkConst ((`kc : Name).num 1999)) FalseE)
  save d `KC4 (good ++ row 2000 `kc (mkConst ((`kc : Name).num 1999)) FalseE)
  -- one wrong theorem among 2,000 right ones; and one that is right only when the wrong one is believed
  save d `KD1 (good.set! 1234 (thm ((`ka : Name).num 1234) FalseE (mkConst ((`ka : Name).num 1233))))
  save d `KD2 ((good.push (thm `w FalseE (mkConst ``True.intro))).push (thm `w2 FalseE (mkConst `w)))
  -- a name that is nowhere
  save d `KD3 (good.push (thm `u TrueE (mkConst `nowhere)))
  -- a theorem that names an unsafe constant of the module
  save d `KD4 (good ++ #[.defnInfo { name := `x, levelParams := [], type := FalseE, value := mkConst `x, hints := .abbrev, safety := .unsafe, all := [`x] }, thm `y FalseE (mkConst `x)])
  -- a definition and a theorem in a circle
  save d `KD5 (good ++ #[.defnInfo { name := `x, levelParams := [], type := FalseE, value := mkConst `y, hints := .abbrev, safety := .safe, all := [`x] }, thm `y FalseE (mkConst `x)])
  -- KL with one constant changed: a recursor that says too much, a constructor of another type, a type with a wrong number of parameters, a definition with another value, a constructor that no type has
  let f := s!"{d}/KL.olean"
  change f (fun c => match c with | .recInfo v => if v.name == `KE.rec then .recInfo { v with rules := v.rules.map fun r => { r with nfields := r.nfields + 1 } } else c | _ => c) d `KR1
  change f (fun c => match c with | .ctorInfo v => if v.name == `KE.s then .ctorInfo { v with type := .forallE `x (mkConst `KE) (mkConst `KE) .default } else c | _ => c) d `KR2
  change f (fun c => match c with | .inductInfo v => if v.name == `KT then .inductInfo { v with numParams := 0 } else c | _ => c) d `KR3
  change f (fun c => match c with | .defnInfo v => if v.name == `kcheck then .defnInfo { v with value := .lam `n (mkConst ``Nat) (mkConst ``Bool.false) .default } else c | _ => c) d `KR4
  change f (fun c => match c with | .thmInfo v => if v.name == `kc_comm then .thmInfo { v with value := mkConst `kadd_zero } else c | _ => c) d `KR5
  change f (fun c => match c with | .recInfo v => if v.name == `KEq.rec then .recInfo { v with k := false } else c | _ => c) d `KR6
  IO.println "written"
