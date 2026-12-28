/- forge_types.lean OUTDIR : forged module files for the test of the comparison of the data of inductive types. A module FI.Base with a recursive type, a type with an index, a reflexive one and a nested one is made in memory by Lean's own kernel (addDecl), written as FI.Right with the kernel's own constants, and then with ONE number changed each time: FI.Rec (isRec false), FI.Idx (numIndices + 1), FI.Par (numParams + 1), FI.Refl (isReflexive false), FI.Nest (numNested 0), FI.All (all without the type), FI.Ctor (ctors in the other order), FI.Quot (a theorem-like constant `FI.no : False` marked as a constant of Quot) -/
import Lean
open Lean
def mkMod (env : Environment) (names : Array Name) (f : ConstantInfo → ConstantInfo) (extra : Array ConstantInfo := #[]) : ModuleData :=
  let cs := (names.map fun n => f (env.find? n).get!) ++ extra
  { isModule := false, imports := #[{ module := `Init }], constNames := cs.map (·.name), constants := cs, extraConstNames := #[], entries := #[] }
unsafe def main (args : List String) : IO UInt32 := do
  let out := args.head!; initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Init }] {}
  let nat := mkConst ``Nat; let ty := mkSort 1
  let T (n : Name) := mkConst n
  let mut e := env.toKernelEnv
  let add (e : Kernel.Environment) (d : Declaration) : IO Kernel.Environment := match e.addDeclCore 0 10000 d none with
    | .ok e => pure e
    | .error _ => throw (IO.userError "the kernel refuses the test type")
  -- FI.t : recursive, two constructors
  e ← add e (.inductDecl [] 0 [{ name := `FI.t, type := ty, ctors := [{ name := `FI.t.a, type := T `FI.t }, { name := `FI.t.b, type := .forallE `x (T `FI.t) (T `FI.t) .default }] }] false)
  -- FI.i : an index
  e ← add e (.inductDecl [] 0 [{ name := `FI.i, type := .forallE `n nat ty .default, ctors := [{ name := `FI.i.z, type := .app (T `FI.i) (mkNatLit 0) }] }] false)
  -- FI.r : reflexive
  e ← add e (.inductDecl [] 0 [{ name := `FI.r, type := ty, ctors := [{ name := `FI.r.o, type := T `FI.r }, { name := `FI.r.s, type := .forallE `f (.forallE `n nat (T `FI.r) .default) (T `FI.r) .default }] }] false)
  -- FI.n : nested in List
  e ← add e (.inductDecl [] 0 [{ name := `FI.n, type := ty, ctors := [{ name := `FI.n.mk, type := .forallE `l (.app (.const ``List [.zero]) (T `FI.n)) (T `FI.n) .default }] }] false)
  -- FI.p : a parameter
  e ← add e (.inductDecl [] 1 [{ name := `FI.p, type := .forallE `A ty ty .default, ctors := [{ name := `FI.p.mk, type := .forallE `A ty (.forallE `x (.bvar 0) (.app (T `FI.p) (.bvar 1)) .default) .default }] }] false)
  let ke := e
  let names := #[`FI.t, `FI.t.a, `FI.t.b, `FI.t.rec, `FI.i, `FI.i.z, `FI.i.rec, `FI.r, `FI.r.o, `FI.r.s, `FI.r.rec, `FI.n, `FI.n.mk, `FI.n.rec, `FI.n.rec_1, `FI.p, `FI.p.mk, `FI.p.rec]
  let get (n : Name) : ConstantInfo := (ke.find? n).get!
  let base := names.map get
  let wr (m : Name) (cs : Array ConstantInfo) : IO Unit := do
    let md : ModuleData := { isModule := false, imports := #[{ module := `Init }], constNames := cs.map (·.name), constants := cs, extraConstNames := #[], entries := #[] }
    saveModuleData (out ++ "/" ++ m.getString! ++ ".olean") m md
  let ch (t : Name) (f : InductiveVal → InductiveVal) : Array ConstantInfo := base.map fun c => match c with | .inductInfo a => if a.name == t then .inductInfo (f a) else c | _ => c
  wr `FI.Right base
  wr `FI.Rec (ch `FI.t fun a => { a with isRec := false })
  wr `FI.Idx (ch `FI.i fun a => { a with numIndices := a.numIndices + 1 })
  wr `FI.Par (ch `FI.p fun a => { a with numParams := a.numParams + 1 })
  wr `FI.Refl (ch `FI.r fun a => { a with isReflexive := false })
  wr `FI.Nest (ch `FI.n fun a => { a with numNested := 0 })
  wr `FI.All (ch `FI.t fun a => { a with all := [] })
  wr `FI.Ctor (ch `FI.t fun a => { a with ctors := a.ctors.reverse })
  wr `FI.Quot (base.push (.quotInfo { name := `FI.no, levelParams := [], type := mkConst ``False, kind := .type }))
  for n in [`FI.t, `FI.i, `FI.r, `FI.n, `FI.p] do
    if let .inductInfo a := get n then IO.println s!"{n}: params {a.numParams} indices {a.numIndices} nested {a.numNested} rec {a.isRec} reflexive {a.isReflexive} all {a.all} ctors {a.ctors}"
  return 0
