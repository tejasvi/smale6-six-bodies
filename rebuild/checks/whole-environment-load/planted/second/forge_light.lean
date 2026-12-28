import Lean
open Lean
/-! forge_light.lean OUTDIR: planted files for the light form. All import Init.
FL.Bad 1 = 2 by Eq.refl 1 | FL.Sorry 1 = 2 by sorryAx | FL.Ax a declared axiom | FL.Cycle two theorems that prove each other | FL.RecNum a data type whose recursor says one minor premise more | FL.Hash as FL.Right, one bit of the number stored with a term changed | FL.BadB, FL.Use wrong uses of a closed refl : ALL REFUSED
FL.Left a false closed calculation: ACCEPTED in the light form with "left 1" and a sum (the limit of the form) | FL.Right honest, one calculation | FL.Taken the name of the equation is taken -/
unsafe def main (args : List String) : IO UInt32 := do
  let out := args.head!; initSearchPath (← findSysroot)
  let nat := mkConst ``Nat; let bool := mkConst ``Bool; let tt := mkConst ``Bool.true; let ff := mkConst ``Bool.false
  let lit (n : Nat) := mkRawNatLit n
  let eqN (a b : Expr) := mkApp3 (mkConst ``Eq [1]) nat a b
  let eqB (a b : Expr) := mkApp3 (mkConst ``Eq [1]) bool a b
  let reflN (a : Expr) := mkApp2 (mkConst ``Eq.refl [1]) nat a
  let reflB (a : Expr) := mkApp2 (mkConst ``Eq.refl [1]) bool a
  let beq (a b : Expr) := mkApp2 (mkConst ``Nat.beq) a b
  let thm (n : Name) (t v : Expr) : ConstantInfo := .thmInfo { name := n, levelParams := [], type := t, value := v, all := [n] }
  let wr (m : Name) (cs : Array ConstantInfo) : IO Unit := do
    let md : ModuleData := { isModule := false, imports := #[{ module := `Init }], constNames := cs.map (·.name), constants := cs, extraConstNames := #[], entries := #[] }
    saveModuleData (out ++ "/" ++ m.getString! ++ ".olean") m md
  wr `FL.Bad #[thm `FL.bad (eqN (lit 1) (lit 2)) (reflN (lit 1))]
  wr `FL.Sorry #[thm `FL.sorry1 (eqN (lit 1) (lit 2)) (mkApp2 (mkConst ``sorryAx [0]) (eqN (lit 1) (lit 2)) ff)]
  wr `FL.Ax #[.axiomInfo { name := `FL.ax, levelParams := [], type := eqN (lit 1) (lit 2), isUnsafe := false }]
  wr `FL.Cycle #[thm `FL.c1 (eqN (lit 1) (lit 2)) (mkConst `FL.c2), thm `FL.c2 (eqN (lit 1) (lit 2)) (mkConst `FL.c1)]
  wr `FL.BadB #[thm `FL.badb (.forallE `b bool (eqB (.bvar 0) ff) .default) (.lam `b bool (reflB (.bvar 0)) .default)]
  wr `FL.Left #[thm `FL.left (eqB (beq (lit 1) (lit 2)) tt) (reflB tt)]
  wr `FL.Use #[thm `FL.use (mkConst ``False) (mkApp4 (mkConst ``Eq.mp [0]) (mkConst ``True) (mkConst ``False) (reflB tt) (mkConst ``True.intro))]
  let right := #[thm `FL.r1 (eqN (lit 1) (lit 1)) (reflN (lit 1)), thm `FL.r2 (eqB (beq (lit 2) (lit 2)) tt) (reflB tt), thm `FL.r3 (eqN (lit 3) (lit 3)) (reflN (lit 3))]
  wr `FL.Right right
  wr `FL.Taken #[thm `FL.t1 (eqB (beq (lit 2) (lit 2)) tt) (reflB tt), thm ((`FL.t1).str "cut" |>.num 0) (eqN (lit 1) (lit 1)) (reflN (lit 1))]
  -- the recursor with one number more, out of the kernel's own block
  let env ← importModules #[{ module := `Init }] {}
  let e ← match env.toKernelEnv.addDeclCore 0 10000 (.inductDecl [] 0 [{ name := `FL.t, type := mkSort 1, ctors := [{ name := `FL.t.a, type := mkConst `FL.t }, { name := `FL.t.b, type := .forallE `x (mkConst `FL.t) (mkConst `FL.t) .default }] }] false) none with
    | .ok e => pure e
    | .error _ => throw (IO.userError "the kernel refuses the test type")
  let get (n : Name) : ConstantInfo := (e.find? n).get!
  wr `FL.RecNum ((#[`FL.t, `FL.t.a, `FL.t.b, `FL.t.rec].map get).map fun c => match c with | .recInfo r => .recInfo { r with numMinors := r.numMinors + 1 } | c => c)
  -- one bit of a stored number: the data word of the proof term of r1 in the file of FL.Right
  wr `FL.Hash right
  let f := out ++ "/Hash.olean"
  let b ← IO.FS.readBinFile f
  let w : UInt64 := (reflN (lit 3)).data
  let mut hit : Option Nat := none
  for i in [0:b.size / 8] do
    let mut x : UInt64 := 0
    for j in [0:8] do x := x ||| ((b.get! (8 * i + j)).toUInt64 <<< (8 * j).toUInt64)
    if x == w && hit.isNone then hit := some (8 * i)
  match hit with
  | some p => IO.FS.writeBinFile f (b.set! p (b.get! p ^^^ 1)); IO.println s!"FL.Hash: byte {p} changed"
  | none => throw (IO.userError "no stored number found")
  return 0
