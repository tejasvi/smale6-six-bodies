import Lean
/-! forge_one_fault.lean TEMPLATE LVG OUTDIR : ten small modules of their own names (NL1P*), each with one fault or none, to stand in the second pass of the one environment beside the real ones. The kernel is not asked here. -/
open Lean
def nat := mkConst ``Nat
def eqN (a b : Expr) : Expr := mkApp3 (mkConst ``Eq [.succ .zero]) nat a b
def L (n : Nat) := mkRawNatLit n
def rflN (a : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [.succ .zero]) nat a
def tt := mkConst ``Bool.true
def eqB (a b : Expr) : Expr := mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Bool) a b
def rflB (b : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) b
def beq (a b : Nat) : Expr := mkApp2 (mkConst ``Nat.beq) (L a) (L b)
def thm (n : Name) (t v : Expr) : ConstantInfo := .thmInfo { name := n, levelParams := [], type := t, value := v, all := [n] }
unsafe def main (a : List String) : IO Unit := do
  let [f, g, out] := a | throw <| IO.userError "TEMPLATE LVG OUTDIR"
  let (d, _) ← readModuleData f
  let (lvg, _) ← readModuleData g
  let wr := fun (m : String) (cs : Array ConstantInfo) (what : String) => do
    saveModuleData s!"{out}/{m}.olean" m.toName { d with constants := cs, constNames := cs.map (·.name), entries := #[], extraConstNames := #[] }
    IO.println s!"{m}\t{cs.size}\t{what}"
  let F := eqN (L 0) (L 1)
  let q := fun (m s : String) => Name.str (.str .anonymous m) s
  wr "NL1PGood" #[thm (q "NL1PGood" "a") (eqN (L 0) (L 0)) (rflN (L 0)), thm (q "NL1PGood" "b") (eqB (beq 2 2) tt) (rflB tt)] "GOOD: one theorem and one true calculation"
  wr "NL1PFalse" #[thm (q "NL1PFalse" "a") (.forallE `n nat (eqN (.bvar 0) (mkApp (mkConst ``Nat.succ) (.bvar 0))) .default) (.lam `n nat (rflN (.bvar 0)) .default)] "MUST BE REFUSED: for all n: n = n + 1 by reflexivity"
  wr "NL1PCalc" #[thm (q "NL1PCalc" "a") (eqB (beq 2 3) tt) (rflB tt)] "MUST SHOW IN NUMBER AND SUM: a false calculation, Nat.beq 2 3 = true: it stands as stated, left 1, with a sum of its own"
  wr "NL1PGap" #[thm (q "NL1PGap" "a") F (mkApp2 (mkConst ``sorryAx [.zero]) F tt)] "MUST NAME sorryAx: a theorem of 0 = 1 by sorryAx"
  wr "NL1PAx" #[.axiomInfo { name := q "NL1PAx" "x", levelParams := [], type := F, isUnsafe := false }, thm (q "NL1PAx" "a") F (mkConst (q "NL1PAx" "x"))] "MUST NAME THE AXIOM: it declares 0 = 1 and uses it"
  wr "NL1PRing" #[thm (q "NL1PRing" "a") F (mkConst (q "NL1PRing" "b")), thm (q "NL1PRing" "b") F (mkConst (q "NL1PRing" "a"))] "MUST BE REFUSED: two theorems of 0 = 1 that prove each other"
  let env ← importModules #[{module := `Init.Prelude}] {}
  let mk := fun (m : String) => do
    let I := q m "I"
    let .ok e := env.addDeclCore 0 0 (.inductDecl [] 0 [{ name := I, type := mkSort (.succ .zero), ctors := [{ name := .str I "mk", type := mkConst I }] }] false) none | throw <| IO.userError "refused"
    let some i := e.find? I | throw <| IO.userError "I"
    let some c := e.find? (.str I "mk") | throw <| IO.userError "mk"
    let some r := e.find? (.str I "rec") | throw <| IO.userError "rec"
    return (i, c, r)
  let (i, c, r) ← mk "NL1PType"
  wr "NL1PType" #[i, c, r] "GOOD: a data type with its constructor and recursor"
  let (i, c, r) ← mk "NL1PRec"
  let .recInfo vr := r | throw <| IO.userError "kind"
  wr "NL1PRec" #[i, c, .recInfo { vr with numParams := 1 }] "MUST BE REFUSED: the recursor says 1 parameter in the place of 0"
  let some x := lvg.constants.find? (fun c => match c with | .thmInfo _ => true | _ => false) | throw <| IO.userError "no theorem in LvG"
  wr "NL1PFar" #[thm (q "NL1PFar" "a") (match x with | .thmInfo v => v.type | _ => F) (mkConst x.name)] s!"MUST BE REFUSED: it uses {x.name} of the module LvG and does not import it (LvG stands in the same environment)"
