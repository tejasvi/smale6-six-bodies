import Lean
open Lean
/-! PlantedHomes.lean: writes the planted modules for HomeTest.lean straight as compiled files. `lean --run PlantedHomes.lean DIR` -/
def N : Expr := .const ``Nat []
def eq (a b : Expr) : Expr := mkApp3 (.const ``Eq [1]) N a b
def refl (a : Expr) : Expr := mkApp2 (.const ``Eq.refl [1]) N a
def num (k : Nat) : Expr := mkRawNatLit k
def thm (n : Name) (t v : Expr) : ConstantInfo := .thmInfo { name := n, levelParams := [], type := t, value := v }
def dfn (n : Name) (k : Nat) : ConstantInfo := .defnInfo { name := n, levelParams := [], type := N, value := num k, hints := .abbrev, safety := .safe }
unsafe def main (args : List String) : IO Unit := do
  let dir := args.headD "."
  IO.FS.createDirAll dir
  let mut list := ""
  for (m, im, cs) in [
    (`HB, #[], #[dfn `hb 7]),
    (`HRight, #[`HB], #[thm `right (eq (.const `hb []) (num 7)) (refl (num 7))]),
    (`HNobody, #[`HB], #[thm `uses.nobody (eq (num 1) (num 1)) (.const `nobody.declares [])]),
    (`HNotBelow, #[], #[thm `not.below (eq (.const `hb []) (num 7)) (refl (num 7))]),
    (`HCircA, #[`HCircB], #[thm `circ.a (.const ``True []) (.const ``True.intro [])]),
    (`HCircB, #[`HCircA], #[thm `circ.b (.const ``True []) (.const ``True.intro [])]),
    (`HAbove, #[`HCircA], #[thm `above (.const ``True []) (.const ``True.intro [])]),
    (`HAxiom, #[], #[.axiomInfo { name := `ha, levelParams := [], type := .const ``False [], isUnsafe := false }]),
    (`HSorry, #[], #[thm `hs (.const ``False []) (mkApp2 (.const ``sorryAx [0]) (.const ``False []) (.const ``Bool.false []))]),
    (`HTwice1, #[], #[dfn `two 1]), (`HTwice2, #[], #[dfn `two 2]), (`HSame1, #[], #[dfn `st 5]), (`HSame2, #[], #[dfn `st 5]),
    (`HProof1, #[], #[thm `two.proofs (eq (num 3) (num 3)) (refl (num 3))]), (`HProof2, #[], #[thm `two.proofs (eq (num 3) (num 3)) (mkApp4 (.const ``Eq.symm [1]) N (num 3) (num 3) (refl (num 3)))]),
    (`HState1, #[], #[thm `two.statements (eq (num 3) (num 3)) (refl (num 3))]), (`HState2, #[], #[thm `two.statements (eq (num 4) (num 4)) (refl (num 4))]),
    (`HNoFile, #[`Missing.Module], #[dfn `nf 0]) ] do
    let cs : Array ConstantInfo := cs
    saveModuleData s!"{dir}/{m}.olean" m { isModule := false, imports := (#[`Init] ++ im).map fun x => { module := x }, constNames := cs.map (·.name), constants := cs, extraConstNames := #[], entries := #[] }
    list := list ++ s!"{m}\t{dir}/{m}.olean\n"
  IO.FS.writeFile s!"{dir}/list.tsv" list
