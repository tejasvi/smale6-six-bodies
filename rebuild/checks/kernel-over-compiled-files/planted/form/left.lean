import Lean
open Lean
/- left.lean DIR: the statements that a LOGIC run left (CUTS folder), one a line, sorted into forms: COMPUTATION = closed `@Eq Bool l r`; else WITH VARIABLES, NO PROPOSITION is asked of the kernel elsewhere, OTHER -/
def form (t : Expr) : String :=
  if t.isForall then "WITH VARIABLES" else if t.isAppOfArity ``Eq 3 && t.appFn!.appFn!.appArg!.isConstOf ``Bool then "COMPUTATION" else "OTHER"
unsafe def main (a : List String) : IO Unit := do
  let es ← System.FilePath.readDir a.head!
  let mut fs : Array String := es.map fun e => s!"{e.path}"
  fs := fs.qsort fun (x y : String) => decide (x < y)
  for f in fs do
    let (d, _) ← readModuleData f
    let mut k := 0
    for c in d.constants do
      k := k + 1
      if k ≤ 3 then IO.println s!"{f.splitOn "/" |>.getLastD ""}\t{form c.type}\t{c.name} : {toString c.type |>.take 90}"
    if k > 3 then IO.println s!"{f.splitOn "/" |>.getLastD ""}\t... {k} statements in all"
