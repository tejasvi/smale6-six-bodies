import Lean
open Lean
/-! imports.lean FILE.olean ..: the direct imports of module files, number TAB name -/
unsafe def main (a : List String) : IO Unit := do
  for f in a do
    let (d, _) ← readModuleData f
    let mut i := 0
    for x in d.imports do i := i + 1; IO.println s!"{i}\t{x.module}"
