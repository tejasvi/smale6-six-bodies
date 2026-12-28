import Lean
open Lean
/- imports.lean: lean --run imports.lean FILELIST prints for each compiled file (one path a line): file TAB imports with commas TAB number of constants -/
def main (a : List String) : IO Unit := do
  for f in (← IO.FS.lines a.head!) do
    let (d, _) ← readModuleData f
    IO.println s!"{f}\t{String.intercalate "," (d.imports.toList.map fun i => i.module.toString)}\t{d.constants.size}"
