import Lean
open Lean
/-! cut_import_lists.lean: lean --run cut_import_lists.lean LIST      LIST: module TAB compiled file TAB import,import,.. TAB new file
Writes the compiled file again with everything in it (all constants with their values, all entries of all extensions, so also the stored axiom lists); only the IMPORT LIST is exchanged for the short one.
Lean does not check the proofs of an imported module again, so a text that only USES theorems of such a module needs of the files below it only those that declare the constants of their statements. What it does need and is not there is an error "unknown constant", never a wrong answer.
Then it reads the written file back and compares it with the first one: the same constants in the same order with equal types and values, the same extensions with the same number of entries, the same stored axiom lists. Last line CUT_DONE .. not equal 0. -/
unsafe def lists (d : ModuleData) : Std.HashMap Name (Array Name) := Id.run do
  let mut r : Std.HashMap Name (Array Name) := {}
  for (n, es) in d.entries do
    if (toString n).endsWith "exportedAxiomsExt" then
      for e in es do
        let y : Name × Array Name := unsafeCast e
        r := r.insert y.1 y.2
  return r
unsafe def main (a : List String) : IO UInt32 := do
  let mut bad := 0; let mut n := 0; let mut k := 0; let mut axs : Array Name := #[]
  for l in (← IO.FS.lines a.head!) do
    match l.splitOn "\t" with
    | [m, r, is, o] =>
      let (d, _) ← readModuleData r
      if let some p := (o : System.FilePath).parent then IO.FS.createDirAll p
      saveModuleData o m.toName { d with imports := ((is.splitOn ",").filter (· != "")).toArray.map fun i => ({ module := i.toName } : Import) }
      let (e, _) ← readModuleData o
      let mut ok := e.constNames == d.constNames && e.extraConstNames == d.extraConstNames && e.constants.size == d.constants.size && (e.entries.map fun p => (p.1, p.2.size)) == (d.entries.map fun p => (p.1, p.2.size))
      for c in d.constants, x in e.constants do
        let v := match c.value? (allowOpaque := true), x.value? (allowOpaque := true) with
          | some p, some q => p.hash == q.hash && p == q
          | none, none => true
          | _, _ => false
        if !(c.name == x.name && c.levelParams == x.levelParams && c.type == x.type && v) then ok := false
      let la := lists d; let lb := lists e
      for (c, y) in la.toList do
        if lb[c]? != some y then ok := false
        for z in y do if !axs.contains z then axs := axs.push z
      n := n + 1; k := k + d.constants.size
      if !ok then IO.println s!"{m}: NOT EQUAL"; bad := bad + 1
    | _ => if l != "" then IO.println s!"BAD LINE {l.take 80}"; bad := bad + 1
  IO.println s!"CUT_DONE modules {n} constants {k} not equal {bad}; axioms in the stored lists of these modules: {axs}"
  return (if bad = 0 then 0 else 1)
