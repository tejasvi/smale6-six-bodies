import Lean.CoreM
/-! assemble.lean: many small compiled files (the PARTS) become ONE compiled file with exactly the same declarations.

usage:  lean --run assemble.lean PARTS LIST IMPORTS NAME OUT.olean LOG

  PARTS    a folder with the compiled parts, each at the path of its module name (A.B.c at A/B/c.olean); several folders: separated by ':'
  LIST     the parts, one module name a line, in the order in which their declarations are written
  IMPORTS  the imports of the new file, one module name a line, in their order
  NAME     the name under which Lean stores the file (it decides the address at which the file is mapped, so it is part of its bytes)
  OUT      the new compiled file
  LOG      one line a part: name, number of declarations

What the new file holds: every declaration of every part, unchanged and under its own name.  A theorem that several parts hold under the same name with the same statement (Lean writes the
equation lemmas of a library definition into any file that needs them, and its import allows this) is written once; anything else that stands in two parts stops the program.
Of the entries that Lean stores beside the declarations only the lists of the axioms used are kept, merged and sorted as Lean sorts them, so that #print axioms above the new file
reads them as before.  An import of a part is either another part, or an import of the new file, or a file that an import of the new file holds (then the table of all parts says which one).

The program checks nothing with the kernel.  Whoever wants to know that the new file is right asks the kernel for the new file itself, and check.lean for the comparison with the parts. -/
open Lean

unsafe def loadParts (mFile : System.FilePath) : IO (Array (ModuleData × CompactedRegion)) := do
  let mut fnames := #[mFile]
  let sFile := OLeanLevel.server.adjustFileName mFile
  if (← sFile.pathExists) then
    fnames := fnames.push sFile
    let pFile := OLeanLevel.private.adjustFileName mFile
    if (← pFile.pathExists) then
      fnames := fnames.push pFile
  readModuleDataParts fnames

def findPart (roots : List System.FilePath) (m : Name) : IO System.FilePath := do
  for r in roots do
    let f := modToFilePath r m "olean"
    if (← f.pathExists) then return f
  throw <| IO.userError s!"the compiled part {m} is in none of the folders"

unsafe def main (args : List String) : IO UInt32 := do
  let [parts, list, imports, name, out, log] := args
    | throw <| IO.userError "usage: lean --run assemble.lean PARTS LIST IMPORTS NAME OUT.olean LOG"
  let lines (f : String) : IO (Array String) := return ((← IO.FS.lines f).map (·.trimAscii.toString)).filter (· ≠ "")
  let roots := (parts.splitOn ":").map System.FilePath.mk
  let ms := (← lines list).map String.toName
  let want := (← lines imports).map String.toName
  if ms.isEmpty then throw <| IO.userError "no parts"
  let hO ← IO.FS.Handle.mk log .write
  let mut tab : Std.HashMap Name ConstantInfo := {}
  let mut cn : Array Name := #[]
  let mut cs : Array ConstantInfo := #[]
  let mut extra : Array Name := #[]
  let mut flags : Std.HashMap Name Import := {}
  let mut axName : Option Name := none
  let mut axs : Array (Name × Array Name) := #[]
  let mut dup := 0
  let mut seen : Std.HashSet Name := {}
  let mut anyImport : Option Import := none
  for m in ms do
    if seen.contains m then throw <| IO.userError s!"{m} stands twice in the list"
    seen := seen.insert m
    let ps ← loadParts (← findPart roots m)
    let some (first, _) := ps[0]? | throw <| IO.userError s!"no data in {m}"
    let some (last, _) := ps.back? | throw <| IO.userError s!"no data in {m}"
    if first.isModule then throw <| IO.userError s!"{m} belongs to the module system: not handled"
    if last.constNames.size != last.constants.size then throw <| IO.userError s!"names and declarations of {m} differ in number"
    for i in first.imports do
      if anyImport.isNone then anyImport := some i
      flags := flags.alter i.module fun
        | some j => some { j with importAll := j.importAll || i.importAll, isExported := j.isExported || i.isExported }
        | none => some i
    for n in last.constNames, c in last.constants do
      if n != c.name then throw <| IO.userError s!"the list of names of {m} does not fit its declarations: {n} / {c.name}"
      match tab[n]? with
      | none =>
        tab := tab.insert n c
        cn := cn.push n
        cs := cs.push c
      | some p =>
        match p, c with
        | .thmInfo x, .thmInfo y =>
          if x.type == y.type && x.levelParams == y.levelParams && x.all == y.all then dup := dup + 1
          else throw <| IO.userError s!"theorem {n} of {m} exists twice with different statements"
        | _, _ => throw <| IO.userError s!"{n} of {m} exists twice"
    extra := extra ++ first.extraConstNames
    for (e, xs) in last.entries do
      if (match e.components.getLast? with | some c => c == `exportedAxiomsExt | none => false) then
        axName := some e
        axs := axs ++ (xs.map fun x => (unsafeCast x : Name × Array Name))
    hO.putStrLn s!"{m}\t{last.constants.size}"
  -- the imports: the names of the list; the two marks of an import are those that the parts give it, or, when it stands for parts that another assembled file holds, those of an ordinary import
  let some any := anyImport | throw <| IO.userError "no part has an import"
  let imps := want.map fun w => match flags[w]? with
    | some i => i
    | none => { any with module := w }
  let sorted := axs.qsort fun a b => Name.quickLt a.1 b.1
  let mut axs' : Array (Name × Array Name) := #[]
  for x in sorted do
    match axs'.back? with
    | some y => if y.1 != x.1 then axs' := axs'.push x
    | none => axs' := axs'.push x
  let ents : Array (Name × Array EnvExtensionEntry) := match axName with
    | some e => #[(e, axs'.map fun x => unsafeCast x)]
    | none => #[]
  let data : ModuleData := { isModule := false, imports := imps, constNames := cn, constants := cs, extraConstNames := extra, entries := ents }
  let o : System.FilePath := out
  if let some p := o.parent then IO.FS.createDirAll p
  let tmp : System.FilePath := o.toString ++ ".part"
  saveModuleData tmp name.toName data
  IO.FS.rename tmp o
  IO.println s!"{name}: {ms.size} parts, {cs.size} declarations, {dup} theorems held by several parts, {imps.size} imports"
  return 0
