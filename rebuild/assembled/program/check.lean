import Lean.CoreM
open Lean
/-! check.lean: compares an assembled file with its parts, declaration by declaration.  It shares nothing with assemble.lean but the reading of a compiled file.

usage:  lean --run check.lean FILE.olean PARTS LIST HELD

  FILE     the assembled file, as assemble.lean wrote it or in the form in which the files of the proof are kept
  PARTS    a folder with the compiled parts, each at the path of its module name; several folders: separated by ':'
  LIST     the names of the parts, one a line
  HELD     lines  part TAB assembled file : parts of other assembled files that an import of a part may name (an empty file, if there is none)

It says SAME, and ends with code 0, only when
  - every declaration of every part stands in the file, with the same name, universe names, statement, value or proof (term by term, the names of bound variables too), kind, and the same marks for unfolding and safety;
    a theorem that several parts hold under the same name has the same statement in all of them, and the file holds the proof of one of them;
  - the file holds no other declaration, and none twice;
  - every import of a part is a part, or an import of the file, or is held by an assembled file that the file imports. -/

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

def same (a b : ConstantInfo) : Bool :=
  a.name == b.name && a.levelParams == b.levelParams && a.type.equal b.type && match a, b with
  | .defnInfo x, .defnInfo y => x.value.equal y.value && x.hints == y.hints && x.safety == y.safety && x.all == y.all
  | .thmInfo x, .thmInfo y => x.value.equal y.value && x.all == y.all
  | .opaqueInfo x, .opaqueInfo y => x.value.equal y.value && x.isUnsafe == y.isUnsafe && x.all == y.all
  | .axiomInfo x, .axiomInfo y => x.isUnsafe == y.isUnsafe
  | _, _ => false

unsafe def main (args : List String) : IO UInt32 := do
  let [file, parts, list, held] := args | throw <| IO.userError "usage: lean --run check.lean FILE.olean PARTS LIST HELD"
  let lines (f : String) : IO (Array String) := return ((← IO.FS.lines f).map (·.trimAscii.toString)).filter (· ≠ "")
  let (d, _) ← readModuleData file
  let roots := (parts.splitOn ":").map System.FilePath.mk
  let ms := (← lines list).map String.toName
  let inSet : Std.HashSet Name := ms.foldl (fun s m => s.insert m) {}
  let imps : Std.HashSet Name := d.imports.foldl (fun s i => s.insert i.module) {}
  let mut ext : Std.HashMap Name Name := {}
  for l in (← lines held) do
    match l.splitOn "\t" with
    | [x, y] => ext := ext.insert x.toName y.toName
    | _ => throw <| IO.userError s!"a line of HELD: {l}"
  if d.constNames.size != d.constants.size then throw <| IO.userError "names and declarations of the file differ in number"
  let mut tab : Std.HashMap Name ConstantInfo := {}
  for n in d.constNames, c in d.constants do
    if n != c.name then throw <| IO.userError s!"the list of names does not fit: {n}"
    if tab.contains n then throw <| IO.userError s!"{n} stands twice in the file"
    tab := tab.insert n c
  let mut n := 0
  let mut dup := 0
  let mut bad := 0
  let mut seen : Std.HashSet Name := {}
  let mut done : Std.HashSet Name := {}
  for m in ms do
    if done.contains m then throw <| IO.userError s!"{m} stands twice in the list"
    done := done.insert m
    let ps ← loadParts (← findPart roots m)
    let some (first, _) := ps[0]? | throw <| IO.userError s!"no data in {m}"
    let some (last, _) := ps.back? | throw <| IO.userError s!"no data in {m}"
    for i in first.imports do
      if !inSet.contains i.module && !imps.contains i.module && !(match ext[i.module]? with | some x => imps.contains x | none => false) then
        bad := bad + 1
        if bad < 10 then IO.println s!"IMPORT MISSING: {i.module}, needed by {m}"
    for c in last.constants do
      n := n + 1
      match tab[c.name]? with
      | some x =>
        let again := seen.contains c.name
        if again then dup := dup + 1 else seen := seen.insert c.name
        let ok := same c x || (match c, x with
          | .thmInfo y, .thmInfo z => again && y.type.equal z.type && y.levelParams == z.levelParams && y.all == z.all   -- an earlier part gave the proof
          | _, _ => false)
        if !ok then
          bad := bad + 1
          if bad < 10 then IO.println s!"DIFFERENT: {c.name} of {m}"
      | none =>
        bad := bad + 1
        if bad < 10 then IO.println s!"MISSING: {c.name} of {m}"
  if seen.size != d.constants.size then
    bad := bad + 1
    IO.println s!"the parts have {seen.size} different names, the file {d.constants.size}"
  IO.println s!"{ms.size} parts, {n} declarations, {dup} theorems held by several parts, {bad} faults: {if bad == 0 then "SAME" else "NOT THE SAME"}"
  return (if bad == 0 then 0 else 1)
