import Lean
open Lean
/-! below.lean: lean --run below.lean MODULES FOLDERS OUT MOST
Lists every module at or below the modules named in MODULES (one a line), found in FOLDERS (a:b:c, the first one that has the file); library modules are left out. OUT.links gets one line a file: path TAB place below OUT. Stops above MOST files. -/
def libRoots : List String := ["Init","Std","Lean","Mathlib","Batteries","Aesop","Qq","ProofWidgets","ImportGraph","LeanSearchClient","Plausible","Lake"]
def isLib (n : Name) : Bool := libRoots.contains (n.getRoot.toString (escape := false))
def toPath (m : Name) : String := (m.toString (escape := false)).replace "." "/" ++ ".olean"
def findIt (roots : List String) (m : Name) : IO String := do
  for r in roots do
    let p := r ++ "/" ++ toPath m
    if ← System.FilePath.pathExists p then return p
  throw <| IO.userError s!"NO FILE {m}"
unsafe def main (a : List String) : IO UInt32 := do
  let light := ((← IO.FS.lines a[0]!).filter (· != "")).map (·.toName)
  let roots := a[1]!.splitOn ":"; let farm := a[2]!; let most := a[3]!.toNat!
  let mut imp : Std.HashMap Name (Array Name) := {}
  let o ← IO.FS.Handle.mk (farm ++ ".links") .write
  for l in light do
    let mut s : NameSet := {}; let mut st := #[l]
    while h : st.size > 0 do
      let m := st[st.size-1]; st := st.pop
      if s.contains m then continue
      if s.size ≥ most then IO.println s!"STOP {l}: more than {most}"; return 2
      s := s.insert m
      if !imp.contains m then
        let p ← findIt roots m
        let d := (← readModuleData p).1
        imp := imp.insert m ((d.imports.map (·.module)).filter (fun i => !isLib i))
        let q := farm ++ "/" ++ toPath m
        o.putStrLn (p ++ "\t" ++ q)
      for i in (imp[m]?).getD #[] do if !s.contains i then st := st.push i
    IO.println s!"{l}\t{s.size}\ttogether {imp.size}"; (← IO.getStdout).flush
  o.flush
  IO.println s!"BELOW_DONE {imp.size}"
  return 0
