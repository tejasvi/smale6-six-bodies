import Lean
/-! SameTheorems.lean: two compiled files with the same module name, the published one and one that was made anew.
For every theorem name given: both files have it, with the same universe parameters and the same statement; a definition of the file itself that the statement names is compared by its type and its value, and so on downwards.
Usage:  lean --run SameTheorems.lean OURS.olean NEW.olean NAME ..      one line a name: SAME or DIFFERENT with the place, last line the count -/
open Lean

abbrev Tab := Std.HashMap Name ConstantInfo

def load (f : System.FilePath) : IO Tab := do
  let (d, _) ← readModuleData f
  let mut m : Tab := {}
  for i in [0:d.constNames.size] do
    m := m.insert d.constNames[i]! d.constants[i]!
  return m

/-- the constants that an expression names -/
def names (e : Expr) : Array Name := e.getUsedConstants

partial def check (A B : Tab) (todo : List Name) (seen : NameSet) : Except String Unit := do
  match todo with
  | [] => pure ()
  | n :: rest =>
    if seen.contains n then check A B rest seen else
    match A[n]?, B[n]? with
    | none, none => check A B rest (seen.insert n)            -- a constant of a file below: the same name is the same constant
    | some a, some b =>
      unless a.levelParams == b.levelParams do throw s!"universe parameters of {n}"
      unless a.type == b.type do throw s!"statement or type of {n}"
      let mut next := (names a.type).toList
      match a, b with
      | .defnInfo x, .defnInfo y =>
        unless x.value == y.value do throw s!"value of {n}"
        next := next ++ (names x.value).toList
      | .thmInfo _, .thmInfo _ => pure ()
      | _, _ => throw s!"kind of {n}"
      check A B (next ++ rest) (seen.insert n)
    | _, _ => throw s!"{n} stands in one of the files only"

def main (args : List String) : IO UInt32 := do
  match args with
  | f :: g :: ns =>
    let A ← load f; let B ← load g
    let mut bad := 0
    for s in ns do
      let n := s.toName
      match A[n]?, B[n]? with
      | some _, some _ =>
        match check A B [n] {} with
        | .ok _ => IO.println s!"SAME\t{s}"
        | .error e => bad := bad + 1; IO.println s!"DIFFERENT\t{s}\t{e}"
      | _, _ => bad := bad + 1; IO.println s!"DIFFERENT\t{s}\tnot in both files"
    IO.println s!"theorems {ns.length}, the same {ns.length - bad}"
    return if bad == 0 then 0 else 1
  | _ => IO.eprintln "SameTheorems.lean OURS.olean NEW.olean NAME .."; return 2
