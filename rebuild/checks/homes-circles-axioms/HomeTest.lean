import Lean
open Lean Std
/-!
# HomeTest.lean: three questions to a set of compiled modules

    lean --run HomeTest.lean LIBRARY LIST

LIBRARY: modules with commas between (for example Mathlib, or Init), loaded in the ordinary way with everything below them; they count as lying below every module. LIST: lines `module TAB path of its compiled file`, all modules that are to be looked at and everything below them that is not of the library.

1. HOMES. A kernel that checks a large proof in pieces is given the statements of other modules as borrowed. So somebody has to ask of every module: is every constant that it uses (in statements, proofs, definitions, data types, rules of recursors) declared in it, in the library or in a module that lies below it through the imports?  NO_HOME: nobody declares it.  HOME_NOT_BELOW: only modules that do not lie below declare it.
2. CIRCLES. Does a module lean on itself through its imports?  CIRCLE: the module gets no height (1 + the greatest height of its imports), so it lies on a circle or above one.  NO_FILE: an import that is neither in LIST nor in the library.
3. AXIOMS. DECLARES_AXIOM: every axiom that a file declares.  USES: a constant of the library that stands for a missing proof or for trust in compiled code (sorryAx, Lean.ofReduceBool, Lean.ofReduceNat, Lean.trustCompiler, Lean.ofReduceUInt64 or any other axiom of the library but propext, Classical.choice, Quot.sound).
Beside them, a constant that two modules declare: SAME, equal in everything; OTHER_PROOF, a theorem with the same levels and the same statement but another proof (Lean allows both when the modules are loaded together, and no other module can see the difference); neither is a finding. TWICE, different content otherwise (kind, levels, statement, value): a finding.

The program proves nothing. It reads the compiled files with Lean's own reader (`readModuleData`).
-/
def usedBy (c : ConstantInfo) : Array Name := c.type.getUsedConstants ++ (match c with
  | .defnInfo v => v.value.getUsedConstants
  | .thmInfo v => v.value.getUsedConstants
  | .opaqueInfo v => v.value.getUsedConstants
  | .inductInfo v => v.ctors.toArray ++ v.all.toArray
  | .ctorInfo v => #[v.induct]
  | .recInfo v => v.all.toArray ++ (v.rules.toArray.map fun r => #[r.ctor] ++ r.rhs.getUsedConstants).flatten
  | _ => #[])
def same (a b : ConstantInfo) : Bool := a.levelParams == b.levelParams && a.type == b.type && a.value? (allowOpaque := true) == b.value? (allowOpaque := true) && (match a, b with
  | .axiomInfo _, .axiomInfo _ | .defnInfo _, .defnInfo _ | .thmInfo _, .thmInfo _ | .opaqueInfo _, .opaqueInfo _ | .quotInfo _, .quotInfo _ => true
  | .inductInfo x, .inductInfo y => x.ctors == y.ctors && x.numParams == y.numParams && x.numIndices == y.numIndices
  | .ctorInfo x, .ctorInfo y => x.induct == y.induct && x.cidx == y.cidx && x.numParams == y.numParams && x.numFields == y.numFields
  | .recInfo x, .recInfo y => x.k == y.k && x.rules.map (fun r => (r.ctor, r.nfields)) == y.rules.map (fun r => (r.ctor, r.nfields)) && (x.rules.zip y.rules).all fun (r, s) => r.rhs == s.rhs
  | _, _ => false)
/-- two theorems that say the same, whatever their proofs are -/
def sameStatement (a b : ConstantInfo) : Bool := match a, b with
  | .thmInfo x, .thmInfo y => x.levelParams == y.levelParams && x.type == y.type
  | _, _ => false
structure OneFile where
  name : Name := .anonymous
  imports : Array Name := #[]
  consts : Array ConstantInfo := #[]
  uses : Array Name := #[]
  deriving Inhabited
def standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
unsafe def main (args : List String) : IO UInt32 := do
  let [lib, list] := args | IO.eprintln "HomeTest.lean LIBRARY LIST"; return 2
  initSearchPath (← findSysroot)
  let env ← importModules ((lib.splitOn ",").toArray.map fun m => { module := m.toName }) {}
  let libMod : NameSet := env.header.moduleNames.foldl (·.insert ·) {}
  let rows := (← IO.FS.lines list).filterMap fun l => match l.splitOn "\t" with | m :: p :: _ => some (m.toName, p) | _ => none
  let mut mods : Array OneFile := #[]
  for (m, p) in rows do
    let (d, _) ← readModuleData p
    let own : NameSet := d.constNames.foldl (·.insert ·) {}
    let mut u : NameSet := {}
    for c in d.constants do for x in usedBy c do unless own.contains x do u := u.insert x
    mods := mods.push { name := m, imports := d.imports.map (·.module), consts := d.constants, uses := u.toArray }
  let n := mods.size
  let ix : HashMap Name Nat := (Array.range n).foldl (fun h i => h.insert mods[i]!.name i) {}
  if ix.size != n then IO.eprintln "a module stands twice in LIST"; return 2
  let mut home : HashMap Name (Array Nat) := {}
  for i in [0:n] do for c in mods[i]!.consts do home := home.alter c.name fun o => some ((o.getD #[]).push i)
  let mut bad := 0
  let say (k : String) (m : Name) (x : String) : IO Unit := IO.println s!"{k}\t{m}\t{x}"
  -- 2: heights, from below
  let mut down : Array (Array Nat) := #[]
  for i in [0:n] do
    let mut a := #[]
    for x in mods[i]!.imports do match ix[x]? with
      | some j => a := a.push j
      | none => unless libMod.contains x do say "NO_FILE" mods[i]!.name s!"{x}"; bad := bad + 1
    down := down.push a
  let mut up : Array (Array Nat) := Array.replicate n #[]
  let mut open_ : Array Nat := down.map (·.size)
  for i in [0:n] do for j in down[i]! do up := up.modify j (·.push i)
  let mut ready := (Array.range n).filter fun i => open_[i]! == 0
  let mut done := 0
  while h : ready.size > 0 do
    let i := ready[ready.size - 1]
    ready := ready.pop; done := done + 1
    for j in up[i]! do
      open_ := open_.modify j (· - 1)
      if open_[j]! == 0 then ready := ready.push j
  for i in [0:n] do if open_[i]! > 0 then say "CIRCLE" mods[i]!.name ""; bad := bad + 1
  -- 1 and 3
  let mut stamp : Array Nat := Array.replicate n 0
  let mut nu := 0; let mut nl := 0; let mut nb := 0
  for i in [0:n] do
    let mut st := #[i]
    stamp := stamp.set! i (i + 1)
    while h : st.size > 0 do
      let j := st[st.size - 1]
      st := st.pop
      for k in down[j]! do if stamp[k]! != i + 1 then stamp := stamp.set! k (i + 1); st := st.push k
    for x in mods[i]!.uses do
      nu := nu + 1
      match env.find? x with
      | some c =>
        nl := nl + 1
        if c matches .axiomInfo _ then unless standard.contains x do say "USES" mods[i]!.name s!"{x}"; bad := bad + 1
      | none => match home[x]? with
        | none => say "NO_HOME" mods[i]!.name s!"{x}"; bad := bad + 1
        | some hs => if hs.any fun j => stamp[j]! == i + 1 then nb := nb + 1 else say "HOME_NOT_BELOW" mods[i]!.name s!"{x}\tdeclared by {mods[hs[0]!]!.name}"; bad := bad + 1
    for c in mods[i]!.consts do if c matches .axiomInfo _ then say "DECLARES_AXIOM" mods[i]!.name s!"{c.name}"; bad := bad + 1
  for (x, hs) in home.toArray.qsort (fun a b => a.1.lt b.1) do if hs.size > 1 then
    let get (j : Nat) := (mods[j]!.consts.find? fun c => c.name == x).get!
    for j in hs[1:] do
      let k := if same (get hs[0]!) (get j) then "SAME" else if sameStatement (get hs[0]!) (get j) then "OTHER_PROOF" else "TWICE"
      say k mods[j]!.name s!"{x}\talso in {mods[hs[0]!]!.name}"
      if k == "TWICE" then bad := bad + 1
  IO.println s!"modules {n}, constants {mods.foldl (fun s m => s + m.consts.size) 0}, names used {nu}: of the library {nl}, declared below {nb}; modules with a height {done}; FINDINGS {bad}"
  return if bad == 0 then 0 else 1
