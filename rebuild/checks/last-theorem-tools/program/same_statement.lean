import Lean
open Lean
/-! same_statement.lean: lean --run same_statement.lean LIST OUT      LIST: module TAB first compiled file TAB second compiled file
Is the second file good in the place of the first one? Reads both files, nothing else. Asked of each pair: every constant that both files have: same kind, same universe letters, same type; definitions, opaque constants and data types also the same value and the same data; theorems only the type (the proof may differ and is counted).
No constant of the kind axiom comes in; the stored axiom lists of the second file hold only propext, Classical.choice, Quot.sound; import lines that go are named and make the answer DIFFERENT, import lines that come are named.
Two terms are the same when they differ at most in the names of bound variables (Lean's own ==).
OUT, one line a pair: module, SAME or DIFFERENT, constants in the first, constants in the second, in both, theorems whose proof differs, constants that go (names), constants that come (names), import lines that go, import lines that come, what is different (names, at most 20).
A constant that goes is no fault of the pair, but no file above may name it: that is another question. -/
unsafe def axs (d : ModuleData) : Array Name := Id.run do
  let mut r : Array Name := #[]
  for (n, es) in d.entries do
    if (toString n).endsWith "exportedAxiomsExt" then
      for e in es do
        let y : Name × Array Name := unsafeCast e
        for a in y.2 do if !r.contains a then r := r.push a
  return r
def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem" | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"
def sameData : ConstantInfo → ConstantInfo → Bool
  | .axiomInfo a, .axiomInfo b => a.isUnsafe == b.isUnsafe
  | .defnInfo a, .defnInfo b => a.value == b.value && a.hints == b.hints && a.safety == b.safety && a.all == b.all
  | .thmInfo _, .thmInfo _ => true
  | .opaqueInfo a, .opaqueInfo b => a.value == b.value && a.isUnsafe == b.isUnsafe && a.all == b.all
  | .quotInfo a, .quotInfo b => (match a.kind, b.kind with | .type, .type => true | .ctor, .ctor => true | .lift, .lift => true | .ind, .ind => true | _, _ => false)
  | .inductInfo a, .inductInfo b => a.numParams == b.numParams && a.numIndices == b.numIndices && a.all == b.all && a.ctors == b.ctors && a.numNested == b.numNested && a.isRec == b.isRec && a.isUnsafe == b.isUnsafe && a.isReflexive == b.isReflexive
  | .ctorInfo a, .ctorInfo b => a.induct == b.induct && a.cidx == b.cidx && a.numParams == b.numParams && a.numFields == b.numFields && a.isUnsafe == b.isUnsafe
  | .recInfo a, .recInfo b => a.all == b.all && a.numParams == b.numParams && a.numIndices == b.numIndices && a.numMotives == b.numMotives && a.numMinors == b.numMinors && a.k == b.k && a.isUnsafe == b.isUnsafe && a.rules.length == b.rules.length && (a.rules.zip b.rules).all fun (x, y) => x.ctor == y.ctor && x.nfields == y.nfields && x.rhs == y.rhs
  | _, _ => false
unsafe def main (a : List String) : IO UInt32 := do
  let ls := (← IO.FS.lines a[0]!).filter (· != "")
  let h ← IO.FS.Handle.mk a[1]! .write
  let mut bad := 0; let mut n := 0; let mut nc := 0; let mut np := 0
  for l in ls do
    let f := l.splitOn "\t"
    if f.length != 3 then IO.println s!"STOP line {l.take 200}"; return 2
    let (d, r1) ← readModuleData f[1]!; let (e, r2) ← readModuleData f[2]!
    let mut old : Std.HashMap Name ConstantInfo := {}
    for c in d.constants do old := old.insert c.name c
    let mut new : Std.HashMap Name ConstantInfo := {}
    for c in e.constants do new := new.insert c.name c
    let mut why : Array String := #[]; let mut both := 0; let mut proofs := 0
    if old.size != d.constants.size then why := why.push "a name twice in the first file"
    if new.size != e.constants.size then why := why.push "a name twice in the second file"
    if d.isModule != e.isModule then why := why.push "module system flag"
    -- Lean's import enters constants[i] under constNames[i], not under constants[i].name
    if d.constNames != d.constants.map (·.name) then why := why.push "constNames and constants do not fit in the first file"
    if e.constNames != e.constants.map (·.name) then why := why.push "constNames and constants do not fit in the second file"
    let mut go : Array String := #[]; let mut come : Array String := #[]
    for c in d.constants do
      match new[c.name]? with
      | none => go := go.push (toString c.name)
      | some x =>
        both := both + 1
        if kind c != kind x then why := why.push s!"kind {c.name}"
        else if c.levelParams != x.levelParams then why := why.push s!"universes {c.name}"
        else if !(c.type == x.type) then why := why.push s!"type {c.name}"
        else if !(sameData c x) then why := why.push s!"value {c.name}"
        else if let (.thmInfo p, .thmInfo q) := (c, x) then if !(p.value == q.value) then proofs := proofs + 1
    for c in e.constants do
      if !old.contains c.name then
        come := come.push s!"{kind c}:{c.name}"
        if kind c == "axiom" then why := why.push s!"axiom {c.name}"
    let il := fun (x : ModuleData) => x.imports.map fun i => s!"{i.module}{if i.importAll then " all" else ""}{if i.isExported then "" else " private"}{if i.isMeta then " meta" else ""}"
    let i1 := il d; let i2 := il e
    let ig := i1.filter (!i2.contains ·); let ic := i2.filter (!i1.contains ·)
    if ig.size > 0 then why := why.push s!"{ig.size} import lines go"
    for z in axs e do if !([`propext, `Classical.choice, `Quot.sound].contains z) then why := why.push s!"axiom list names {z}"
    let v := if why.isEmpty then "SAME" else "DIFFERENT"
    if !why.isEmpty then bad := bad + 1
    n := n + 1; nc := nc + both; np := np + proofs
    let j := fun (x : Array String) => String.intercalate "," x.toList
    h.putStrLn (String.intercalate "\t" [f[0]!, v, toString d.constants.size, toString e.constants.size, toString both, toString proofs, j go, j come, j ig, j ic, j (why.extract 0 20)])
    r1.free; r2.free
  h.flush
  IO.println s!"SAME_STATEMENT pairs {n} constants in both {nc} proofs that differ {np} pairs DIFFERENT {bad}"
  return (if bad == 0 then 0 else 1)
