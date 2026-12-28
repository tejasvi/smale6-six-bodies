import Lean

/-!
# The two sums of a compiled Lean file, the second program

    lean --run ContentSums.lean FILE.olean [FILE.olean ..]
    lean --run ContentSums.lean --list LIST          LIST: one line a file, NAME <TAB> PATH

It prints one line a file: the file (or NAME), the sum CONTENT, the sum STATEMENTS. The file is read by Lean's own reader (`Lean.readModuleData`); how the sums are made stands
in `SPEC.md`. It shares no line with the C++ program beside it, which is some hundred times faster; the two have to agree.
-/

open Lean

namespace ContentSums

/-! ## SHA-256 -/

def roundConstants : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

def rotr (x : UInt32) (k : UInt32) : UInt32 := (x >>> k) ||| (x <<< (32 - k))

structure State where
  a : UInt32 := 0x6a09e667
  b : UInt32 := 0xbb67ae85
  c : UInt32 := 0x3c6ef372
  d : UInt32 := 0xa54ff53a
  e : UInt32 := 0x510e527f
  f : UInt32 := 0x9b05688c
  g : UInt32 := 0x1f83d9ab
  h : UInt32 := 0x5be0cd19

def block (s : State) (m : ByteArray) (at_ : Nat) : State := Id.run do
  let mut w : Array UInt32 := Array.mkEmpty 64
  for i in [0:16] do
    let q (j : Nat) : UInt32 := (m.get! (at_ + 4 * i + j)).toUInt32
    w := w.push ((q 0 <<< 24) ||| (q 1 <<< 16) ||| (q 2 <<< 8) ||| q 3)
  for i in [16:64] do
    let x := w[i - 15]!
    let y := w[i - 2]!
    let s0 := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)
    let s1 := rotr y 17 ^^^ rotr y 19 ^^^ (y >>> 10)
    w := w.push (w[i - 16]! + s0 + w[i - 7]! + s1)
  let mut v := s
  for i in [0:64] do
    let t1 := v.h + (rotr v.e 6 ^^^ rotr v.e 11 ^^^ rotr v.e 25) + ((v.e &&& v.f) ^^^ ((v.e ^^^ 0xffffffff) &&& v.g))
      + roundConstants[i]! + w[i]!
    let t2 := (rotr v.a 2 ^^^ rotr v.a 13 ^^^ rotr v.a 22) + ((v.a &&& v.b) ^^^ (v.a &&& v.c) ^^^ (v.b &&& v.c))
    v := { a := t1 + t2, b := v.a, c := v.b, d := v.c, e := v.d + t1, f := v.e, g := v.f, h := v.g }
  return { a := s.a + v.a, b := s.b + v.b, c := s.c + v.c, d := s.d + v.d, e := s.e + v.e, f := s.f + v.f, g := s.g + v.g, h := s.h + v.h }

/-- SHA-256, 32 bytes -/
def sha256 (m : ByteArray) : ByteArray := Id.run do
  let bits := m.size * 8
  let mut p := m.push 0x80
  while p.size % 64 != 56 do p := p.push 0
  for i in [0:8] do p := p.push (UInt8.ofNat (bits >>> (8 * (7 - i))))
  let mut s : State := {}
  for i in [0:p.size / 64] do s := block s p (64 * i)
  let mut out := ByteArray.emptyWithCapacity 32
  for x in [s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h] do
    for k in [0:4] do out := out.push (x >>> UInt32.ofNat (24 - 8 * k)).toUInt8
  return out

/-! ## The digests of SPEC.md -/

abbrev Digest := ByteArray

/-- what a message is made of -/
class Bytes (α : Type) where
  put : ByteArray → α → ByteArray

instance : Bytes String := ⟨fun m s => m ++ s.toUTF8⟩
instance : Bytes ByteArray := ⟨fun m d => m ++ d⟩
instance : Bytes (List Digest) := ⟨fun m l => l.foldl (· ++ ·) m⟩
instance : Bytes Bool := ⟨fun m b => m.push (if b then 49 else 48)⟩

structure Msg where
  bytes : ByteArray := .empty

def Msg.add {α : Type} [Bytes α] (m : Msg) (x : α) : Msg := ⟨Bytes.put m.bytes x⟩
infixl:65 " <+> " => Msg.add

def H (m : Msg) : Digest := (sha256 m.bytes).extract 0 16
def msg (s : String) : Msg := ⟨s.toUTF8⟩

/-- hexadecimal digits; long numbers are cut in halves -/
partial def hexPad (n digits : Nat) : String :=
  if digits ≤ 16 then
    let s := String.ofList (Nat.toDigits 16 n)
    String.ofList (List.replicate (digits - s.length) '0') ++ s
  else
    let low := digits / 2
    hexPad (n >>> (4 * low)) (digits - low) ++ hexPad (n % (1 <<< (4 * low))) low

def hex (n : Nat) : String :=
  if n < 1 <<< 64 then String.ofList (Nat.toDigits 16 n)
  else
    let s := hexPad n (n.log2 / 4 + 1)
    s

partial def nameDigest : Name → Digest
  | .anonymous => H (msg "n")
  | .str p s => H (msg "n" <+> nameDigest p <+> "s" <+> s)
  | .num p i => H (msg "n" <+> nameDigest p <+> "i" <+> hex i)

def helperPart (s : String) : Bool :=
  ["_proof_", "_simp_", "_aux_", "_abel_", "_nativeDecide_", "_eq_", "_lambda_"].any (s.startsWith ·)
    || ["match_", "eq_"].any fun p => s.startsWith p && ((s.toList.drop p.length).head?.map Char.isDigit).getD false

def isHelper (n : Name) : Bool := n.components.any fun | .str _ s => helperPart s | _ => false

/-- cut the endings `_` digits -/
partial def cutNumbers (s : String) : String :=
  let l := s.toList.reverse
  let rest := l.dropWhile Char.isDigit
  if rest.length == l.length then s
  else match rest with
    | '_' :: r => cutNumbers (String.ofList r.reverse)
    | _ => s

def ofParts (l : List Name) : Name :=
  l.foldl (fun p c => match c with | .str _ s => .str p s | .num _ i => .num p i | .anonymous => p) .anonymous

/-- without the module of a private name -/
def norm (n : Name) : Name :=
  match n.components with
  | .str .anonymous "_private" :: rest =>
    match rest.dropWhile (fun c => !(c matches .num ..)) with
    | [] => n
    | _ :: r => ofParts (.str .anonymous "_private" :: r)
  | _ => n

def bare (n : Name) : Name :=
  if isHelper n then
    ofParts ((norm n).components.map fun
      | .str _ s => .str .anonymous (if helperPart s then cutNumbers s else s)
      | c => c)
  else norm n

def boundName (n : Name) : Digest :=
  nameDigest (ofParts (n.components.takeWhile fun | .str _ "_@" => false | _ => true))

def levelDigest : Level → Digest
  | .zero => H (msg "u0")
  | .succ u => H (msg "u+" <+> levelDigest u)
  | .max u v => H (msg "um" <+> levelDigest u <+> levelDigest v)
  | .imax u v => H (msg "ui" <+> levelDigest u <+> levelDigest v)
  | .param n => H (msg "up" <+> boundName n)
  | .mvar _ => panic! "a level that is not finished"

structure Memo where
  exprs : Std.HashMap USize Digest := {}
  names : Std.HashMap Name Digest := {}
  bodies : Std.HashMap Name Digest := {}

/-- the constants of the file -/
abbrev Here := Std.HashMap Name ConstantInfo
/-- one memory for the first sum, one for the second -/
abbrev M := StateT (Memo × Memo) Id

def memo (st : Bool) : M Memo := do
  let s ← get
  return if st then s.2 else s.1
def change (st : Bool) (f : Memo → Memo) : M Unit := modify fun (a, b) => if st then (a, f b) else (f a, b)

def binderKind : BinderInfo → String
  | .default => "0" | .implicit => "1" | .strictImplicit => "2" | .instImplicit => "3"

/-- constants that count by what they say when Lean numbered them -/
def isOpen : ConstantInfo → Bool
  | .thmInfo _ | .axiomInfo _ | .opaqueInfo _ => true
  | .defnInfo v => (v.safety matches .safe)
  | _ => false

mutual
unsafe def expr (here : Here) (st : Bool) (e : Expr) : M Digest := do
  let key := ptrAddrUnsafe e
  if let some d := (← memo st).exprs[key]? then return d
  let d ← match e with
    | .bvar i => pure (H (msg "e#" <+> hex i))
    | .sort u => pure (H (msg "es" <+> levelDigest u))
    | .const n us => do pure (H (msg "ec" <+> (← const here st n) <+> us.map levelDigest))
    | .app f a => do
      let x ← expr here st f
      let y ← expr here st a
      pure (H (msg "ea" <+> x <+> y))
    | .lam x t b k => do
      let p ← expr here st t
      let q ← expr here st b
      pure (H (msg "el" <+> binderKind k <+> boundName x <+> p <+> q))
    | .forallE x t b k => do
      let p ← expr here st t
      let q ← expr here st b
      pure (H (msg "ep" <+> binderKind k <+> boundName x <+> p <+> q))
    | .letE x t v b nondep => do
      let p ← expr here st t
      let q ← expr here st v
      let r ← expr here st b
      pure (H (msg "et" <+> nondep <+> boundName x <+> p <+> q <+> r))
    | .lit (.natVal n) => pure (H (msg "en" <+> hex n))
    | .lit (.strVal s) => pure (H (msg "e\"" <+> s))
    | .mdata _ b => do pure (H (msg "em" <+> (← expr here st b)))
    | .proj s i b => do
      let p ← const here st s
      let q ← expr here st b
      pure (H (msg "ej" <+> p <+> hex i <+> "." <+> q))
    | _ => pure (panic! "an expression that is not finished")
  change st fun m => { m with exprs := m.exprs.insert key d }
  return d

/-- a constant as an expression names it -/
unsafe def const (here : Here) (st : Bool) (n : Name) : M Digest := do
  if let some d := (← memo st).names[n]? then return d
  let byName := if isHelper n then H (msg "r" <+> nameDigest (bare n)) else nameDigest (norm n)
  let d ← match here[n]? with
    | none => pure byName
    | some c =>
      if isHelper n && isOpen c then
        if st && c matches .thmInfo _ then do pure (H (msg "T" <+> (← expr here st c.type)))
        else do pure (H (msg "H" <+> (← body here st c)))
      else if !st then pure byName
      else match c with
        | .inductInfo v => do pure (H (msg "D" <+> nameDigest (bare n) <+> (← group here v.all)))
        | .ctorInfo v => match here[v.induct]? with
          | some (.inductInfo t) => do pure (H (msg "D" <+> nameDigest (bare n) <+> (← group here t.all)))
          | _ => pure (panic! "a constructor without its type")
        | .recInfo v => do pure (H (msg "D" <+> nameDigest (bare n) <+> (← group here v.all)))
        | .defnInfo v => if v.safety matches .safe then do pure (H (msg "D" <+> nameDigest (norm n) <+> (← body here st c))) else pure byName
        | .opaqueInfo _ => do pure (H (msg "D" <+> nameDigest (norm n) <+> (← body here st c)))
        | _ => pure byName
  change st fun m => { m with names := m.names.insert n d }
  return d

/-- the inductive types that were declared together, with their constructors -/
unsafe def group (here : Here) (all : List Name) : M Digest := do
  let mut m := msg "G"
  for t in all do
    let some (.inductInfo v) := here[t]? | return panic! "a type of the group is missing"
    m := m <+> nameDigest (bare t) <+> hex v.numParams <+> "," <+> hex v.numIndices <+> "," <+> v.levelParams.map boundName <+> "|" <+> (← inGroup here all v.type)
    for c in v.ctors do
      let some i := here[c]? | return panic! "a constructor is missing"
      m := m <+> nameDigest (bare c) <+> (← inGroup here all i.type)
  return H m

/-- an expression of a statement in which the types of the group count by their names -/
unsafe def inGroup (here : Here) (all : List Name) (e : Expr) : M Digest := do
  if (e.find? fun x => x matches .const .. && all.contains x.constName!).isNone then return ← expr here true e
  match e with
  | .const n us => pure (H (msg "ec" <+> nameDigest (bare n) <+> us.map levelDigest))
  | .app f a => do
    let x ← inGroup here all f
    pure (H (msg "ea" <+> x <+> (← inGroup here all a)))
  | .lam x t b k => do
    let p ← inGroup here all t
    pure (H (msg "el" <+> binderKind k <+> boundName x <+> p <+> (← inGroup here all b)))
  | .forallE x t b k => do
    let p ← inGroup here all t
    pure (H (msg "ep" <+> binderKind k <+> boundName x <+> p <+> (← inGroup here all b)))
  | .letE x t v b nondep => do
    let p ← inGroup here all t
    let q ← inGroup here all v
    pure (H (msg "et" <+> nondep <+> boundName x <+> p <+> q <+> (← inGroup here all b)))
  | .mdata _ b => do pure (H (msg "em" <+> (← inGroup here all b)))
  | .proj s i b => do
    let p ← if all.contains s then pure (nameDigest (bare s)) else const here true s
    pure (H (msg "ej" <+> p <+> hex i <+> "." <+> (← inGroup here all b)))
  | _ => pure (panic! "no constant in it")

/-- everything of a constant but its name -/
unsafe def body (here : Here) (st : Bool) (c : ConstantInfo) : M Digest := do
  if let some d := (← memo st).bodies[c.name]? then return d
  let others (l : List Name) : List Digest := (l.filter (· != c.name)).map (nameDigest <| bare ·)
  let yes (b : Bool) : String := if b then "1" else "0"
  let nums (l : List Nat) : String := String.join (l.map fun n => hex n ++ ",")
  let (head, list) ← match c with
    | .axiomInfo v => pure ("ax" ++ yes v.isUnsafe, [])
    | .defnInfo v =>
      let s := match v.safety with | .unsafe => "0" | .safe => "1" | .partial => "2"
      let h := match v.hints with | .opaque => "o" | .abbrev => "a" | .regular k => "r" ++ hex k.toNat
      pure ("de" ++ s ++ h, others v.all)
    | .thmInfo v => pure ("th", others v.all)
    | .opaqueInfo v => pure ("op" ++ yes v.isUnsafe, others v.all)
    | .quotInfo v => pure ("qu" ++ (match v.kind with | .type => "0" | .ctor => "1" | .lift => "2" | .ind => "3"), [])
    | .inductInfo v =>
      pure ("in" ++ nums [v.numParams, v.numIndices, v.numNested] ++ yes v.isRec ++ yes v.isUnsafe ++ yes v.isReflexive,
        others v.all ++ v.ctors.map (nameDigest <| bare ·))
    | .ctorInfo v => pure ("ct" ++ nums [v.cidx, v.numParams, v.numFields] ++ yes v.isUnsafe, [nameDigest (bare v.induct)])
    | .recInfo v => do
      let mut rules := []
      for r in v.rules do
        let e ← expr here st r.rhs
        rules := H (msg "R" <+> nameDigest (bare r.ctor) <+> hex r.nfields <+> "." <+> e) :: rules
      pure ("re" ++ nums [v.numParams, v.numIndices, v.numMotives, v.numMinors] ++ yes v.k ++ yes v.isUnsafe, others v.all ++ rules.reverse)
  let t ← expr here st c.type
  let value ← match c with
    | .defnInfo v => do pure [← expr here st v.value]
    | .thmInfo v => do pure [← expr here st v.value]
    | .opaqueInfo v => do pure [← expr here st v.value]
    | _ => pure []
  let d := H (msg "B" <+> head <+> "|" <+> list <+> "|" <+> c.levelParams.map boundName <+> "|" <+> t <+> value)
  change st fun m => { m with bodies := m.bodies.insert c.name d }
  return d
end

def smaller (a b : ByteArray) : Bool := Id.run do
  for i in [0:16] do
    if a.get! i < b.get! i then return true
    if a.get! i > b.get! i then return false
  return false

/-- rising order, each one once -/
def inOrder (a : Array Digest) : List Digest := Id.run do
  let s := a.qsort smaller
  let mut out := []
  for d in s do
    if out.head? != some d then out := d :: out
  return out.reverse

def digits16 (m : Msg) : String :=
  let d := sha256 m.bytes
  String.join ((d.extract 0 8).toList.map fun x => hexPad x.toNat 2)

/-- with these a proof can pass that the kernel has not checked by itself -/
def loopholes : List Name := [`sorryAx, `Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler]

unsafe def sums (d : ModuleData) : String × String := Id.run do
  let here : Here := d.constants.foldl (fun m c => m.insert c.name c) {}
  let work : M (Array Digest × Array Digest) := do
    let mut all := #[]
    let mut said := #[]
    for c in d.constants do
      let b ← body here false c
      all := all.push (if isHelper c.name && isOpen c then H (msg "H" <+> b) else H (msg "C" <+> nameDigest (bare c.name) <+> b))
    for c in d.constants do
      let word := match c with | .thmInfo _ => (if isHelper c.name then "" else "S") | .axiomInfo _ => "A" | _ => ""
      if word != "" then
        let t ← expr here true c.type
        said := said.push (H (msg word <+> nameDigest (bare c.name) <+> c.levelParams.map boundName <+> "|" <+> t))
    if !said.isEmpty then
      let (m1, m2) ← get
      for n in loopholes do
        if m1.names.contains n || m2.names.contains n then said := said.push (H (msg "Z" <+> nameDigest n))
    return (all, said)
  let ((all, said), _) := work.run ({}, {})
  let imports := d.imports.toList.map fun i => H (msg "I" <+> nameDigest i.module <+> i.importAll <+> i.isExported <+> i.isMeta)
  let content := digits16 (msg "content" <+> inOrder all <+> "imports" <+> imports)
  let statements := if said.isEmpty then content else digits16 (msg "statements" <+> inOrder said <+> "imports")
  return (content, statements)

end ContentSums

unsafe def main (args : List String) : IO UInt32 := do
  -- a test of the SHA-256 above: the sum of "abc"
  let t := ContentSums.sha256 "abc".toUTF8
  unless t.toList.take 4 == [0xba, 0x78, 0x16, 0xbf] do throw (IO.userError "SHA-256 is wrong")
  let files ← match args with
    | ["--list", l] => do
      let ls ← IO.FS.lines l
      pure (ls.toList.filterMap fun x => match x.splitOn "\t" with | n :: p :: _ => some (n, p) | _ => none)
    | fs => pure (fs.map fun f => (f, f))
  if files.isEmpty then
    IO.eprintln "call: lean --run ContentSums.lean FILE.olean .. | --list LIST"
    return 2
  let mut bad : UInt32 := 0
  for (n, p) in files do
    try
      let (d, _) ← readModuleData p
      let (a, b) := ContentSums.sums d
      IO.println s!"{n}\t{a}\t{b}"
    catch e =>
      IO.println s!"{n}\tNOT READ\t{e}"
      bad := 1
  return bad
