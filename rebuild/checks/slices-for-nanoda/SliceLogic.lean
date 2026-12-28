import Lean
open Lean Std

/-!
# SliceLogic.lean: single modules of a large tree as small export files for a second kernel

    slice proof DIR SOURCE --goal=NAME [--stop=PREFIX ..]    everything that the proof of the theorem NAME needs down to a border: one slice for each module that proves some of it (or --group=G modules in one).
                                                             The walk does not go into the proofs of theorems whose module is PREFIX or lies below it. `--stop=A.B*`: every module whose name begins with A.B,
                                                             `--stop=@FILE`: many, `--stoplib`: Mathlib, Init, Std, Lean and so on. These statements are the border, DIR/EDGE.tsv names them (module, name)
    slice each  DIR SOURCE MODULE .. | @FILE [--group=G]     the named modules whole
    slice prove DIR SOURCE NAME .. | @FILE                   the slices that prove these theorems, for example some of EDGE.tsv (lines `module TAB name`: the module is opened at once, nothing is searched)
    slice write DIR SOURCE [--part=K/N]                      only the writing, after proof, each or prove with --plan, which only write DIR/PLAN.tsv. So N processes share the work
    slice one   OUT.ndjson SOURCE MODULE .. [--only=NAME ..] one slice, the named modules together
    slice list  OUT.ndjson SOURCE MODULE .. | --all          all constants of the modules, theorems only with their statement: a list to compare with

    SOURCE: nothing                  the named modules are loaded with all that they import (each, one, list)
            --from=TOP               the module TOP is loaded with all that it imports
            --lazy [--from=TOP] [--base=M ..] [--files=TABLE]    for trees that no ordinary import can load, see below

A slice holds, in the NDJSON format 3.1.0 of leanexport, everything in front of its first use:
* every constant under test complete, theorems with their proofs, as they stand in the compiled file of the module (each, one: all constants of the modules. proof, prove, --only: the needed theorems),
* every definition, inductive type, quotient constant and opaque constant that is reachable from them complete,
* every THEOREM outside only by its statement, as an axiom record with the same name, level names and type,
* nothing else.
Beside it stand, when the slice is finished, NAME.own: kind and name of every constant under test, so check.py sees whether a slice is whole, and NAME.need: module and name of every borrowed statement, so the
next step down (prove DIR .. @SOME_OF_THESE_LINES) finds them at once.

`--lazy`: compiled files are opened one by one, a file only when a constant is needed that no opened file holds: the direct imports of the module where the name stands first, in turn with the files that most of the
opened files import and with those that were met last. `--base=M` loads M with all below it in the ordinary way before (give the library and the modules with the definitions that everybody uses, then little is left
to search). `--files=TABLE`: lines `module TAB path`, modules that do not stand there are looked for in the folders of LEAN_PATH. DIR/FILES.tsv names every file that was opened, DIR/BASE.tsv every module that was loaded as a whole. More than --keepopen=N files
(20000) are never open at the same time: they are closed between two slices and opened again when needed. --limit=N: stop with an error when one constant is not found in N files (50000).
`--go=@FILE`: the walk goes only into the proofs of theorems of these modules, every other module is border. `--skip`: a module without a file counts as empty, a constant that is found nowhere is still an error.
`--jobs=@FILE` (with each): lines `slice TAB module`; neighbouring lines with the same name are one slice. When two modules of a slice declare the same constant (Lean allows it for equal statements), the slice becomes NAME~0, NAME~1 and so on, each without such a pair, and NAME~k.list names its modules: so both proofs are checked. A slice that can not be written does not stop the others: its line says FAILED and why, its file is emptied. `--maxterms=N`: a slice with more than N terms is given up.
NAME.heads beside every slice: the function at the head of every equation that was cut out (when it is one of the library, the functions of our own that stand first below it), how many equations, one module. NAME.odd: constants under test with a part `cut` in their name. NAME.ax beside every slice: the axioms that stand in the file as such (no borrowed theorem, no equation that was cut out). NAME.mods beside every slice, one line for every module of it: module, constants that it declares, of these left out (unsafe, partial), theorems, definitions, axioms, equations that were cut out.
`--noorder`: the modules go into the slices in the order in which they are named, nothing is read for an order. `--thin=N`: a definition of another module whose value has more than N different terms is written as an axiom of its type (NAME.thin lists them): what a kernel accepts then holds for every value of it.
`--cut`: in the proofs of own theorems every place `@Eq.refl Bool b` where an equation of two closed Booleans is expected becomes an axiom of exactly this equation (see below, Logic).
`--index=FILE`: lines `module TAB constants`, a constant is looked up there before anything is searched.
`--ask=PROGRAM`: a program that answers `P TAB module` with the path of its file and `C TAB constant TAB module` with the module below that one which declares the constant (- for no answer).
Its answers only say where to look: the constant is read from the named file like every other one.
`--group=G`: up to G modules in one slice, so the shared definitions are written once. The order is made from the imports or from the use, so that no two slices need each other.
`--keep=NAME`: the proof of this theorem outside of the modules is written too (needed when a kernel has to look into a proof to compute). `--full`: all proofs, the content of a plain export.
Constants marked unsafe or partial are left out and counted: they serve the compiler only, no safe constant can use them.
Names are written as in the digest lists: components joined by dots, `#5` for a number, %2E for a dot, %20 for a space, %25 for a percent sign inside a component.
Terms are written without mdata. Terms that differ in names of bound variables only are one term, as in leanexport. The program proves nothing, the second kernel reads what it writes.
Use `ulimit -s unlimited`: the program goes down into the terms by recursion.
-/

/-- the content of one record of a term, bound names and binder kinds left out -/
inductive Key where
  | bvar (i : Nat) | sort (l : Nat) | const (n : Nat) (us : List Nat) | app (f a : Nat) | lam (t b : Nat) | pi (t b : Nat) | lets (t v b : Nat) | proj (n i s : Nat) | nat (n : Nat) | str (s : String)
  deriving BEq
/-- `hash` of a number takes its lowest 64 bits only, and the data of many modules are multiples of high powers of two, so thousands of them would share one place. Here: the length and seven windows of 64 bits over the whole number (not every digit: some numbers have hundreds of thousands) -/
def hashNat (n : Nat) : UInt64 :=
  if n < 18446744073709551616 then hash n else
    let k := n.log2
    let w (s : Nat) : UInt64 := ((n >>> s) % 18446744073709551616).toUInt64
    [0, 64, 128, k / 4, k / 2, 3 * (k / 4), k - 63].foldl (fun h s => mixHash h (w s)) (mixHash 7 (hash k))
instance : Hashable Key where hash
  | .bvar i => mixHash 11 (hash i)
  | .sort l => mixHash 12 (hash l)
  | .const n us => us.foldl (fun h u => mixHash h (hash u)) (mixHash 13 (hash n))
  | .app f a => mixHash (mixHash 14 (hash f)) (hash a)
  | .lam t b => mixHash (mixHash 15 (hash t)) (hash b)
  | .pi t b => mixHash (mixHash 16 (hash t)) (hash b)
  | .lets t v b => mixHash (mixHash (mixHash 17 (hash t)) (hash v)) (hash b)
  | .proj n i s => mixHash (mixHash (mixHash 18 (hash n)) (hash i)) (hash s)
  | .nat n => mixHash 19 (hashNat n)
  | .str s => mixHash 20 (hash s)
/-- decimal digits of a number. `toString` divides by ten again and again, which takes minutes for the numbers with hundreds of thousands of digits that some modules hold; here the number is halved by powers of ten -/
partial def natStr (n : Nat) : String :=
  let b := 1000000000000000000
  if n < b then toString n else
    let rec pows (p : Nat) (a : Array Nat) : Array Nat := if p > n then a else pows (p * p) (a.push p)
    let a := pows b #[]
    let rec go (n : Nat) (i : Nat) (pad : Bool) (s : String) : String :=
      if i == 0 then
        let t := toString n
        if pad then s ++ "".pushn '0' (18 - t.length) ++ t else s ++ t
      else
        let p := a[i - 1]!
        let q := n / p
        let r := n % p
        if !pad && q == 0 then go r (i - 1) false s else go r (i - 1) true (go q (i - 1) pad s)
    go n a.size false ""
unsafe def addrU (e : Expr) : USize := ptrAddrUnsafe e
/-- the address of a term. Terms of opened files stay where they are; terms made here are kept in `Ctx.made` as long as their addresses are used -/
@[implemented_by addrU] opaque addr (e : Expr) : USize

def codes : List (String × String) := [("%2E", "."), ("%20", " "), ("%09", "\t"), ("%0A", "\n"), ("%0D", "\r"), ("%23", "#"), ("%25", "%")]
/-- a name as in the digest lists -/
def readName (s : String) : Name :=
  (s.splitOn ".").foldl (init := .anonymous) fun p x =>
    if x.startsWith "#" then .num p ((x.drop 1).toNat?.getD 0)
    else .str p (if x == "%" then "" else codes.foldl (fun y (a, b) => y.replace a b) x)
/-- the same the other way round. The sign # is written %23 at the beginning of a component only -/
def writeName : Name → String
  | .anonymous => ""
  | .str p s =>
    let x := if s == "" then "%" else codes.reverse.foldl (fun y (a, b) => if b == "#" then (if y.startsWith "#" then a ++ (y.drop 1).toString else y) else y.replace b a) s
    if p.isAnonymous then x else writeName p ++ "." ++ x
  | .num p k => if p.isAnonymous then s!"#{k}" else writeName p ++ s!".#{k}"

/-! ### --cut: everything but the computations
The functions between these lines are those of the program that made the second pass with Lean's own kernel, word for word, but `boolRefl`, which also asks for the level of Eq.refl (and that Bool stands there without levels): a place `@Eq.refl Bool b` where an equation of two closed Booleans with `b` on one side is expected becomes a new axiom of exactly this equation. NAME.cuts beside the slice lists them: module, theorem, the 64 bit numbers of the
equations (`hExpr`), so that they can be held against the lists of the other pass. What a kernel accepts then says: the constants follow from the borrowed statements AND from these equations. The equations themselves are not shown by it. -/
namespace Logic
initialize key : UInt64 ← return (((← IO.getEnv "KEY").bind String.toNat?).getD 0).toUInt64
@[inline] def mx (a b : UInt64) : UInt64 :=
  let k1 : UInt64 := 0x9E3779B97F4A7C15
  let k2 : UInt64 := 0xBF58476D1CE4E5B9
  let k3 : UInt64 := 0x94D049BB133111EB
  let a := a ^^^ key
  let x : UInt64 := (a ^^^ (b + k1 + a.shiftLeft 6 + a.shiftRight 2)) * k2
  let y : UInt64 := (x ^^^ x.shiftRight 32) * k3
  y ^^^ y.shiftRight 29
def hNat (n : Nat) : UInt64 := Id.run do
  let mut n := n
  let mut h : UInt64 := 7
  repeat
    h := mx h n.toUInt64
    n := n >>> 64
    if n == 0 then break
  return h
def hName : Name → UInt64
  | .anonymous => 3
  | .str p s => mx (mx 4 (hName p)) (hash s)
  | .num p i => mx (mx 5 (hName p)) (hNat i)

def hLevel : Level → UInt64
  | .zero => 11
  | .succ u => mx 12 (hLevel u)
  | .max a b => mx (mx 13 (hLevel a)) (hLevel b)
  | .imax a b => mx (mx 14 (hLevel a)) (hLevel b)
  | .param n => mx 15 (hName n)
  | .mvar n => mx 16 (hName n.name)
abbrev HM := StateM (Std.HashMap USize UInt64)
unsafe def hExpr (e : Expr) : HM UInt64 := do
  match e with
  | .bvar i => return mx 21 (hNat i)
  | .fvar i => return mx 22 (hName i.name)
  | .mvar i => return mx 23 (hName i.name)
  | .sort u => return mx 24 (hLevel u)
  | .const n us => return us.foldl (fun h u => mx h (hLevel u)) (mx 25 (hName n))
  | .lit (.natVal n) => return mx 26 (hNat n)
  | .lit (.strVal s) => return mx (mx 27 (hash s)) (hNat s.utf8ByteSize)
  | .mdata _ e => hExpr e
  | _ =>
    let p := ptrAddrUnsafe e
    if let some h := (← get)[p]? then return h
    let h ← match e with
      | .app f a => do let x ← hExpr f; let y ← hExpr a; pure (mx (mx 31 x) y)
      | .lam _ t b _ => do let x ← hExpr t; let y ← hExpr b; pure (mx (mx 32 x) y)
      | .forallE _ t b _ => do let x ← hExpr t; let y ← hExpr b; pure (mx (mx 33 x) y)
      | .letE _ t v b _ => do let x ← hExpr t; let y ← hExpr v; let z ← hExpr b; pure (mx (mx (mx 34 x) y) z)
      | .proj s i e => do let x ← hExpr e; pure (mx (mx (mx 35 (hName s)) (hNat i)) x)
      | _ => pure 0
    modify (·.insert p h)
    return h
def boolRefl (t : Expr) : Bool := t.isAppOfArity ``Eq.refl 2 && t.getAppFn.constLevels! == [1] && t.appFn!.appArg! == .const ``Bool [] && !t.hasLooseBVars
/-- the expected type `d` of a place that holds `@Eq.refl Bool b`, when it is an equation of closed Booleans with `b` on one side; definitions at its head are unfolded, at most `k` -/
partial def computation? (typeOf : Name → Option ConstantInfo) (b d : Expr) (k : Nat := 8) : Option Expr :=
  let d := d.consumeMData.headBeta
  if d.isAppOfArity ``Eq 3 then
    let l := d.appFn!.appArg!
    let r := d.appArg!
    if !d.hasLooseBVars && !d.hasFVar && !d.hasMVar && d.appFn!.appFn!.appArg!.isConstOf ``Bool && (l == b) != (r == b) then some d else none
  else match k, d.getAppFn with
    | k + 1, .const n us => match typeOf n with
      | some (.defnInfo v) => computation? typeOf b ((v.value.instantiateLevelParams v.levelParams us).beta d.getAppArgs) k
      | _ => none
    | _, _ => none
structure Cut where
  aux : Array ConstantInfo := #[]
  /-- the new axiom for a statement -/
  ax : Std.HashMap Expr Expr := {}
  /-- terms that were looked at, by their address, with what became of them. That does not depend on the binders around a term, because only closed places are cut -/
  done : Std.HashMap USize Expr := {}
def place (pre : Name) (ls : List Name) (d : Expr) : StateM Cut Expr := do
  match (← get).ax[d]? with
  | some e => return e
  | none =>
    let n := (pre.str "cut").num (← get).aux.size
    let e := Expr.const n (ls.map .param)
    modify fun s => { s with aux := s.aux.push (.axiomInfo { name := n, levelParams := ls, type := d, isUnsafe := false }), ax := s.ax.insert d e }
    return e
/-- the type of argument `i` of a head whose type (or, for a beta redex, whose head itself) is `t`: binder `i`, with the arguments before it put in -/
def binder? (t : Expr) (as : Array Expr) (i : Nat) : Option Expr := Id.run do
  let mut t := t
  for _ in [0:i] do
    match t with
    | .forallE _ _ b _ | .lam _ _ b _ => t := b
    | _ => return none
  match t with
  | .forallE _ d _ _ | .lam _ d _ _ => return some (d.instantiateRevRange 0 i as)
  | _ => return none
mutual
unsafe def cut (typeOf : Name → Option ConstantInfo) (pre : Name) (ls : List Name) (e : Expr) : StateM Cut Expr := do
  match e with
  | .app .. | .lam .. | .letE .. | .mdata .. | .proj .. =>
    let p := ptrAddrUnsafe e
    match (← get).done[p]? with
    | some r => return r
    | none =>
      let r ← cutNode typeOf pre ls e
      modify fun s => { s with done := s.done.insert p r }
      return r
  | _ => return e
/-- an argument or the value of a `let`, with the type that is expected there -/
unsafe def cutArg (typeOf : Name → Option ConstantInfo) (pre : Name) (ls : List Name) (d? : Option Expr) (a : Expr) : StateM Cut Expr := do
  if boolRefl a then
    match d?.bind (computation? typeOf a.appArg!) with
    | some d => place pre ls d
    | none => return a
  else cut typeOf pre ls a
/-- only called by `cut`, once for each address. What does not change stays the same object -/
unsafe def cutNode (typeOf : Name → Option ConstantInfo) (pre : Name) (ls : List Name) (e : Expr) : StateM Cut Expr := do
  match e with
  | .lam n t b i =>
    let b' ← cut typeOf pre ls b
    return if ptrAddrUnsafe b' == ptrAddrUnsafe b then e else .lam n t b' i
  | .letE n t v b d =>
    let v' ← cutArg typeOf pre ls (some t) v
    let b' ← cut typeOf pre ls b
    return if ptrAddrUnsafe v' == ptrAddrUnsafe v && ptrAddrUnsafe b' == ptrAddrUnsafe b then e else .letE n t v' b' d
  | .mdata m b =>
    let b' ← cut typeOf pre ls b
    return if ptrAddrUnsafe b' == ptrAddrUnsafe b then e else .mdata m b'
  | .proj n i b =>
    let b' ← cut typeOf pre ls b
    return if ptrAddrUnsafe b' == ptrAddrUnsafe b then e else .proj n i b'
  | .app .. =>
    let f := e.getAppFn
    let as := e.getAppArgs
    let ty : Option Expr := match f with
      | .const n us => (typeOf n).map fun c => c.type.instantiateLevelParams c.levelParams us
      | .lam .. => some f
      | _ => none
    let f' ← cut typeOf pre ls f
    let mut bs := as
    let mut same := ptrAddrUnsafe f' == ptrAddrUnsafe f
    for i in [0:as.size] do
      let a := as[i]!
      let d? : Option Expr := if boolRefl a then ty.bind (binder? · as i) else none
      let a' ← cutArg typeOf pre ls d? a
      unless ptrAddrUnsafe a' == ptrAddrUnsafe a do
        bs := bs.set! i a'
        same := false
    return if same then e else mkAppN f' bs
  | _ => return e
end
/-- the whole proof: under the same binders as the statement -/
unsafe def cutTop (typeOf : Name → Option ConstantInfo) (pre : Name) (ls : List Name) (t v : Expr) : StateM Cut Expr := do
  match v, t with
  | .mdata m v, t => return .mdata m (← cutTop typeOf pre ls t v)
  | v, .mdata _ t => cutTop typeOf pre ls t v
  | .lam n d v i, .forallE _ _ t _ => return .lam n d (← cutTop typeOf pre ls t v) i
  | v, t => cutArg typeOf pre ls (some t) v
unsafe def cutRunU (typeOf : Name → Option ConstantInfo) (n : Name) (ls : List Name) (t v : Expr) : Expr × Array ConstantInfo :=
  let (e, s) := (cutTop typeOf n ls t v).run {}
  (e, s.aux)
@[implemented_by cutRunU] opaque cutRun (typeOf : Name → Option ConstantInfo) (n : Name) (ls : List Name) (t v : Expr) : Expr × Array ConstantInfo
/-- one number for what a constant says: kind, levels, statement, and the value of a definition (of a theorem not the proof) -/
unsafe def contentU (c : ConstantInfo) : UInt64 :=
  let x (e : Expr) : UInt64 := ((hExpr e).run {}).1
  let t := c.levelParams.foldl (fun h n => mx h (hName n)) (x c.type)
  match c with
  | .axiomInfo _ => mx 71 t
  | .thmInfo _ => mx 72 t
  | .defnInfo v => mx (mx 73 t) (x v.value)
  | .opaqueInfo v => mx (mx 74 t) (x v.value)
  | .quotInfo _ => mx 75 t
  | .inductInfo v => (v.all ++ v.ctors).foldl (fun h n => mx h (hName n)) (mx (mx (mx 76 t) (hNat v.numParams)) (hNat v.numIndices))
  | .ctorInfo v => mx (mx (mx (mx 77 t) (hName v.induct)) (hNat v.cidx)) (hNat v.numParams)
  | .recInfo v => v.rules.foldl (fun h r => mx (mx (mx h (hName r.ctor)) (hNat r.nfields)) (x r.rhs)) (mx (mx 78 t) (hNat v.numMotives))
@[implemented_by contentU] opaque content (c : ConstantInfo) : UInt64
/-- which function is computed: the constant at the head of the side of the equation that is not true or false; when that is one of the library, beside it the functions of our own that stand first below it -/
unsafe def headU (lib isFun : Name → Bool) (d : Expr) : Name × Array Name := Id.run do
  let l := d.appFn!.appArg!
  let r := d.appArg!
  let side := (if l.isConstOf ``Bool.true || l.isConstOf ``Bool.false then r else l).consumeMData.headBeta
  let h := match side.getAppFn with | .const n _ => n | .lam .. => `a_function | .proj s .. => s.str "a_projection" | _ => `something_else
  if !lib h && side.getAppFn.isConst then return (h, #[])
  let mut st := side.getAppArgs
  unless side.getAppFn.isConst do st := st.push side.getAppFn
  let mut seen : Std.HashSet USize := {}
  let mut out : Array Name := #[]
  let mut go := true
  while go do
    match st.back? with
    | none => go := false
    | some e =>
      st := st.pop
      let e := e.consumeMData
      let p := ptrAddrUnsafe e
      if seen.contains p || seen.size > 4000 then continue
      seen := seen.insert p
      match e with
      | .const n _ => if !lib n && isFun n && !out.contains n then out := out.push n
      | .app .. => match e.getAppFn with
        | .const n _ => if lib n then st := st ++ e.getAppArgs else if isFun n && !out.contains n then out := out.push n
        | f => st := (st ++ e.getAppArgs).push f
      | .lam _ _ b _ => st := st.push b
      | .letE _ _ v b _ => st := (st.push v).push b
      | .proj _ _ b => st := st.push b
      | _ => pure ()
  return (h, out.qsort fun a b => a.toString < b.toString)
@[implemented_by headU] opaque head (lib isFun : Name → Bool) (d : Expr) : Name × Array Name
unsafe def numU (e : Expr) : UInt64 := ((hExpr e).run {}).1
@[implemented_by numU] opaque num (e : Expr) : UInt64
/-- the constants that a term names, terms by their address -/
unsafe def namesU (e : Expr) : Array Name := Id.run do
  let mut st := #[e]
  let mut seen : Std.HashSet USize := {}
  let mut out : Std.HashSet Name := {}
  let mut a : Array Name := #[]
  let mut fuel := true
  while fuel do
    match st.back? with
    | none => fuel := false
    | some e =>
      st := st.pop
      match e with
      | .const n _ => unless out.contains n do out := out.insert n; a := a.push n
      | .lit (.natVal _) => unless out.contains ``Nat do out := out.insert ``Nat; a := a.push ``Nat
      | .lit (.strVal _) => for n in [``Nat, ``Char, ``Char.ofNat, ``List, ``String, ``String.ofList] do unless out.contains n do out := out.insert n; a := a.push n
      | .app .. | .lam .. | .forallE .. | .letE .. | .mdata .. | .proj .. =>
        let p := ptrAddrUnsafe e
        unless seen.contains p do
          seen := seen.insert p
          match e with
          | .app f x => st := (st.push f).push x
          | .lam _ t b _ | .forallE _ t b _ => st := (st.push t).push b
          | .letE _ t v b _ => st := ((st.push t).push v).push b
          | .mdata _ b => st := st.push b
          | .proj s _ b => unless out.contains s do out := out.insert s; a := a.push s
                           st := st.push b
          | _ => pure ()
      | _ => pure ()
  return a
@[implemented_by namesU] opaque names (e : Expr) : Array Name
/-- has the term more than `lim` different subterms (by address)? -/
unsafe def largeU (e : Expr) (lim : Nat) : Bool := Id.run do
  let mut st := #[e]
  let mut seen : Std.HashSet USize := {}
  let mut fuel := true
  while fuel do
    match st.back? with
    | none => fuel := false
    | some e =>
      st := st.pop
      match e with
      | .app .. | .lam .. | .forallE .. | .letE .. | .mdata .. | .proj .. | .lit .. =>
        let p := ptrAddrUnsafe e
        unless seen.contains p do
          seen := seen.insert p
          if seen.size > lim then return true
          match e with
          | .app f x => st := (st.push f).push x
          | .lam _ t b _ | .forallE _ t b _ => st := (st.push t).push b
          | .letE _ t v b _ => st := ((st.push t).push v).push b
          | .mdata _ b => st := st.push b
          | .proj _ _ b => st := st.push b
          | _ => pure ()
      | _ => pure ()
  return false
@[implemented_by largeU] opaque large (e : Expr) (lim : Nat) : Bool
end Logic

/-- where constants come from: an environment that is loaded as a whole, compiled files opened one by one, or both -/
structure Src where
  env : Option Environment
  /-- files that wait first -/
  top : Array Name
  /-- module -> path, from --files -/
  table : HashMap Name System.FilePath
  /-- constants of the opened files, with their module -/
  lz : IO.Ref (HashMap Name (ConstantInfo × Name))
  /-- opened files: their constants and imports -/
  opened : IO.Ref (HashMap Name (Array ConstantInfo × Array Name))
  regs : IO.Ref (Array CompactedRegion)
  /-- files that wait: how many opened files import them, their number -/
  wait : IO.Ref (HashMap Name (Nat × Nat))
  /-- the same in the order in which they are opened: most imported first, then by number -/
  queue : IO.Ref (TreeMap Nat Name)
  /-- the same, the one that was met last stands last -/
  last : IO.Ref (Array Name)
  /-- the module in which the name stands that is looked for -/
  cur : IO.Ref Name
  /-- copies of names that live longer than the files -/
  names : IO.Ref (HashSet Name)
  /-- number of files opened, and FILES.tsv -/
  cntF : IO.Ref Nat
  log : Option IO.FS.Handle
  limit : Nat
  keepopen : Nat
  /-- the option lost: constants whose module is not found are written there and count as border (for a plan only) -/
  lost : Option IO.FS.Handle := none
  /-- the option heavy (with lost): a module whose visit opens more files than this is written down as HEAVY and left; 0 = never -/
  heavy : Nat := 0
  /-- bytes of all files opened, and the module that is being visited -/
  bytes : IO.Ref Nat
  vis : IO.Ref Name
  /-- the option index: hash of the written name of a constant -> its module. A wrong or missing entry only costs a search -/
  idx : HashMap UInt64 Name := {}
  /-- how many imports of an opened file come first in a search (see `sorted`) -/
  norm : IO.Ref (HashMap Name Nat)
  /-- a module without a file counts as empty (--skip) -/
  skip : Bool := false
  /-- names that two opened files declare with another content: name -> the two modules. No slice may write such a name -/
  two : IO.Ref (HashMap Name (Name × Name))
  /-- the option ask: what is written to the program and what it answers -/
  ask : Option (IO.FS.Handle × IO.FS.Handle) := none

/-- a name with every run of digits written as one # -/
def stem (s : String) : String := Id.run do
  let mut o := ""; let mut d := false
  for c in s.toList do
    if c.isDigit then
      if !d then o := o.push '#'
      d := true
    else
      o := o.push c
      d := false
  return o
/-- imports in a new order: first those that stand alone and the first member of every family (25 or more imports with one stem), then the other members. The number of the first ones -/
def sorted (im : Array Name) : Array Name × Nat := Id.run do
  if im.size < 25 then return (im, im.size)
  let st := im.map fun m => stem m.toString
  let cnt : HashMap String Nat := st.foldl (fun h x => h.insert x (h.getD x 0 + 1)) {}
  let mut a := #[]; let mut b := #[]; let mut seen : HashSet String := {}
  for h : i in [0:im.size] do
    let x := st[i]!
    if cnt.getD x 0 ≥ 25 && seen.contains x then b := b.push im[i] else a := a.push im[i]; seen := seen.insert x
  return (a ++ b, a.size)

def key (cnt num : Nat) : Nat := ((1 <<< 60) - cnt) * (1 <<< 40) + num

/-- the same name, nothing of it lies in the memory of an opened file -/
partial def Src.intern (s : Src) (n : Name) : IO Name := do
  if n.isAnonymous then return .anonymous
  if let some m := (← s.names.get).get? n then return m
  let m ← match n with
    | .str p x => do let q ← s.intern p; pure (Name.str q (x.foldl String.push ""))
    | .num p k => do let q ← s.intern p; pure (Name.num q ((toString k).toNat?.getD 0))
    | .anonymous => pure .anonymous
  s.names.modify (·.insert m)
  return m

def Src.inBase (s : Src) (m : Name) : Bool := match s.env with | some e => (e.getModuleIdx? m).isSome | none => false

def Src.push (s : Src) (m : Name) (w : Nat) : IO Unit := do
  if s.inBase m || (← s.opened.get).contains m then return
  let m ← s.intern m
  let h ← s.wait.get
  let (c, k) := h[m]?.getD (0, h.size)
  if h.contains m then s.queue.modify (·.erase (key c k)) else s.last.modify (·.push m)
  s.wait.modify (·.insert m (c + w, k))
  s.queue.modify (·.insert (key (c + w) k) m)

/-- one question to the program of the option ask -/
def Src.question (s : Src) (q : String) : IO (Option String) := do
  let some (i, o) := s.ask | return none
  i.putStr (q ++ "\n"); i.flush
  let l ← o.getLine
  if l.isEmpty then throw <| IO.userError "the program of --ask has ended"
  let r := l.trimAscii.toString
  return if r == "-" then none else some r

def Src.path (s : Src) (m : Name) : IO System.FilePath := do
  if let some f := s.table[m]? then return f
  if let some f ← s.question ("P\t" ++ writeName m) then return f
  for r in ← searchPathRef.get do
    let f := modToFilePath r m "olean"
    if ← f.pathExists then return f
  throw <| IO.userError s!"no compiled file for the module {m}"

/-- opens the compiled file of a module (the part with the proofs when the file has several parts), its imports wait -/
def Src.openM (s : Src) (m : Name) : IO (Array ConstantInfo) := do
  if let some (cs, _) := (← s.opened.get)[m]? then return cs
  let m ← s.intern m
  let f? ← try some <$> s.path m catch e => if s.skip then pure none else throw e
  let some f := f? | do s.opened.modify (·.insert m (#[], #[])); return #[]
  let p := f.addExtension "private"
  let ds ← readModuleDataParts (if (← p.pathExists) then #[f, f.addExtension "server", p] else #[f])
  let (some (d, _), some (d0, _)) := (ds.back?, ds[0]?) | throw <| IO.userError s!"{f} is empty"
  s.regs.modify (· ++ ds.map (·.2))
  let (im, k) := sorted (← d0.imports.mapM fun i => s.intern i.module)
  s.norm.modify (·.insert m k)
  s.opened.modify (·.insert m (d.constants, im))
  s.cntF.modify (· + 1)
  if s.heavy > 0 then
    for g in [f, f.addExtension "server", p] do
      if ← g.pathExists then
        let k := (← g.metadata).byteSize.toNat
        s.bytes.modify (· + k)
  if let some h := s.log then h.putStrLn (writeName m ++ "\t" ++ f.toString)
  for y in d.constants do
    match (← s.lz.get)[y.name]? with
    | none => s.lz.modify (·.insert y.name (y, m))
    | some (x, m') => if m' != m && Logic.content x != Logic.content y then
        let q ← s.intern y.name          -- a copy: the file may be closed before the name is asked for
        s.two.modify fun h => if h.contains q then h else h.insert q (m', m)
  for h : i in [0:im.size] do if i < k then s.push im[i] 1
  return d.constants

/-- how many components two names have in common at the beginning -/
def common : List Name → List Name → Nat
  | a :: s, b :: t => if a == b then common s t + 1 else 0
  | _, _ => 0

/-- opens files until one of them holds the constant: first the module that the index names, then level by level through the imports of the module where the name stands (its home must lie there),
    similar names first in every level, of a large family only the first member, the other members when nothing else is left (direct imports up to 1,000: at once) -/
def Src.search (s : Src) (n : Name) : IO (ConstantInfo × Name) := do
  if let some r ← s.question ("C\t" ++ writeName n ++ "\t" ++ writeName (← s.cur.get)) then
    let m ← s.intern (readName r)
    discard <| s.openM m
    if let some x := (← s.lz.get)[n]? then return x
  if let some m := s.idx[(writeName n).hash]? then
    if let some o := s.lost then
      if (← try some <$> s.path m catch _ => pure none).isNone then
        o.putStrLn ("NEED\t" ++ writeName m ++ "\t" ++ writeName (← s.vis.get)); o.flush
        throw <| IO.userError "file not here"
    unless (← s.opened.get).contains m do
      discard <| s.openM m
      if let some x := (← s.lz.get)[n]? then return x
  -- a module that has the name of a beginning of the constant (its file is asked for by that one name)
  let mut pre := n.getPrefix
  while !pre.isAnonymous do
    unless s.inBase pre || (← s.opened.get).contains pre || pre.isNum do
      if (← try some <$> s.path pre catch _ => pure none).isSome then
        discard <| s.openM pre
        if let some x := (← s.lz.get)[n]? then return x
    pre := pre.getPrefix
  let c ← s.cur.get
  let p := n.components
  let t0 ← s.cntF.get
  let start := if c.isAnonymous then s.top else #[c]
  for m in start do
    unless s.inBase m || (← s.opened.get).contains m do
      discard <| s.openM m
      if let some x := (← s.lz.get)[n]? then return x
  let mut seen : HashSet Name := start.foldl (·.insert ·) {}
  let mut lev := start; let mut late : Array Name := #[]; let mut depth := 0
  repeat
    let o ← s.opened.get; let nk ← s.norm.get
    let mut next : Array Name := #[]
    for m in lev do
      let some (_, im) := o[m]? | continue
      let k := nk[m]?.getD im.size
      for h : i in [0:im.size] do
        if seen.contains im[i] || s.inBase im[i] then continue
        seen := seen.insert im[i]
        if i < k then next := next.push im[i] else late := late.push im[i]
    -- the further members of a family among the direct imports stand nearer than anything deeper, up to 1,000 of them
    if depth == 0 && late.size ≤ 1000 then next := next ++ late; late := #[]
    if next.isEmpty then next := late; late := #[]
    if next.isEmpty then throw <| IO.userError s!"unknown constant {n}, looked for from the module {c} through all its imports"
    let q := (next.mapIdx fun i m => (((1000 - common p m.components) * (1 <<< 40) + i : Nat), m)).qsort fun a b => a.1 < b.1
    depth := depth + 1
    for (_, m) in q do
      unless (← s.opened.get).contains m do
        discard <| s.openM m
        if let some x := (← s.lz.get)[n]? then
          let k := (← s.cntF.get) - t0
          if k > 100 then IO.eprintln s!"search: {n} from {c}: {k} files, depth {depth}, found in {m}"
          return x
        if (← s.cntF.get) - t0 > s.limit then throw <| IO.userError s!"the constant {n}, mentioned in {c}, was not found in {s.limit} files (--limit), depth {depth}. Give its module with --base"
    lev := next
  throw <| IO.userError "not reached"

/-- a constant with its module, `anonymous` for the modules that are loaded as a whole -/
def Src.get (s : Src) (n : Name) : IO (ConstantInfo × Name) := do
  if let some e := s.env then if let some x := e.find? n then return (x, .anonymous)
  if let some x := (← s.lz.get)[n]? then return x
  let some h := s.lost | s.search n
  try s.search n catch _ =>
    let c ← s.cur.get
    h.putStrLn (writeName n ++ "\t" ++ writeName c ++ "\t" ++ writeName (← s.vis.get)); h.flush
    let n ← s.intern n
    let x : ConstantInfo × Name := (.axiomInfo { name := n, levelParams := [], type := .sort .zero, isUnsafe := false }, .str .anonymous "LOST")
    s.lz.modify (·.insert n x)
    return x
def Src.find (s : Src) (n : Name) : IO ConstantInfo := return (← s.get n).1

/-- the constants that a module declares, as its own file holds them -/
def Src.ownOf (s : Src) (m : Name) : IO (Array ConstantInfo) := do
  if let some e := s.env then
    if let some i := e.getModuleIdx? m then
      -- a statement alone in the module's own file (cannot happen with the private part loaded) is replaced by what the environment holds
      return e.header.moduleData[i.toNat]!.constants.map fun x => match x with | .axiomInfo _ => (e.find? x.name).getD x | _ => x
  s.openM m

/-- the module that declares a constant -/
def Src.home (s : Src) (n : Name) : IO Name := do
  if let some e := s.env then if let some i := e.getModuleIdxFor? n then return e.header.moduleNames[i.toNat]!
  return (← s.get n).2

/-- closes all files that were opened one by one. Nothing of them may be in use -/
unsafe def Src.forgetU (s : Src) : IO Unit := do
  let r ← s.regs.swap #[]
  s.lz.set {}; s.opened.set {}; s.wait.set {}; s.queue.set {}; s.last.set #[]
  for x in r do x.free
  for t in s.top do s.push t (1 <<< 40)
@[implemented_by Src.forgetU] opaque Src.forget (s : Src) : IO Unit
def Src.tidy (s : Src) : IO Unit := do if (← s.opened.get).size > s.keepopen then s.forget


structure Ctx where
  src : Src
  /-- the constants under test, as the compiled file of their own module holds them, and this module -/
  own : HashMap Name (ConstantInfo × Name)
  keep : HashSet Name
  full : Bool
  /-- none: nothing is written, the walk only collects what is reachable -/
  out : Option IO.FS.Handle
  nm : IO.Ref (HashMap Name Nat)
  lv : IO.Ref (HashMap Level Nat)
  /-- address of a term -> its number. Two equal terms at two addresses get one number by `ky` -/
  ex : IO.Ref (HashMap USize Nat)
  /-- terms made by the cutting, so that their addresses are not used again -/
  made : IO.Ref (Array Expr)
  ky : IO.Ref (HashMap Key Nat)
  done : IO.Ref (HashSet Name)
  /-- own records, borrowed statements, shared records, unsafe or partial constants left out -/
  cnt : IO.Ref (Nat × Nat × Nat × Nat)
  /-- borrowed statements: name, module (`anonymous` when it is loaded as a whole) -/
  need : IO.Ref (Array (Name × Name))
  /-- the option cut: closed equations of Booleans become axioms, and which they were: module, theorem, their numbers -/
  cut : Bool := false
  cuts : IO.Ref (Array (Name × Name × Array UInt64))
  /-- all constants that stand in the file, as the kernel counts them -/
  tot : IO.Ref Nat
  /-- the functions at the head of the equations that were cut out: head and what stands below it -> how many, one module -/
  heads : IO.Ref (HashMap (Name × Array Name) (Nat × Name))
  /-- constants under test that have their record in the file -/
  wrote : IO.Ref (HashSet Name)
  /-- axioms of the files themselves (no borrowed theorem, no equation that was cut out) -/
  axs : IO.Ref (Array Name)
  /-- the option maxterms (0: no limit) -/
  most : Nat := 0
  /-- the option thin (0: off), and which definitions are written by their type only -/
  thin : Nat := 0
  thins : IO.Ref (Array (Name × Name))

abbrev M := ReaderT Ctx IO

def line (s : String) : M Unit := do if let some h := (← read).out then h.putStrLn s

partial def name (n : Name) : M Nat := do
  let c ← read
  if let some i := (← c.nm.get)[n]? then return i
  let s ← match n with
    | .anonymous => return 0
    | .str q s => do let p ← name q; pure s!"\"str\":\{\"pre\":{p},\"str\":{(Json.str s).compress}}"
    | .num q k => do let p ← name q; pure s!"\"num\":\{\"i\":{k},\"pre\":{p}}"
  let i := (← c.nm.get).size
  line s!"\{\"in\":{i},{s}}"
  c.nm.modify (·.insert n i)
  return i

partial def level (l : Level) : M Nat := do
  let c ← read
  if let some i := (← c.lv.get)[l]? then return i
  let s ← match l with
    | .zero => return 0
    | .succ a => do let x ← level a; pure s!"\"succ\":{x}"
    | .max a b => do let x ← level a; let y ← level b; pure s!"\"max\":[{x},{y}]"
    | .imax a b => do let x ← level a; let y ← level b; pure s!"\"imax\":[{x},{y}]"
    | .param n => do let x ← name n; pure s!"\"param\":{x}"
    | .mvar _ => throw <| IO.userError "a level holds a metavariable"
  let i := (← c.lv.get).size
  line s!"\{\"il\":{i},{s}}"
  c.lv.modify (·.insert l i)
  return i

def nums (l : List Nat) : String := "[" ++ ",".intercalate (l.map toString) ++ "]"
def bi : BinderInfo → String
  | .default => "default" | .implicit => "implicit" | .strictImplicit => "strictImplicit" | .instImplicit => "instImplicit"

/-- a constant under test is always the one of its own module's file, never one of the same name in a file that was opened before -/
def own? (c : Ctx) (n : Name) : IO ConstantInfo := do match c.own[n]? with | some (x, _) => pure x | none => c.src.find n
def getI (c : Ctx) (n : Name) : IO InductiveVal :=
  do match ← own? c n with | (.inductInfo x) => pure x | _ => throw <| IO.userError s!"{n} is no inductive type"
def getC (c : Ctx) (n : Name) : IO ConstructorVal :=
  do match ← own? c n with | (.ctorInfo x) => pure x | _ => throw <| IO.userError s!"{n} is no constructor"
def getR (c : Ctx) (n : Name) : IO RecursorVal :=
  do match ← own? c n with | (.recInfo x) => pure x | _ => throw <| IO.userError s!"{n} is no recursor"

/-- the beginning of the names of the axioms that the cutting makes, drawn anew by every process, so that no file can name one of them: the planted cases K1 and K2 are files that use the constant t.cut.0 which nobody declares, and they would pass if the axiom for the first equation of t were called t.cut.0 -/
initialize cutSalt : Name ← do
  let b ← IO.getRandomBytes 16
  return .mkSimple ("drawn_" ++ "_".intercalate (b.toList.map fun x => toString x.toNat))

mutual
/-- number of a term, its records are written when they are new -/
partial def expr (e : Expr) : M Nat := do
  let c ← read
  if let some i := (← c.ex.get)[addr e]? then return i
  -- a new record takes the next number, writing the names in front of it does not change the number
  let new (k : Key) (s : Nat → M String) : M Nat := do
    let i ← match (← c.ky.get)[k]? with
      | some i => pure i
      | none => do
        let i := (← c.ky.get).size
        if c.most > 0 && i ≥ c.most then throw <| IO.userError s!"more than {c.most} terms (--maxterms)"
        line (← s i); c.ky.modify (·.insert k i); pure i
    c.ex.modify (·.insert (addr e) i)
    return i
  match e with
  | .bvar v => new (.bvar v) fun i => pure s!"\{\"bvar\":{v},\"ie\":{i}}"
  | .sort l => do let x ← level l; new (.sort x) fun i => pure s!"\{\"ie\":{i},\"sort\":{x}}"
  | .const n us => do
    const n
    let x ← name n
    let v ← us.mapM level
    new (.const x v) fun i => pure s!"\{\"const\":\{\"name\":{x},\"us\":{nums v}},\"ie\":{i}}"
  | .app f a => do let x ← expr f; let y ← expr a; new (.app x y) fun i => pure s!"\{\"app\":\{\"arg\":{y},\"fn\":{x}},\"ie\":{i}}"
  | .lam n t b h => do
    let x ← expr t; let y ← expr b
    new (.lam x y) fun i => do let m ← name n; pure s!"\{\"ie\":{i},\"lam\":\{\"binderInfo\":\"{bi h}\",\"body\":{y},\"name\":{m},\"type\":{x}}}"
  | .forallE n t b h => do
    let x ← expr t; let y ← expr b
    new (.pi x y) fun i => do let m ← name n; pure s!"\{\"forallE\":\{\"binderInfo\":\"{bi h}\",\"body\":{y},\"name\":{m},\"type\":{x}},\"ie\":{i}}"
  | .letE n t v b d => do
    let x ← expr t; let y ← expr v; let z ← expr b
    new (.lets x y z) fun i => do let m ← name n; pure s!"\{\"ie\":{i},\"letE\":\{\"body\":{z},\"name\":{m},\"nondep\":{d},\"type\":{x},\"value\":{y}}}"
  | .proj n j s => do
    const n
    let x ← expr s
    let m ← name n
    new (.proj m j x) fun i => pure s!"\{\"ie\":{i},\"proj\":\{\"idx\":{j},\"struct\":{x},\"typeName\":{m}}}"
  | .lit (.natVal k) => do const ``Nat; new (.nat k) fun i => pure s!"\{\"ie\":{i},\"natVal\":\"{natStr k}\"}"
  | .lit (.strVal s) => do
    for n in [``Nat, ``Char, ``Char.ofNat, ``List, ``String, ``String.ofList] do const n
    new (.str s) fun i => pure s!"\{\"ie\":{i},\"strVal\":{(Json.str s).compress}}"
  | .mdata _ b => do let i ← expr b; c.ex.modify (·.insert (addr e) i); return i
  | .fvar _ | .mvar _ => throw <| IO.userError "a term holds a free variable"

/-- the record of a constant with everything that it needs in front of it -/
partial def const (n : Name) : M Unit := do
  let c ← read
  if (← c.done.get).contains n then return
  let (ci, home) ← match c.own[n]? with | some x => pure x | none => (c.src.get n : IO (ConstantInfo × Name))
  c.done.modify (·.insert n)
  let old ← c.src.cur.get
  unless home.isAnonymous do c.src.cur.set home
  record n ci home (c.own.contains n)
  c.src.cur.set old

partial def record (n : Name) (ci : ConstantInfo) (home : Name) (own : Bool) : M Unit := do
  let c ← read
  let mark (a : Name) : M Unit := if c.own.contains a then c.wrote.modify (·.insert a) else pure ()
  let count : M Unit := do mark n; c.tot.modify (· + 1); c.cnt.modify fun (a, b, d, e) => if own then (a + 1, b, d, e) else (a, b, d + 1, e)
  if ci.isUnsafe || ci.isPartial then c.cnt.modify fun (a, b, d, e) => (a, b, d, e + 1); return
  match ci with
  | .thmInfo v => do
    let t ← expr v.type
    if own || c.full || c.keep.contains n then
      let val ← if c.cut && own then do
          -- everything that the proof names stands in the file before the cutting, so the cutting asks opened files only
          for u in Logic.names v.value do const u
          let env := c.src.env
          let lz ← c.src.lz.get
          let (e, aux) := Logic.cutRun (fun m => ((c.own[m]?).map (·.1)).orElse fun _ => ((lz[m]?).map (·.1)).orElse fun _ => env.bind (·.find? m)) (cutSalt ++ n) v.levelParams v.type v.value
          let isLib (m : Name) : Bool := (env.bind (·.find? m)).isSome
          let isFun (m : Name) : Bool := match ((c.own[m]?).map (·.1)).orElse fun _ => (lz[m]?).map (·.1) with | some x => x.type.consumeMData.isForall | none => false
          let hd := aux.map fun a => Logic.head isLib isFun a.type
          let taken := aux.any fun a => c.own.contains a.name || lz.contains a.name
          if aux.isEmpty || taken then pure v.value
          else
            for a in aux do
              let ta ← expr a.type; let ma ← name a.name; let la ← a.levelParams.mapM name
              line s!"\{\"axiom\":\{\"isUnsafe\":false,\"levelParams\":{nums la},\"name\":{ma},\"type\":{ta}}}"
              c.done.modify (·.insert a.name); c.tot.modify (· + 1)
            c.cuts.modify (·.push (home, n, aux.map fun a => Logic.num a.type))
            for h in hd do c.heads.modify fun q => q.alter h fun o => match o with | some (k, m) => some (k + 1, m) | none => some (1, home)
            c.made.modify fun q => aux.foldl (fun q a => q.push a.type) (q.push e)
            pure e
        else pure v.value
      let x ← expr val; let m ← name n; let l ← v.levelParams.mapM name; let a ← v.all.mapM name
      line s!"\{\"thm\":\{\"all\":{nums a},\"levelParams\":{nums l},\"name\":{m},\"type\":{t},\"value\":{x}}}"
      count
    else
      let m ← name n; let l ← v.levelParams.mapM name
      line s!"\{\"axiom\":\{\"isUnsafe\":false,\"levelParams\":{nums l},\"name\":{m},\"type\":{t}}}"
      c.cnt.modify fun (a, b, d, e) => (a, b + 1, d, e); c.tot.modify (· + 1)
      c.need.modify (·.push (n, home))
  | .axiomInfo v => do
    let t ← expr v.type; let m ← name n; let l ← v.levelParams.mapM name
    line s!"\{\"axiom\":\{\"isUnsafe\":false,\"levelParams\":{nums l},\"name\":{m},\"type\":{t}}}"
    c.axs.modify (·.push n)
    count
  | .defnInfo v => do
    let t ← expr v.type
    if c.thin > 0 && !own && Logic.large v.value c.thin then
      let m ← name n; let l ← v.levelParams.mapM name
      line s!"\{\"axiom\":\{\"isUnsafe\":false,\"levelParams\":{nums l},\"name\":{m},\"type\":{t}}}"
      c.thins.modify (·.push (home, n)); count
      return
    let x ← expr v.value; let m ← name n; let l ← v.levelParams.mapM name; let a ← v.all.mapM name
    let h := match v.hints with | .opaque => "\"opaque\"" | .abbrev => "\"abbrev\"" | .regular k => s!"\{\"regular\":{k}}"
    let s := match v.safety with | .safe => "safe" | .partial => "partial" | .unsafe => "unsafe"
    line s!"\{\"def\":\{\"all\":{nums a},\"hints\":{h},\"levelParams\":{nums l},\"name\":{m},\"safety\":\"{s}\",\"type\":{t},\"value\":{x}}}"
    count
  | .opaqueInfo v => do
    let t ← expr v.type; let x ← expr v.value; let m ← name n; let l ← v.levelParams.mapM name; let a ← v.all.mapM name
    line s!"\{\"opaque\":\{\"all\":{nums a},\"isUnsafe\":false,\"levelParams\":{nums l},\"name\":{m},\"type\":{t},\"value\":{x}}}"
    count
  | .quotInfo v => do
    const ``Eq
    let t ← expr v.type; let m ← name n; let l ← v.levelParams.mapM name
    let k := match v.kind with | .type => "type" | .ctor => "ctor" | .lift => "lift" | .ind => "ind"
    line s!"\{\"quot\":\{\"kind\":\"{k}\",\"levelParams\":{nums l},\"name\":{m},\"type\":{t}}}"
    count
    for q in [``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind] do const q
  | .ctorInfo v => do c.done.modify (·.erase n); const v.induct
  | .recInfo v => do c.done.modify (·.erase n); const v.all.head!
  | .inductInfo v => do
    let T ← v.all.mapM fun a => getI c a
    let C ← (T.flatMap (·.ctors)).mapM fun a => getC c a
    let R ← (v.all.map mkRecName ++ (List.range v.numNested).map fun i => Name.str v.all.head! s!"rec_{i + 1}").mapM fun a => getR c a
    for a in v.all ++ C.map (·.name) ++ R.map (·.name) do c.done.modify (·.insert a)
    let b (x : Bool) := toString x
    let t ← T.mapM fun x => do
      let y ← expr x.type; let m ← name x.name; let l ← x.levelParams.mapM name; let a ← x.all.mapM name; let k ← x.ctors.mapM name
      pure s!"\{\"all\":{nums a},\"ctors\":{nums k},\"isRec\":{b x.isRec},\"isReflexive\":{b x.isReflexive},\"isUnsafe\":false,\"levelParams\":{nums l},\"name\":{m},\"numIndices\":{x.numIndices},\"numNested\":{x.numNested},\"numParams\":{x.numParams},\"type\":{y}}"
    let k ← C.mapM fun x => do
      let y ← expr x.type; let m ← name x.name; let l ← x.levelParams.mapM name; let i ← name x.induct
      pure s!"\{\"cidx\":{x.cidx},\"induct\":{i},\"isUnsafe\":false,\"levelParams\":{nums l},\"name\":{m},\"numFields\":{x.numFields},\"numParams\":{x.numParams},\"type\":{y}}"
    let r ← R.mapM fun x => do
      let y ← expr x.type; let m ← name x.name; let l ← x.levelParams.mapM name; let a ← x.all.mapM name
      let u ← x.rules.mapM fun z => do let q ← name z.ctor; let w ← expr z.rhs; pure s!"\{\"ctor\":{q},\"nfields\":{z.nfields},\"rhs\":{w}}"
      pure s!"\{\"all\":{nums a},\"isUnsafe\":false,\"k\":{b x.k},\"levelParams\":{nums l},\"name\":{m},\"numIndices\":{x.numIndices},\"numMinors\":{x.numMinors},\"numMotives\":{x.numMotives},\"numParams\":{x.numParams},\"rules\":[{",".intercalate u}],\"type\":{y}}"
    let j := ",".intercalate
    line s!"\{\"inductive\":\{\"ctors\":[{j k}],\"recs\":[{j r}],\"types\":[{j t}]}}"
    for a in v.all ++ C.map (·.name) ++ R.map (·.name) do mark a
    count; c.tot.modify (· + (T.length + C.length + R.length - 1))
end

def kind (x : ConstantInfo) : String :=
  if x.isUnsafe || x.isPartial then "left_out" else match x with
  | .thmInfo _ => "thm" | .defnInfo _ => "def" | .opaqueInfo _ => "opaque" | .axiomInfo _ => "axiom" | .inductInfo _ => "inductive" | .ctorInfo _ => "ctor" | .recInfo _ => "rec" | .quotInfo _ => "quot"

def meta_ : String := s!"\{\"meta\":\{\"exporter\":\{\"name\":\"slice\",\"version\":\"6\"},\"format\":\{\"version\":\"3.1.0\"},\"lean\":\{\"githash\":\"{Lean.githash}\",\"version\":\"{Lean.versionString}\"}}}"

/-- one export file: the constants `l`, those of `own` (with their contents and modules) complete, what they need in front of them -/
def write (src : Src) (own : Array (ConstantInfo × Name)) (l : Array Name) (keep : HashSet Name) (full : Bool) (o : System.FilePath) (cut : Bool := false) (thin : Nat := 0) (most : Nat := 0) (mods : Array Name := #[]) : IO String := do
  let h ← IO.FS.Handle.mk o .write
  let c : Ctx := {
    src, own := own.foldl (fun m x => m.insert x.1.name x) {}, keep, full, out := some h
    nm := ← IO.mkRef {(.anonymous, 0)}, lv := ← IO.mkRef {(.zero, 0)}, ex := ← IO.mkRef {}, made := ← IO.mkRef #[], heads := ← IO.mkRef {}, wrote := ← IO.mkRef {}, axs := ← IO.mkRef #[], ky := ← IO.mkRef {}, done := ← IO.mkRef {}, cnt := ← IO.mkRef (0, 0, 0, 0), need := ← IO.mkRef #[], cut, cuts := ← IO.mkRef #[], tot := ← IO.mkRef 0, thin, thins := ← IO.mkRef #[], most }
  if c.own.size != own.size then throw <| IO.userError s!"a constant stands twice among the constants under test: {own.size} records, {c.own.size} names"
  let act : M Unit := do
    line meta_
    for n in l do const n
  act.run c
  h.flush
  -- a constant under test does not stand in the library too, and no name in this slice has two contents among the opened files
  let tw ← src.two.get
  unless tw.isEmpty do
    for a in ← c.done.get do if let some (x, y) := tw[a]? then throw <| IO.userError s!"the name {a} has two contents, in the modules {x} and {y}"
  if let some e := src.env then
    for (x, m) in own do if (e.getModuleIdx? m).isNone && (e.find? x.name).isSome then throw <| IO.userError s!"the constant {x.name} of the module {m} stands in the library too"
  -- nothing under test is missing: every constant of the modules that is not unsafe or partial has its record
  let w ← c.wrote.get
  for (x, m) in own do
    unless x.isUnsafe || x.isPartial || w.contains x.name do throw <| IO.userError s!"the constant {x.name} of the module {m} has no record of its own"
  if !own.isEmpty || !mods.isEmpty then
    IO.FS.writeFile (o.withExtension "ax") (String.join ((← c.axs.get).toList.map fun a => writeName a ++ "\n"))
    let h ← IO.FS.Handle.mk (o.withExtension "need") .write
    for (n, m) in ← c.need.get do
      let m ← if m.isAnonymous then src.home n else pure m
      h.putStrLn (writeName m ++ "\t" ++ writeName n)
    h.flush
    IO.FS.writeFile (o.withExtension "own") (String.join (own.toList.map fun x => kind x.1 ++ "\t" ++ writeName x.1.name ++ "\n"))
    let hh ← IO.FS.Handle.mk (o.withExtension "heads") .write
    for ((a, bs), (k, m)) in (← c.heads.get).toList do hh.putStrLn s!"{writeName a}\t{" ".intercalate (bs.toList.map writeName)}\t{k}\t{writeName m}"
    hh.flush
    -- names that look like those of the axioms that the cutting makes
    IO.FS.writeFile (o.withExtension "odd") (String.join ((own.filter fun x => x.1.name.components.any fun p => (p.toString (escape := false)).startsWith "cut " || p == `cut).toList.map fun x => writeName x.2 ++ "\t" ++ writeName x.1.name ++ "\n"))
    -- one line a module, in the order of the slice
    let q ← c.cuts.get
    let eq : HashMap Name Nat := q.foldl (fun h (m, _, a) => h.insert m (h.getD m 0 + a.size)) {}
    let hm ← IO.FS.Handle.mk (o.withExtension "mods") .write
    let mut ms : Array Name := mods
    let mut t : HashMap Name (Nat × Nat × Nat × Nat × Nat) := {}
    for (x, m) in own do
      unless ms.contains m do ms := ms.push m
      let (a, l, th, de, ax) := t.getD m (0, 0, 0, 0, 0)
      let left := x.isUnsafe || x.isPartial
      t := t.insert m (a + 1, if left then l + 1 else l, match x with | .thmInfo _ => th + 1 | _ => th, match x with | .defnInfo _ => if left then de else de + 1 | _ => de, match x with | .axiomInfo _ => ax + 1 | _ => ax)
    for m in ms do
      let (a, l, th, de, ax) := t.getD m (0, 0, 0, 0, 0)
      hm.putStrLn s!"{writeName m}\t{a}\t{l}\t{th}\t{de}\t{ax}\t{eq.getD m 0}"
    hm.flush
    if thin > 0 then
      let h ← IO.FS.Handle.mk (o.withExtension "thin") .write
      for (m, n) in ← c.thins.get do h.putStrLn (writeName m ++ "\t" ++ writeName n)
      h.flush
    if cut then
      let h ← IO.FS.Handle.mk (o.withExtension "cuts") .write
      for (m, n, a) in ← c.cuts.get do h.putStrLn (writeName m ++ "\t" ++ writeName n ++ "\t" ++ " ".intercalate (a.toList.map toString))
      h.flush
  let (a, b, d, e) ← c.cnt.get
  return s!"in all {← c.tot.get} constants for the kernel, equations left {(← c.cuts.get).foldl (fun k x => k + x.2.2.size) 0}, definitions by their type only {(← c.thins.get).size}, constants asked for {l.size}, records of own constants {a}, statements of other theorems {b}, other records {d}, unsafe or partial left out {e}, terms {(← c.ky.get).size}, names {(← c.nm.get).size}"

/-- constants that a term names, terms that hold a literal need the constants of `const` -/
def uses (e : Expr) (acc : HashSet Name) (_ : IO.Ref (HashSet Expr)) : IO (HashSet Name) := return (Logic.names e).foldl (·.insert ·) acc

/-- the constants that a constant needs, `proof`: the proof of a theorem too -/
def needs (x : ConstantInfo) (proof : Bool) : IO (Array Name) := do
  let seen ← IO.mkRef {}
  let mut s ← uses x.type {} seen
  match x with
  | .thmInfo v => if proof then s ← uses v.value s seen
  | .defnInfo v => s ← uses v.value s seen
  | .opaqueInfo v => s ← uses v.value s seen
  | .quotInfo _ => s := [``Eq, ``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind].foldl (·.insert ·) s
  | .ctorInfo v => s := s.insert v.induct
  | .recInfo v => s := v.all.foldl (·.insert ·) s; for r in v.rules do s ← uses r.rhs s seen
  | .inductInfo v => s := (v.all ++ v.ctors ++ v.all.map mkRecName ++ (List.range v.numNested).map fun i => Name.str v.all.head! s!"rec_{i + 1}").foldl (·.insert ·) s
  | .axiomInfo _ => pure ()
  return s.toArray

/-- the walk through the proofs, module by module. All names in it are copies, so files can be closed between two modules -/
structure Walk where
  src : Src
  /-- theorems of these modules are not opened -/
  stop : Name → Bool
  /-- modules under test as a whole -/
  whole : HashSet Name
  goals : HashSet Name
  /-- constant -> module, `anonymous` when it is loaded as a whole -/
  seen : IO.Ref (HashMap Name Name)
  /-- needed theorems, module by module, and the modules in the order in which they were met -/
  own : IO.Ref (HashMap Name (Array Name))
  order : IO.Ref (Array Name)
  /-- theorems whose proofs wait, and their modules -/
  pend : IO.Ref (HashMap Name (Array Name))
  stack : IO.Ref (Array Name)
  /-- statements at the border: module, name -/
  edge : IO.Ref (Array (Name × Name))
  /-- module -> modules that it mentions, only those opened one by one -/
  use : IO.Ref (HashMap Name (HashSet Name))

def Walk.arrow (w : Walk) (m h : Name) : IO Unit :=
  unless h.isAnonymous || m.isAnonymous || h == m do w.use.modify fun u => u.alter m fun o => some ((o.getD {}).insert h)

/-- a constant that is met for the first time. The result: it has to be looked at now (a needed theorem waits until its module has its turn) -/
def Walk.meet (w : Walk) (n : Name) : IO (Option (ConstantInfo × Name)) := do
  let (x, h) ← w.src.get n
  w.seen.modify (·.insert n h)
  if x.isUnsafe || x.isPartial || w.whole.contains h then return none
  let .thmInfo _ := x | return some (x, h)
  let q ← if h.isAnonymous then w.src.home n else pure h
  if w.whole.contains q then return none
  if w.stop q && !w.goals.contains n then w.edge.modify (·.push (q, n)); return some (x, h)
  let add (u : HashMap Name (Array Name)) := u.alter q fun o => some ((o.getD #[]).push n)
  unless (← w.own.get).contains q do w.order.modify (·.push q)
  w.own.modify add
  unless (← w.pend.get).contains q do w.stack.modify (·.push q)
  w.pend.modify add
  return none

/-- the proofs that wait in the module `m`, or all its constants, with all definitions and statements below them. Nothing of an opened file stays in the result -/
@[noinline] def Walk.visit (w : Walk) (m : Name) (all : Bool) : IO Unit := do
  let l : HashSet Name := ((← w.pend.get)[m]?.getD #[]).foldl (·.insert ·) {}
  w.pend.modify (·.erase m)
  let h := if w.src.inBase m then .anonymous else m
  let mut st : Array (ConstantInfo × Name × Bool) := #[]
  let f0 ← w.src.cntF.get
  let b0 ← w.src.bytes.get
  w.src.vis.set (← w.src.intern m)
  for x in ← w.src.ownOf m do
    if all then unless (← w.seen.get).contains x.name do let n ← w.src.intern x.name; w.seen.modify (·.insert n h)
    if all && !(x.isUnsafe || x.isPartial) || l.contains x.name then st := st.push (x, h, true)
  repeat
    let some (x, h, proof) := st.back? | break
    st := st.pop
    if w.src.heavy > 0 && (← w.src.cntF.get) - f0 > (if w.src.top.contains m then 10 * w.src.heavy else w.src.heavy) || w.src.heavy > 0 && !w.src.top.contains m && (← w.src.bytes.get) - b0 > 3000000000 then
      if let some o := w.src.lost then o.putStrLn (s!"HEAVY\t{writeName m}\t{(← w.src.cntF.get) - f0} files {((← w.src.bytes.get) - b0) / 1000000} MB"); o.flush
      break
    for y in ← needs x proof do
      if let some q := (← w.seen.get)[y]? then w.arrow h q
      else
        w.src.cur.set h
        let y ← w.src.intern y
        if let some (z, q) ← w.meet y then st := st.push (z, q, false)
        w.arrow h ((← w.seen.get)[y]?.getD .anonymous)

def Walk.run (w : Walk) : IO Unit := do
  repeat
    w.src.tidy
    let some m := (← w.stack.get).back? | break
    w.stack.modify (·.pop)
    w.visit m false

/-- the modules in an order in which a module stands behind everything that it mentions, also through others -/
def inOrder (use : HashMap Name (HashSet Name)) (l : Array Name) : Array Name := Id.run do
  let mut done : HashSet Name := {}; let mut out : Array Name := #[]
  for m in l do
    let mut st : Array (Name × Bool) := #[(m, false)]
    repeat
      let some (a, leave) := st.back? | break
      st := st.pop
      if leave then out := out.push a
      else if !done.contains a then
        done := done.insert a
        st := st.push (a, true)
        for b in use[a]?.getD {} do unless done.contains b do st := st.push (b, false)
  return out

/-- one slice to be written: modules, for each the theorems under test (none: everything that it declares) -/
structure Job where
  file : String
  mods : Array (Name × Option (Array Name))

@[noinline] def Job.write (src : Src) (j : Job) (dir : String) (keep : HashSet Name) (full : Bool) (cut : Bool := false) (thin : Nat := 0) (most : Nat := 0) : IO String := do
  let mut own : Array (ConstantInfo × Name) := #[]
  for (m, o) in j.mods do
    let cs ← src.ownOf m
    match o with
    | none => own := own ++ cs.map fun x => (x, m)
    | some o =>
      let s : HashSet Name := o.foldl (·.insert ·) {}
      let l := cs.filter fun x => s.contains x.name
      if l.size != s.size then throw <| IO.userError s!"{j.file}: {s.size} theorems of {m} are asked for, the module declares {l.size} of them"
      own := own ++ l.map fun x => (x, m)
  _root_.write src own (own.map (·.1.name)) keep full s!"{dir}/{j.file}.ndjson" cut thin most (← j.mods.mapM fun x => src.intern x.1)

/-- up to `g` modules in one slice, a slice does not need more than `keepopen` files. A constant that two modules prove (Lean allows it for equal statements) begins a new slice, so both proofs are written -/
def groups (src : Src) (g : Nat) (use : HashMap Name (HashSet Name)) (l : Array (Name × Option (Array Name))) : IO (Array Job) := do
  let mut J : Array Job := #[]; let mut mods : Array (Name × Option (Array Name)) := #[]; let mut set : HashSet Name := {}; let mut files := 0
  let job (mods : Array (Name × Option (Array Name))) : Job := { file := ((mods[0]!.1.toString (escape := false)).replace "/" "_") ++ (if mods.size > 1 then s!"+{mods.size - 1}" else ""), mods }
  for (m, o) in l do
    let c ← match o with
      | some c => pure c
      | none => if g == 1 then pure #[] else (← src.ownOf m).mapM fun x => src.intern x.name
    let f := 1 + (use[m]?.getD {}).size
    if !mods.isEmpty && (mods.size == g || files + f > src.keepopen || c.any set.contains) then
      J := J.push (job mods); mods := #[]; set := {}; files := 0
    mods := mods.push (m, o); files := files + f
    if g > 1 then set := c.foldl (·.insert ·) set
    src.tidy
  if !mods.isEmpty then J := J.push (job mods)
  return J

/-- arguments and lines of `@FILE`, cut at the tabs -/
def rows (l : List String) : IO (Array (Array String)) := do
  let mut a := #[]
  for r in l do
    if r.startsWith "@" then
      for x in ← IO.FS.lines (r.drop 1).toString do
        let x := x.trimAscii.toString
        if x != "" && !x.startsWith "# " then a := a.push (x.splitOn "\t").toArray
    else a := a.push #[r]
  return a
/-- modules: the first column -/
def modulesOf (l : List String) : IO (Array Name) := return (← rows l).map fun r => readName r[0]!
/-- constants with their modules: `name`, `module TAB name`, or `digest TAB name` as in the lists of join.py -/
def namesOf (l : List String) : IO (Array (Name × Name)) := return (← rows l).map fun r =>
  match r[1]? with
  | some n => (readName n, if r[0]!.length == 64 && r[0]!.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f') then .anonymous else readName r[0]!)
  | none => (readName r[0]!, .anonymous)

def libs : List Name := [`Init, `Std, `Lean, `Lake, `Batteries, `Mathlib, `Aesop, `Qq, `ProofWidgets, `Plausible, `ImportGraph, `LeanSearchClient]

/-- the modules of a slice in as few heaps as this simple way finds, no heap with two modules that declare the same constant -/
@[noinline] def apart (src : Src) (ms : Array Name) : IO (Array (Array Name)) := do
  let mut H : Array (Array Name × HashSet Name) := #[]
  for m in ms do
    let ns ← (← src.ownOf m).mapM fun x => src.intern x.name
    let mut k := 0
    while k < H.size && ns.any (H[k]!.2.contains ·) do k := k + 1
    if k == H.size then H := H.push (#[], {})
    H := H.modify k fun (a, s) => (a.push m, ns.foldl (·.insert ·) s)
  return H.map (·.1)

def main (args : List String) : IO UInt32 := do
  let use := do IO.eprintln "slice proof|each|prove|write|one|list OUT [--from=TOP] [--lazy [--base=M] [--files=TABLE]] ARGUMENTS   (see the head of Slice.lean)"; return (2 : UInt32)
  let (cmd :: out :: rest) := args | return ← use
  if !["proof", "each", "prove", "write", "one", "list"].contains cmd then return ← use
  let opts (p : String) := rest.filterMap fun a => if a.startsWith p then some (a.drop p.length).toString else none
  let num (p : String) (d : Nat) := ((opts p).head?.bind (·.toNat?)).getD d
  let plain := rest.filter (!·.startsWith "--"); let has (o : String) := rest.contains o
  for a in rest do
    if a.startsWith "--" && !(["--lazy", "--full", "--stoplib", "--all", "--plan", "--skip", "--cut", "--noorder"].contains a || ["--from=", "--base=", "--files=", "--index=", "--ask=", "--thin=", "--jobs=", "--maxterms=", "--lost=", "--heavy=", "--goal=", "--go=", "--stop=", "--only=", "--keep=", "--part=", "--group=", "--keepopen=", "--limit="].any fun p => a.startsWith p) then
      IO.eprintln s!"unknown option {a}"; return ← use
  let set (l : Array (Name × Name)) : HashSet Name := l.foldl (fun s x => s.insert x.1) {}
  let keep := set (← namesOf (opts "--keep=")); let only := set (← namesOf (opts "--only="))
  let goals ← namesOf (if cmd == "prove" then plain else opts "--goal=")
  let stopArgs := (← rows (opts "--stop=")).map (·[0]!)
  let pats := (stopArgs.filter (·.endsWith "*")).map fun s => (s.dropEnd 1).toString
  let stops : HashSet Name := ((stopArgs.filter (!·.endsWith "*")).toList.map readName ++ if has "--stoplib" then libs else []).foldl (·.insert ·) {}
  let go : HashSet Name := (← modulesOf (opts "--go=")).foldl (·.insert ·) {}
  let full := has "--full"; let lazy := has "--lazy"; let top ← modulesOf (opts "--from="); let base ← modulesOf (opts "--base=")
  let jobRows ← rows (opts "--jobs=")
  let mut ms ← if !jobRows.isEmpty then pure (jobRows.map fun r => readName (r[1]?.getD "")) else if ["each", "one", "list"].contains cmd then modulesOf plain else pure #[]
  let (k0, k1) := match (opts "--part=").head?.map (·.splitOn "/") with | some [a, b] => (a.toNat?.getD 0, max 1 (b.toNat?.getD 1)) | _ => (0, 1)
  if (["proof", "prove"].contains cmd && goals.isEmpty) || (["each", "one", "list"].contains cmd && ms.isEmpty && !has "--all") || (has "--all" && (lazy || top.isEmpty)) then return ← use
  if !lazy && top.isEmpty && ["proof", "prove", "write"].contains cmd then IO.eprintln "give --from=TOP or --lazy"; return 2
  initSearchPath (← findSysroot)
  let imp (l : Array Name) : IO Environment := importModules (l.map fun m => { module := m }) {} (trustLevel := 1024)
  let env ← if lazy then (if base.isEmpty then pure none else some <$> imp base) else some <$> imp (if top.isEmpty then ms else top)
  let dir := ["proof", "each", "prove", "write"].contains cmd
  if dir then IO.FS.createDirAll out
  let log ← if dir && lazy then some <$> IO.FS.Handle.mk (out ++ (if cmd != "write" then "/FILES.tsv" else s!"/FILES.{k0}.tsv")) .write else pure none
  let mut idx : HashMap UInt64 Name := {}
  for f in opts "--index=" do
    let h ← IO.FS.Handle.mk f .read
    repeat
      let l ← h.getLine
      if l.isEmpty then break
      let [m, ns] := (l.trimAscii.toString.splitOn "\t") | continue
      let m := readName m
      for x in ns.splitOn " " do idx := idx.insert x.hash m
  if !idx.isEmpty then IO.eprintln s!"index: {idx.size} constants"
  let lost ← match (opts "--lost=").head? with | some f => some <$> IO.FS.Handle.mk f .write | none => pure none
  if lost.isSome && !has "--plan" then IO.eprintln "--lost only with --plan"; return 2
  let ask ← match (opts "--ask=").head? with
    | some c =>
      let p ← IO.Process.spawn { cmd := "/bin/sh", args := #["-c", c], stdin := .piped, stdout := .piped }
      pure (some (p.stdin, p.stdout))
    | none => pure none
  let src : Src := {
    env, top, table := (← rows (opts "--files=")).foldl (fun h r => h.insert (readName r[0]!) (System.FilePath.mk (r[1]?.getD ""))) {}
    lz := ← IO.mkRef {}, opened := ← IO.mkRef {}, regs := ← IO.mkRef #[], wait := ← IO.mkRef {}, queue := ← IO.mkRef {}, last := ← IO.mkRef #[], cur := ← IO.mkRef .anonymous, names := ← IO.mkRef {}, norm := ← IO.mkRef {}
    cntF := ← IO.mkRef 0, log, limit := num "--limit=" 50000, keepopen := num "--keepopen=" 20000, skip := has "--skip", idx, lost, heavy := num "--heavy=" 0, bytes := ← IO.mkRef 0, vis := ← IO.mkRef .anonymous, ask, two := ← IO.mkRef {} }
  for t in top do src.push t (1 <<< 40)
  if dir && cmd != "write" then if let some e := env then
    let h ← IO.FS.Handle.mk (out ++ "/BASE.tsv") .write
    for m in e.header.moduleNames do h.putStrLn (writeName m ++ "\t" ++ (← findOLean m).toString)
    h.flush
  if has "--all" then if let some e := env then ms := e.header.moduleNames
  if cmd == "list" || cmd == "one" then
    let mut all : Array (ConstantInfo × Name) := #[]
    for m in ms do for x in ← src.ownOf m do if only.isEmpty || only.contains x.name then all := all.push (x, m)
    for n in only do unless all.any (·.1.name == n) do IO.eprintln s!"{n} is not declared in these modules"; return 1
    let r ← write src (if cmd == "one" then all else #[]) (all.map (·.1.name)) keep full out
    IO.println s!"{out}: {r}"
    return 0
  let index (m : Name) : Nat := match env.bind (·.getModuleIdx? m) with | some i => i.toNat | none => 1 <<< 40
  let g := max 1 (num "--group=" 1)
  let mut J : Array Job := #[]
  if cmd == "write" then
    for r in ← rows ["@" ++ out ++ "/PLAN.tsv"] do
      let #[f, m, n] := r | throw <| IO.userError s!"PLAN.tsv: {r}"
      let m := readName m; let all := n == "*"; let n := readName n
      if (J.back?.map (·.file)) != some f then J := J.push { file := f, mods := #[] }
      J := J.modify (J.size - 1) fun j =>
        if (j.mods.back?.map (·.1)) == some m then { j with mods := j.mods.modify (j.mods.size - 1) fun (m, o) => (m, o.map (·.push n)) }
        else { j with mods := j.mods.push (m, if all then none else some #[n]) }
  else
    let w : Walk := {
      src, whole := ms.foldl (·.insert ·) {}, goals := set goals, seen := ← IO.mkRef {}, pend := ← IO.mkRef {}, stack := ← IO.mkRef #[], own := ← IO.mkRef {}, order := ← IO.mkRef #[], edge := ← IO.mkRef #[], use := ← IO.mkRef {}
      stop := fun m => Id.run do
        if cmd == "each" then return true
        if !go.isEmpty && !go.contains m then return true
        if !pats.isEmpty then
          let s := writeName m
          if pats.any fun p => s.startsWith p then return true
        let mut p := m
        while !p.isAnonymous do if stops.contains p then return true else p := p.getPrefix
        return false }
    if cmd == "each" then
      -- the order matters only when several modules go into one slice
      if lazy && g > 1 && !has "--noorder" then
        for m in ms do w.visit m true; src.tidy
    else if cmd == "proof" then
      for (n, m) in goals.reverse do
        src.cur.set (← src.intern m)
        if (← w.meet (← src.intern n)).isSome then IO.eprintln s!"{n} is no theorem"; return 1
        src.tidy
      w.run
    else
      for (n, m) in goals do
        let q ← if m.isAnonymous then src.home n else pure m
        let q ← src.intern q
        unless (← w.own.get).contains q do w.order.modify (·.push q)
        w.own.modify fun u => u.alter q fun o => some ((o.getD #[]).push n)
        src.tidy
    let use ← w.use.get; let own ← w.own.get
    let l ← if cmd == "each" then pure ms else w.order.get
    let (a, b) := l.partition fun m => index m < (1 <<< 40)
    let l := if g == 1 && cmd != "proof" then l else
      let set : HashSet Name := b.foldl (·.insert ·) {}
      a.qsort (fun x y => index x < index y) ++ (inOrder use b).filter set.contains
    J ← if jobRows.isEmpty then groups src g use (l.map fun m => (m, if cmd == "each" then none else some (own[m]?.getD #[]))) else
      pure <| jobRows.foldl (init := #[]) fun J r =>
        let f := r[0]!; let m := readName (r[1]?.getD "")
        if (J.back?.map (·.file)) == some f then J.modify (J.size - 1) fun j => { j with mods := j.mods.push (m, none) } else J.push { file := f, mods := #[(m, none)] }
    let h ← IO.FS.Handle.mk (out ++ "/PLAN.tsv") .write
    for j in J do for (m, o) in j.mods do
      match o with
      | none => h.putStrLn s!"{j.file}\t{writeName m}\t*"
      | some l => for n in l do h.putStrLn s!"{j.file}\t{writeName m}\t{writeName n}"
    h.flush
    if cmd == "proof" then
      let e ← w.edge.get
      let h ← IO.FS.Handle.mk (out ++ "/EDGE.tsv") .write
      for (m, n) in e do h.putStrLn (writeName m ++ "\t" ++ writeName n)
      h.flush
      IO.println s!"proof of {goals.map (·.1)}: {(← w.seen.get).size} constants, {own.fold (fun k _ v => k + v.size) 0} theorems in {l.size} modules, {e.size} statements at the border (EDGE.tsv), {J.size} slices (PLAN.tsv), files opened {← src.cntF.get}"
    else IO.println s!"{l.size} modules, {J.size} slices (PLAN.tsv)"
    if has "--plan" then return 0
    src.tidy
  let mut k := 0
  for h : i in [0:J.size] do
    if i % k1 != k0 then continue
    if jobRows.isEmpty then
      let r ← J[i].write src out keep full (has "--cut") (num "--thin=" 0) (num "--maxterms=" 0)
      IO.println s!"{J[i].file}\t{r}"
    else
      let hs ← try apart src (J[i].mods.map (·.1)) catch e =>
        IO.println s!"{J[i].file}\tFAILED {e}"
        pure #[]
      for h2 : a in [0:hs.size] do
        let f := if hs.size == 1 then J[i].file else s!"{J[i].file}~{a}"
        if hs.size > 1 then IO.FS.writeFile s!"{out}/{f}.list" (String.join (hs[a].toList.map fun m => writeName m ++ "\n"))
        let j : Job := { file := f, mods := hs[a].map fun m => (m, none) }
        let r ← try j.write src out keep full (has "--cut") (num "--thin=" 0) (num "--maxterms=" 0) catch e =>
          IO.FS.writeFile s!"{out}/{f}.ndjson" ""
          pure s!"FAILED {e}"
        IO.println s!"{f}\t{r}"
        (← IO.getStdout).flush
    (← IO.getStdout).flush
    k := k + 1
    src.tidy
  if let some h := log then h.flush
  IO.println s!"slices {k} of {J.size}, files opened one by one {← src.cntF.get}{if base.isEmpty then "" else s!", loaded before {base}"}"
  return 0
