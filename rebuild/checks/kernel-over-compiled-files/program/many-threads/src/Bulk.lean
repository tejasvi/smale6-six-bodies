import Lean
import Lean.Replay
/-!
# Bulk: kernel replay of many modules in one process
The common imports are loaded once. Every module of the list is read from its olean, every constant of it goes through `Lean.Kernel.Environment.replay` (the function of `leanchecker`, see `kernel` for what is added) in a copy of the loaded environment, then the copy and the file are dropped.
Imports of a module that are not among the common ones are read as data. The constants of them that the module needs are added WITHOUT a check: each of these modules must have a line of its own. The common modules get their lines from `--chain`.
-/
open Lean
namespace Bulk
/-- `verdict.py` takes no lines of another version -/
def version := "BULK_v2L6"
/-- NOSHA in the environment: files that are only read as data are taken without their sha256 and without the walk through their bytes. Its value names the folders, separated by `:`, below which such a file may lie; a file from elsewhere stops the module, unless the lists of the call name it (value 1: only the lists). Only for a run in which every file has a line of its own, and with a look behind it at the change times of ALL files of these folders and lists: none after the EARLIEST start among the lines `#run` of the result -/
initialize nosha : Option (List String) ← return (← IO.getEnv "NOSHA").map fun v => if v == "1" then [] else (v.splitOn ":").filter (!·.isEmpty) |>.map fun d => if d.endsWith "/" then d else d ++ "/"
/-- PT in the environment: threads for ONE module (`inPieces`, `okAll`, `cutAll`). Without it, or with 1, every module goes the way it went in BULK_v2L5 -/
initialize pt : Nat ← return max 1 (((← IO.getEnv "PT").bind String.toNat?).getD 1)
/-- how this call works. It stands in the first line of every result behind the version, and lines of an earlier run are taken over only from a run in the same way -/
initialize mode : String ← return (if (← IO.getEnv "LOGIC").isSome then "+LOGIC" else "") ++ (match nosha with | some ds => s!"+NOSHA({":".intercalate ds})" | none => "") ++ (if pt > 1 then s!"+PT{pt}" else "")

/-- sha256 of the parts of a module file, one behind the other, and their size. It throws when the layout is wrong (`layout` and `sorts` in sha.c): objects outside of the file, a term that contains itself, an object that is not what Lean writes in its place, a large number in another form -/
@[extern "bulk_sha_parts"] opaque shaParts (fs : @& Array String) : IO (String × Nat)
@[extern "bulk_sha_str"] opaque shaStr (s : @& String) : String
/-- sha256 of any file -/
@[extern "bulk_sha_file"] opaque shaFile (f : @& String) : IO String
/-- processor time of this thread in microseconds, and the time of day (UTC) -/
@[extern "bulk_cpu"] opaque cpu : IO Nat
@[extern "bulk_now"] opaque now : IO String
@[extern "bulk_rss"] opaque rss : IO Nat
/-- from now on a panic ends the process -/
@[extern "bulk_strict"] opaque strict : IO Unit
/-- the number of this run, drawn by lot. Every line carries it -/
initialize run : String ← return (← IO.getRandomBytes 8).toList.foldl (fun s b => s ++ (String.ofList (Nat.toDigits 16 (256 + b.toNat))).drop 1) ""
/-- the first line of a result: number of the run, version, sha256 of the program, sha256 of the table of common files, how many modules and constants these are, start -/
def runLine (table : String) (ms cs : Nat) : IO String :=
  return s!"#run\t{run}\t{version}{mode}\t{← shaFile "/proc/self/exe"}\t{shaStr table}\t{ms}\t{cs}\t{← now}\n"
/-- a line of the result with the number of the run and 16 digits of the sha256 of all that stands before them, so that a line that was cut or changed is seen -/
def whole (s : String) : String :=
  let s := s!"{s}\t{run}\t"
  s ++ ((shaStr s).take 16).toString ++ "\n"

/-- the kernel's own insertion of a constant, no check -/
@[extern "lean_environment_add"] opaque addRaw (env : Kernel.Environment) (c : ConstantInfo) : Kernel.Environment
@[extern "lean_environment_mark_quot_init"] opaque markQuot (env : Kernel.Environment) : Kernel.Environment
/-- a constant of another file goes in without a check -/
def putRaw (env : Kernel.Environment) (c : ConstantInfo) : Kernel.Environment :=
  if c matches .quotInfo _ then markQuot (addRaw env c) else addRaw env c

/-- the constants of the map `b` that are new or changed against the map `a`. What both maps share is passed over -/
unsafe def changed (a : Option (PersistentHashMap.Node Name ConstantInfo)) (b : PersistentHashMap.Node Name ConstantInfo) (r : Array (Name × ConstantInfo)) : Array (Name × ConstantInfo) :=
  if a.any (ptrAddrUnsafe · == ptrAddrUnsafe b) then r else
  match b with
  | .collision ns cs _ => r ++ ns.zip cs
  | .entries es => Id.run do
    let mut r := r
    for x in es, i in [0:es.size] do
      let old := match a with | some (.entries as) => as[i]? | _ => none
      match x with
      | .null => pure ()
      | .entry n c =>
        let same := match old with | some (.entry _ d) => ptrAddrUnsafe d == ptrAddrUnsafe c | _ => false
        unless same do r := r.push (n, c)
      | .ref b => r := changed (match old with | some (.ref a) => some a | _ => none) b r
    return r

/-- `e` is what became of `env` after the constants `l`: do the file and the kernel hold the same new constants, name for name and field for field? See `kernel`, 1 -/
unsafe def same (l news : Std.HashMap Name ConstantInfo) (env e : Kernel.Environment) : IO Unit := do
  for (n, c) in l do
    let ok := match e.find? n, c with
      | some (.axiomInfo a), .axiomInfo b => a == b
      | some (.defnInfo a), .defnInfo b => a == b
      | some (.thmInfo a), .thmInfo b => a == b
      | some (.opaqueInfo a), .opaqueInfo b => a == b
      | some (.quotInfo a), .quotInfo b => a == b
      | some (.inductInfo a), .inductInfo b => a == b
      | some (.ctorInfo a), .ctorInfo b => a == b
      | some (.recInfo a), .recInfo b => a == b
      | some _, _ => false
      | none, _ => c.isUnsafe || c.isPartial
    unless ok do throw <| IO.userError s!"{n} in the file is not what the kernel makes of it"
  if e.constants.stage₁ || env.constants.stage₁ || ptrAddrUnsafe e.constants.map₁ != ptrAddrUnsafe env.constants.map₁ then throw <| IO.userError "the environment has another form"
  for (n, c) in changed (some env.constants.map₂.root) e.constants.map₂.root #[] do
    unless news.contains n || (env.find? n).any (ptrAddrUnsafe · == ptrAddrUnsafe c) do throw <| IO.userError s!"the kernel makes {n}, the file does not hold it"

/-! ### one module with many threads (PT)
A package of a million constants takes one thread hours. Here its constants are put in an order in which each stands behind those that it names, and cut into pieces. EVERY PIECE GOES THROUGH `Kernel.Environment.replay` AND `same` OVER THE ENVIRONMENT THAT HOLDS THE PIECES BEFORE IT AND NOTHING OF ITSELF OR OF LATER ONES. The constants of the earlier pieces stand there as the file says, without a check in this place, because each of them is checked in its own piece: the pieces follow each other as the modules do in `chain`. So what is accepted is what one thread accepts that adds piece after piece.
Nothing about the order has to be trusted: a constant that names a later one, itself, or stands in a circle finds it unknown, and the kernel refuses. That the pieces are together the whole module, each constant once, is counted. -/
/-- `f` of every element with `pt` threads, the answers in the order of the elements; an error of one is the error of the whole. It returns only when EVERY thread has ended, with an error too: the file of the module is given back behind it -/
unsafe def parMap {α β : Type} (xs : Array α) (f : α → IO β) : IO (Array β) := do
  let i ← IO.mkRef 0
  let work : IO (Array (Nat × β)) := do
    let mut a := #[]
    repeat
      let k ← i.modifyGet fun k => (k, k + 1)
      if h : k < xs.size then
        a := a.push (k, ← try f xs[k] catch e => do i.set xs.size; throw e)
      else break
    return a
  let ts ← (List.range pt).mapM fun _ => IO.asTask (prio := .dedicated) work
  let as ← ts.mapM fun t => IO.wait t
  let mut r : Array (Option β) := Array.replicate xs.size none
  for a in as do for (k, x) in (← IO.ofExcept a) do r := r.set! k (some x)
  r.mapM fun x => match x with
    | some y => pure y
    | none => throw <| IO.userError "a part has no answer"
/-- cut into `k` parts of nearly the same length -/
def cutArray {α : Type} (xs : Array α) (k : Nat) : Array (Array α) :=
  let z := xs.size / k + 1
  (Array.range ((xs.size + z - 1) / z)).map fun i => xs.extract (i * z) ((i + 1) * z)
/-- names in the statement of a constant (for an inductive type also its constructors and so on), and in its value -/
def names? (c : ConstantInfo) : List Name :=
  let t := c.type.getUsedConstants.toList ++ (match c.value? (allowOpaque := true) with | some v => v.getUsedConstants.toList | none => [])
  match c with
  | .inductInfo v => t ++ v.all ++ v.ctors
  | .ctorInfo v => v.induct :: t
  | .recInfo v => t ++ v.all ++ (v.rules.map (·.ctor)) ++ (v.rules.map (·.rhs.getUsedConstants.toList)).flatten
  | _ => t
/-- The safe constants of `l`, each behind those that it names, in pieces. The types of one declaration, their constructors and recursors stay together. A wrong answer of this function leads to a refusal, see above -/
unsafe def pieces (l : Std.HashMap Name ConstantInfo) : IO (Array (Array ConstantInfo)) := do
  let cs : Array ConstantInfo := l.fold (fun a _ c => if c.isUnsafe || c.isPartial then a else a.push c) #[]
  let mut pos : Std.HashMap Name Nat := Std.HashMap.emptyWithCapacity cs.size
  for c in cs, i in [0:cs.size] do pos := pos.insert c.name i
  let head (n : Name) : Name := match l[n]? with
    | some (.inductInfo v) => v.all.headD n
    | _ => n
  -- the constant under which the family of a constant goes
  let rep : Array Nat := cs.mapIdx fun i c => pos.getD (match c with
    | .inductInfo v => v.all.headD c.name
    | .ctorInfo v => head v.induct
    | .recInfo v => head (v.all.headD c.name)
    | _ => c.name) i
  let mut mem : Array (Array Nat) := Array.replicate cs.size #[]
  for r in rep, i in [0:cs.size] do mem := mem.modify r (·.push i)
  let (at_, fam, all) ← Runtime.markPersistent (pos, rep, cs)
  let uses := (← parMap (cutArray (Array.range cs.size) (8 * pt)) fun is => return is.map fun i =>
    ((names? all[i]!).foldl (fun (a : Std.HashSet Nat) n => match at_[n]? with | some j => if fam[j]! == fam[i]! then a else a.insert fam[j]! | none => a) {}).toArray).flatten
  let need (r : Nat) : Array Nat := mem[r]!.foldl (fun a i => a ++ uses[i]!) #[]
  let mut out : Array Nat := Array.mkEmpty cs.size
  let mut col : Array Bool := Array.replicate cs.size false
  for r0 in [0:cs.size] do
    if rep[r0]! != r0 || col[r0]! then continue
    col := col.set! r0 true
    let mut st : Array (Nat × Array Nat × Nat) := #[(r0, need r0, 0)]
    repeat
      let some (r, us, k) := st.back? | break
      if h : k < us.size then
        st := st.set! (st.size - 1) (r, us, k + 1)
        let u := us[k]
        unless col[u]! do
          col := col.set! u true
          st := st.push (u, need u, 0)
      else
        st := st.pop
        out := out.push r
  let z := cs.size / (24 * pt) + 1
  let mut ps : Array (Array ConstantInfo) := #[]
  let mut p : Array ConstantInfo := #[]
  for r in out do
    for i in mem[r]! do p := p.push cs[i]!
    if p.size ≥ z then
      ps := ps.push p
      p := #[]
  return if p.isEmpty then ps else ps.push p
/-- `replay` of `l` over `env` in pieces with `pt` threads. The answer is `env` with all safe constants of `l` as the file says, after every piece was accepted -/
unsafe def inPieces (l : Std.HashMap Name ConstantInfo) (env : Kernel.Environment) : IO Kernel.Environment := do
  let l ← Runtime.markPersistent l
  let ps ← pieces l
  let mut e := env
  let mut xs : Array (Std.HashMap Name ConstantInfo × Kernel.Environment) := #[]
  let mut done : Std.HashSet Name := {}
  for p in ps do
    let before := e
    let mut m : Std.HashMap Name ConstantInfo := {}
    for c in p do
      -- the constant of the file itself, and no name twice
      unless (l[c.name]?).any (ptrAddrUnsafe · == ptrAddrUnsafe c) && !done.contains c.name do throw <| IO.userError s!"{c.name} stands in two pieces"
      done := done.insert c.name
      m := m.insert c.name c
      e := putRaw e c
    xs := xs.push (m, before)
  for (n, c) in l do unless done.contains n || c.isUnsafe || c.isPartial do throw <| IO.userError s!"{n} stands in no piece"
  discard <| parMap (← Runtime.markPersistent xs) fun (m, before) => do same m m before (← Kernel.Environment.replay m before)
  return e

/-- The kernel on the constants `news` over `env`. `replay` (and so `leanchecker`) passes over some things, they are added.
1. After the replay the file and the kernel must hold the same new constants, name for name and field for field, and only a constant that the kernel does not have may say unsafe or partial. In `replay` a constant marked as `Quot` passes with ANY statement, the data of an inductive type are not compared, nor a recursor or constructor that says unsafe, and a recursor that the file leaves out is not missed, so that another file can put another constant under its name.
2. A theorem that stands in `env` already with the same statement is not checked there. Here it is, at the end and alone, under a name that is still free. Where other constants of the file name it, they get the one of `env` (`Low.far` prints the way).
The numbers stored with the terms are compared in `facts`. -/
unsafe def kernel (news : Std.HashMap Name ConstantInfo) (env : Kernel.Environment) : IO Unit := do
  let mut l := news
  let mut again : Array TheoremVal := #[]
  for (n, c) in news do
    if let .thmInfo v := c then
      if let some (.thmInfo w) := env.find? n then
        if v.type == w.type && v.levelParams == w.levelParams then
          l := l.erase n
          again := again.push v
  let e ← if pt ≤ 1 then Kernel.Environment.replay l env else inPieces l env
  same l news env e
  for v in again do
    let mut n := v.name.str "once more"
    while (e.find? n).isSome do n := n.str "once more"
    discard <| Kernel.Environment.replay (({} : Std.HashMap Name ConstantInfo).insert n (.thmInfo { v with name := n })) e

/-- the environment of the common imports, as in `leanchecker`: trust level 0, no extension states, private data -/
unsafe def loadBase (ms : Array Name) : IO Kernel.Environment := do
  let imps := ms.map fun m => ({ module := m } : Import)
  let (_, s) ← ImportStateM.run (importModulesCore imps)
  let env ← finalizeImport s imps {} 0 (leakEnv := true) (loadExts := false) (level := .private) (isModule := true)
  Runtime.markPersistent env.toKernelEnv

/-- all parts of an olean file (exported, server, private) -/
def parts (f : String) : IO (Array System.FilePath) := do
  let m : System.FilePath := f
  let s := OLeanLevel.server.adjustFileName m
  let p := OLeanLevel.private.adjustFileName m
  let mut a := #[m]
  if ← s.pathExists then
    a := a.push s
    if ← p.pathExists then a := a.push p
  return a

/-- the imports of a file, from all its parts, each once -/
def importsOf (ds : Array ModuleData) : Array Name := Id.run do
  let mut a : Array Name := #[]
  let mut s : NameHashSet := {}
  for d in ds do for i in d.imports do
    unless s.contains i.module do
      a := a.push i.module
      s := s.insert i.module
  return a

/-- a name in a line of the result: control characters, comma and percent sign as %XX -/
def esc (n : Name) : String :=
  let s := n.toString
  let bad (c : Char) := c.toNat < 32 || c == ',' || c == '%' || c.toNat == 127
  if s.any bad then s.foldl (fun r c => if bad c then r ++ "%" ++ (String.ofList (Nat.toDigits 16 (256 + c.toNat))).drop 1 else r.push c) "" else s

/-- sha256 and size of the files of all modules in `env`, in the order of the environment -/
def baseFiles (env : Kernel.Environment) (nt : Nat) : IO (Array (String × Nat)) := do
  let ms := env.header.modules
  let i ← IO.mkRef 0
  let work : IO (Array (Nat × String × Nat)) := do
    let mut a := #[]
    repeat
      let k ← i.modifyGet fun k => (k, k + 1)
      if h : k < ms.size then
        a := a.push (k, ← shaParts ((← parts (← findOLean ms[k].module).toString).map (·.toString)))
      else break
    return a
  let ts ← (List.range (max nt 1)).mapM fun _ => IO.asTask (prio := .dedicated) work
  let mut a := Array.replicate ms.size ("", 0)
  for t in ts do for (k, x) in (← IO.ofExcept t.get) do a := a.set! k x
  return a
/-- the files of the common imports: module, sha256, bytes, constants, one line a module, sorted. The sha256 of this text stands in the first line of every result -/
def commonText (env : Kernel.Environment) (fs : Array (String × Nat)) : String := Id.run do
  let mut a : Array String := #[]
  for m in env.header.modules, d in env.header.moduleData, (s, z) in fs do a := a.push s!"{esc m.module}\t{s}\t{z}\t{d.constNames.size}\n"
  return String.join (a.qsort (· < ·)).toList

/-- the common modules: their places in the environment, the sha256 of their files, and for each the set of the modules below it with itself, as the bits of a number -/
structure Low where
  env : Kernel.Environment
  sha : Array String
  pos : Std.HashMap Name Nat := {}
  cone : Array Nat := #[]
  /-- names that stand in several modules, with the places of these modules -/
  two : Std.HashMap Name (Array Nat) := {}
def lowOf (env : Kernel.Environment) (fs : Array (String × Nat)) : IO Low := do
  let mut pos : Std.HashMap Name Nat := {}
  let mut cone : Array Nat := Array.mkEmpty fs.size
  let mut two : Std.HashMap Name (Array Nat) := {}
  if env.header.modules.size != env.header.moduleData.size then throw <| IO.userError "modules and their data differ in number"
  for m in env.header.modules, d in env.header.moduleData, k in [0:fs.size] do
    let mut c := 1 <<< k
    for i in d.imports do
      let some j := pos[i.module]? | throw <| IO.userError s!"{m.module} stands before its import {i.module}"
      c := c ||| cone[j]!
    cone := cone.push c
    pos := pos.insert m.module k
    for n in d.constNames do
      let j := (env.const2ModIdx[n]? : Option Nat).getD k
      if j != k then two := two.insert n ((two[n]?.getD #[j]).push k)
  return { env, sha := fs.map (·.1), pos, cone, two := two.map fun _ a => a.qsort (· < ·) }

/-- names in the statement of a constant (for an inductive type also its constructors and so on), and names in its value -/
def needT (c : ConstantInfo) : List Name :=
  let t := c.type.getUsedConstants.toList
  match c with
  | .inductInfo v => t ++ v.all ++ v.ctors
  | .ctorInfo v => v.induct :: t
  | .recInfo v => t ++ v.all ++ (v.rules.map (·.ctor)) ++ (v.rules.map (·.rhs.getUsedConstants.toList)).flatten
  | _ => t
def needV (c : ConstantInfo) : List Name :=
  match c.value? (allowOpaque := true) with
  | some v => v.getUsedConstants.toList
  | none => []

/-- files read as data only: their constants with the module that holds them, the sha256 of the files, their imports that are not common, the regions, and the constants that went into the environment -/
structure Ext where
  tab : Std.HashMap Name (ConstantInfo × Name) := {}
  seen : Std.HashMap Name String := {}
  imps : Std.HashMap Name (Array Name) := {}
  regs : Array CompactedRegion := #[]
  put : Array (ConstantInfo × Name) := #[]
  /-- all modules that the files import, and how many of the files import it -/
  known : Std.HashMap Name Nat := {}
  /-- a name that was not found because the module had read as many files as it may -/
  short : Option Name := none
  /-- files that were opened because HINTS names them, whether or not an import leads there. They are always named in the line -/
  hinted : Array Name := #[]

/-- where the file of a module lies: the lists of the call, then the folders of LEAN_PATH. `hint`: constants whose module was given (HINTS in the environment) -/
structure Paths where
  tab : Std.HashMap Name String := {}
  hint : Std.HashMap Name Name := {}
  roots : List System.FilePath := []
def Paths.find? (p : Paths) (m : Name) : IO (Option String) := do
  if let some f := p.tab[m]? then return f
  for r in p.roots do
    let f := modToFilePath r m "olean"
    if ← f.pathExists then return f.toString
  return none
def Paths.find (p : Paths) (m : Name) : IO String := do
  let some f ← p.find? m | throw <| IO.userError s!"no file for the module {m}, neither in the lists nor in LEAN_PATH"
  return f

/-- open the file of the module `m` as data -/
unsafe def openFile (isBase : Name → Bool) (path : Paths) (m : Name) (x : Ext) : IO Ext := do
  if x.seen.contains m then return x
  let f ← path.find m
  let ps ← parts f
  let h ← match nosha with
    | none => pure (← shaParts (ps.map (·.toString))).1
    | some ds =>
      unless path.tab.contains m || ds.any (f.startsWith ·) do throw <| IO.userError s!"{m} would be read from {f}, that is neither in the lists of this call nor below a folder of NOSHA"
      pure "not_read_whole"
  let ds ← readModuleDataParts ps
  let some d := ds.back? | throw <| IO.userError s!"no data in {f}"
  let mut t := x.tab
  for n in d.1.constNames, c in d.1.constants do
    if let some (c', _) := t[n]? then
      unless c'.type == c.type && c'.levelParams == c.levelParams && (c'.isTheorem && c.isTheorem || c'.value? (allowOpaque := true) == c.value? (allowOpaque := true)) do throw <| IO.userError s!"{n} has two contents in the imports"
    else t := t.insert n (c, m)
  let is := importsOf (ds.map (·.1))
  return { x with tab := t, seen := x.seen.insert m h, imps := x.imps.insert m (is.filter fun n => !isBase n), known := is.foldl (fun k n => k.insert n (k.getD n 0 + 1)) x.known, regs := x.regs ++ ds.map (·.2) }

/-- how far two names begin alike, in letters -/
def common (a b : List Char) : Nat := Id.run do
  let mut k := 0
  let mut a := a
  let mut b := b
  repeat
    match a, b with
    | x :: s, y :: t => if x == y then k := k + 1; a := s; b := t else break
    | _, _ => break
  return k

/-- Open files until one holds the constant `n`. First the module given for it, then a known import whose name is the beginning of `n`. Then the files below `now`, the imports of the module in which `n` is mentioned: in turn the one whose name begins most like `n` and the one that most open files import. It stops when `lim` files are open -/
unsafe def search (isBase : Name → Bool) (path : Paths) (lim : Nat) (n : Name) (now : Array Name) (x : Ext) : IO Ext := do
  let mut x := x
  let p := n.toString.toList
  let k0 := x.seen.size
  if let some m := path.hint[n]? then
    unless x.seen.contains m do x := { x with hinted := x.hinted.push m }
    x ← openFile isBase path m x
  let mut q := n
  repeat
    if q.isAnonymous || x.tab.contains n || x.seen.size ≥ lim then break
    if x.known.contains q && !isBase q then x ← openFile isBase path q x
    q := q.getPrefix
  -- `front`: files that are not open, with the number of letters. `now`: modules that are still to be looked at
  let mut front : Array (Nat × Name) := #[]
  let mut done : NameHashSet := {}
  let mut now := now
  let mut byName := false
  repeat
    if x.tab.contains n then break
    let mut i := 0
    repeat
      let some m := now[i]? | break
      i := i + 1
      if done.contains m then continue
      done := done.insert m
      match x.imps[m]? with
      | some is => now := now ++ is
      | none => front := front.push (common p m.toString.toList, m)
    if front.isEmpty then break
    if x.seen.size ≥ lim then return { x with short := some n }
    byName := !byName
    let mut best := 0
    let mut val := (0, 0)
    for (c, m) in front, j in [0:front.size] do
      let d := x.known.getD m 0
      let v := if byName then (c, d) else (d, c)
      if j == 0 || v.1 > val.1 || v.1 == val.1 && v.2 > val.2 then
        best := j
        val := v
    let some (_, m) := front[best]? | break
    front := front.eraseIdxIfInBounds best
    x ← openFile isBase path m x
    now := x.imps[m]?.getD #[]
  if (← IO.getEnv "TRACE").isSome && x.seen.size > k0 then IO.eprintln s!"{n}\t{x.seen.size - k0} files\t{if x.tab.contains n then "found" else "not found"}"
  return x

/-- The environment with all constants that the module needs: what its safe constants mention, what the statements of these mention, and the values of definitions, down to the common imports. A missing one can lead the kernel onto a way without an end. `prf`: also what the proofs of theorems mention. `ext`: the imports of the module that are not common, `more`: names that the kernel asked for, with the module that mentions them (`anonymous`: the module itself). With such a name everything below it goes in. At most `lim` files are opened -/
unsafe def gather (base : Kernel.Environment) (isBase : Name → Bool) (path : Paths) (ext : Array Name) (lim : Nat) (prf : Bool) (more : List (Name × Name)) (news : Std.HashMap Name ConstantInfo) (x : Ext) : IO (Kernel.Environment × Ext) := do
  let mut x := { x with put := #[], short := none }
  let mut env := base
  let mut got : Std.HashSet Name := {}
  let mut todo : List (Name × Name × Bool) := news.fold (fun l _ c => if c.isUnsafe || c.isPartial then l else (needT c ++ needV c).foldl (fun l n => (n, .anonymous, prf) :: l) l) []
  todo := more.map (fun (n, m) => (n, m, true)) ++ todo
  repeat
    let (n, o, all) :: l := todo | break
    todo := l
    if got.contains n || news.contains n then continue
    got := got.insert n
    if (base.find? n).isSome then continue
    unless x.tab.contains n do x ← search isBase path lim n (if o.isAnonymous then ext else x.imps[o]?.getD #[]) x
    if x.short.isSome then return (env, x)
    if let some (c, m) := x.tab[n]? then
      env := putRaw env c
      x := { x with put := x.put.push (c, m) }
      todo := (needT c ++ if all || !c.isTheorem then needV c else []).foldl (fun l n => (n, m, all) :: l) todo
    -- a name that is nowhere: the kernel says so itself
  return (env, x)

/-- the name in `(kernel) unknown constant 'name'` -/
def unknown? (s : String) : Option Name :=
  match s.splitOn "(kernel) unknown constant '" with
  | _ :: b :: _ => match b.splitOn "'" with
    | a :: _ => some a.toName
    | [] => none
  | _ => none

/-- one line of the result -/
structure Res where
  ok : Bool
  text : String

/-! ### the numbers stored with the terms
Lean keeps a hash, some flags and the range of the loose variables with every name, level and term. The kernel believes these numbers. Here they are computed once more from the parts and compared -/
@[noinline] def nStr (p : Name) (s : String) : Name := .str p s
@[noinline] def nNum (p : Name) (i : Nat) : Name := .num p i
@[noinline] def lZero (_ : Unit) : Level := .zero
@[noinline] def lSucc (u : Level) : Level := .succ u
@[noinline] def lMax (u v : Level) : Level := .max u v
@[noinline] def lIMax (u v : Level) : Level := .imax u v
@[noinline] def lParam (n : Name) : Level := .param n
@[noinline] def eBVar (i : Nat) : Expr := .bvar i
@[noinline] def eSort (u : Level) : Expr := .sort u
@[noinline] def eConst (n : Name) (us : List Level) : Expr := .const n us
@[noinline] def eApp (f a : Expr) : Expr := .app f a
@[noinline] def eLam (n : Name) (t b : Expr) (i : BinderInfo) : Expr := .lam n t b i
@[noinline] def eAll (n : Name) (t b : Expr) (i : BinderInfo) : Expr := .forallE n t b i
@[noinline] def eLet (n : Name) (t v b : Expr) (d : Bool) : Expr := .letE n t v b d
@[noinline] def eLit (v : Literal) : Expr := .lit v
@[noinline] def eMData (m : MData) (b : Expr) : Expr := .mdata m b
@[noinline] def eProj (n : Name) (i : Nat) (b : Expr) : Expr := .proj n i b
/-- `seen`: the places that were seen. `men`: the constants that the terms name, for a literal those that the kernel puts in its place -/
structure Seen where
  seen : Std.HashSet USize := {}
  men : Std.HashSet Name := {}
abbrev Look := StateM Seen
@[inline] def men (n : Name) : Look Unit := modify fun s => { s with men := s.men.insert n }
@[inline] unsafe def once {α : Type} (x : α) (k : Look Bool) : Look Bool := do
  let p := ptrAddrUnsafe x
  if (← get).seen.contains p then return true
  modify fun s => { s with seen := s.seen.insert p }
  k
def strOk (s : String) : Bool := s.toUTF8.validateUTF8
unsafe def okN : Name → Look Bool
  | .anonymous => return true
  | n@(.str p s) => once n do return (← okN p) && strOk s && (nStr p s).hash == n.hash
  | n@(.num p i) => once n do return (← okN p) && (nNum p i).hash == n.hash
unsafe def okL (u : Level) : Look Bool := once u do
  match u with
  | .zero => return (lZero ()).data == u.data
  | .succ v => return (← okL v) && (lSucc v).data == u.data
  | .max v w => return (← okL v) && (← okL w) && (lMax v w).data == u.data
  | .imax v w => return (← okL v) && (← okL w) && (lIMax v w).data == u.data
  | .param n => return (← okN n) && (lParam n).data == u.data
  | .mvar _ => return false
unsafe def okE (e : Expr) : Look Bool := once e do
  match e with
  | .bvar i => return (eBVar i).data == e.data
  | .fvar _ | .mvar _ => return false
  | .sort u => return (← okL u) && (eSort u).data == e.data
  | .const n us => men n; return (← okN n) && (← us.allM okL) && (eConst n us).data == e.data
  | .app f a => return (← okE f) && (← okE a) && (eApp f a).data == e.data
  | .lam n t b i => return (← okN n) && (← okE t) && (← okE b) && (eLam n t b i).data == e.data
  | .forallE n t b i => return (← okN n) && (← okE t) && (← okE b) && (eAll n t b i).data == e.data
  | .letE n t v b d => return (← okN n) && (← okE t) && (← okE v) && (← okE b) && (eLet n t v b d).data == e.data
  | .lit v =>
    let ok ← match v with
      | .natVal _ => men ``Nat; pure true
      | .strVal s => for n in [``String, ``String.ofList, ``List, ``Char, ``Char.ofNat, ``Nat] do men n
                     pure (strOk s)
    return ok && (eLit v).data == e.data
  | .mdata m b => return (← okE b) && (eMData m b).data == e.data
  | .proj n i b => men n; return (← okN n) && (← okE b) && (eProj n i b).data == e.data
unsafe def okC (c : ConstantInfo) : Look Bool := do
  let ns := c.name :: c.levelParams ++ match c with
    | .inductInfo v => v.all ++ v.ctors
    | .ctorInfo v => [v.induct]
    | .recInfo v => v.all ++ v.rules.map (·.ctor)
    | .defnInfo v => v.all
    | .thmInfo v => v.all
    | .opaqueInfo v => v.all
    | _ => []
  let es := c.type :: (c.value? (allowOpaque := true)).toList ++ match c with
    | .recInfo v => v.rules.map (·.rhs)
    | _ => []
  return (← ns.allM okN) && (← es.allM okE)
/-- what the file of a module says, before the kernel. `skip`: unsafe and partial constants, the kernel lets no other constant use them. `men`: all constants that the others name -/
structure Facts where
  news : Std.HashMap Name ConstantInfo
  ax : Array String
  skip : Array String
  men : Std.HashSet Name
  imps : Array Name
/-- `okC` for these constants: the first one with a wrong number, and all constants that they name -/
unsafe def okAll (cs : Array ConstantInfo) : Option Name × Std.HashSet Name := Id.run do
  let mut st : Seen := {}
  for c in cs do
    let (ok, s) := (okC c).run st
    st := s
    unless ok do return (some c.name, {})
  return (none, st.men)
unsafe def facts (imps : Array Name) (d : ModuleData) : Except String Facts := do
  let mut news : Std.HashMap Name ConstantInfo := {}
  let mut ax : Array String := #[]
  let mut skip : Array String := #[]
  if d.constNames.size != d.constants.size then throw "names and constants differ in number"
  let mut st : Seen := {}
  let mut men : Std.HashSet Name := {}
  let (ok, s) := (do return (← imps.allM okN) && (← d.constNames.allM okN)).run st
  st := s
  unless ok do throw "a hash that the file stores with the name of an import or a constant is wrong"
  -- first the constants that the kernel gets, so that `men` is complete for them
  if pt > 1 then
    -- the same for the constants that the kernel gets, with `pt` threads; the others behind them in the old way
    let ts := (cutArray (d.constants.filter fun c => !(c.isUnsafe || c.isPartial)) pt).map fun cs => Task.spawn (prio := .dedicated) fun _ => okAll cs
    -- all threads have ended before the first error is said
    let as := ts.map (·.get)
    for a in as do
      match a with
      | (some n, _) => throw s!"a number that the file stores with the terms of {n} (hash, loose variables) is wrong"
      | (none, m) => men := m.fold (·.insert ·) men
  for off in (if pt > 1 then [true] else [false, true]) do
    for c in d.constants do
      if (c.isUnsafe || c.isPartial) != off then continue
      let (ok, s) := (okC c).run st
      st := s
      unless ok do throw s!"a number that the file stores with the terms of {c.name} (hash, loose variables) is wrong"
    unless off do
      men := st.men
      st := { st with men := {} }
  for n in d.constNames, c in d.constants do
    if n != c.name then throw s!"the name {n} holds the constant {c.name}"
    if news.contains n then throw s!"{n} stands twice in the module"
    news := news.insert n c
    if c.isUnsafe || c.isPartial then skip := skip.push (esc n)
    else if c matches .axiomInfo _ then ax := ax.push (esc n)
  for c in d.constants do
    if let .inductInfo v := c then
      unless v.all.all (news[·]? matches some (.inductInfo _)) && v.ctors.all (news[·]? matches some (.ctorInfo _)) do throw s!"a type or a constructor that {c.name} names does not stand in the file"
  return { news, ax, skip, men, imps }
/-- the last six columns of a line. `find`: the constants that the kernel had, `data`: files read as data -/
def Facts.line (x : Facts) (msg : String) (find : Name → Option ConstantInfo) (data : List (Name × String)) : String := Id.run do
  let mut u : Array String := #[]
  for n in x.men do
    if n == ``propext || n == ``Classical.choice || n == ``Quot.sound then continue
    if x.news[n]? matches some (.axiomInfo _) || find n matches some (.axiomInfo _) then u := u.push (esc n)
  let l (a : List String) := ",".intercalate a
  let (no, yes) := data.partition (·.2 == "not_read_whole")
  let ds := yes.map (fun (n, h) => s!"{esc n}={h}") ++ if no.isEmpty then [] else [s!"{no.length} files read as data without their sha256"]
  return s!"{msg}\t{l x.ax.toList}\t{l u.toList}\t{l x.skip.toList}\t{l (x.imps.toList.map esc)}\t{l ds}"
/-- Common modules that hold a constant which a module names, when no import in `ims` leads down to them: they stand below a file that was not opened, or the module uses them without an import. They are printed among the files read as data, so that `verdict.py` sees every way from one module to another. Of two that stand one above the other only the upper one. `lim`: the kernel had the modules before this place, in a chain these are the modules before the one that is checked. A name that the module declares itself counts too when an earlier module holds it: then the kernel took that one, see `kernel` -/
def Low.far (w : Low) (f : Facts) (lim : Nat) (ims : List Name) : List (Name × String) := Id.run do
  let mut own := ims.foldl (fun c n => match w.pos[n]? with | some j => c ||| w.cone[j]! | none => c) 0
  let mut below : Std.HashMap Nat Bool := {}
  let mut out : Std.HashSet Nat := {}
  for n in f.men do
    if let some a := w.two[n]? then
      let a := a.filter (· < lim)
      if let some j := a[0]? then unless a.any own.testBit do out := out.insert j
    else if let some j := (w.env.const2ModIdx[n]? : Option Nat) then
      unless below.contains j do below := below.insert j (own.testBit j)
      if j < lim && below[j]? == some false then out := out.insert j
  let mut a : List (Name × String) := []
  for j in out.toArray.qsort (· > ·) do
    unless own.testBit j do
      a := ((w.env.header.modules[j]?.map (·.module)).getD .anonymous, w.sha[j]!) :: a
      own := own ||| w.cone[j]!
  return a
def flat (s : String) : String := String.ofList ((s.toList.take 300).map fun c => if c.toNat < 32 || c.toNat == 127 then ' ' else c)
def refused (s : String) : String := s!"REFUSED {flat s}"

/-! ### table of names: 64 bit numbers for a name, its statement and its whole content. Names of bound variables and `mdata` do not count -/
/-- KEY in the environment: a number drawn by lot, the same for all tables of one verdict. So nobody can prepare two contents with the same number -/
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
/-- 24 further bits for a name, mixed another way: with 33 billion names some 30 pairs of different names have the same 64 bits by chance -/
def hName2 (n : Name) : UInt64 := go n >>> 40
where go : Name → UInt64
  | .anonymous => 61
  | .str p s => mx (hash s) (mx 62 (go p))
  | .num p i => mx (hNat i) (mx 63 (go p))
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
/-- 16 digits over the statements of these constants, in no order -/
unsafe def sumOf (cs : Array ConstantInfo) : String := Id.run do
  let mut st : Std.HashMap USize UInt64 := {}
  let mut a : Array UInt64 := #[]
  for c in cs do
    let (h, st') := (hExpr c.type).run st
    st := st'
    a := a.push h
  return ((shaStr ("\n".intercalate ((a.qsort (· < ·)).toList.map toString))).take 16).toString

/-! ### LOGIC=1: everything but the computations
(fifth version, after two readings. Changes against the first: a place is cut only when a COMPUTATION is expected there, so nothing else can hide among the statements that are left; no theorem goes in as a mere statement; shared terms are looked at once; one axiom for each different statement.)
A closed term `@Eq.refl Bool b` is where the kernel computes: it compares the type that is expected there, as a rule `check data = true`, with `b = b`. Where the expected type is AN EQUATION OF TWO CLOSED BOOLEANS WITH `b` ON ONE SIDE (as it stands, or after unfolding definitions at its head), the place is replaced by a NEW AXIOM of exactly this equation. Everywhere else the term stays and the kernel does the work: under an equation with variables, under another statement than an equation of Booleans, in definitions, in statements.
What an accepted line then says: the constants of the module follow from what the imports say and from the listed equations `l = r` between closed Booleans. Such an equation can say anything that a closed Boolean can say (also `decide P = true` with a classical decision of `P`): the list is worth as much as the computation of the list, not more. The equations are counted in the line and written out with CUTS=folder.
A REFUSAL WITH LOGIC=1 IS NO REFUSAL: a computation that unfolds a theorem of the same module can meet a new axiom and get stuck. Such a module goes through the kernel whole at once, in the same call; only that word counts, and its line says "whole because the form without computations was refused".
What still has to be answered for an equation is whether something that it computes with (definitions, data types, instances, recursors) has another content now than when the module was compiled. A theorem below no longer matters for its truth.
The line gives a sum over the equations: 16 digits of the sha256 of their sorted 64 bit numbers (`hExpr`, with KEY), so that a run that computes them can be joined without the statements.
Nothing here has to be trusted but the form of the new axioms (`computation?`) and that the list is whole: the kernel checks their types and the changed proofs, and after it the environment holds these constants and no others (see `kernel`) -/
def boolRefl (t : Expr) : Bool := t.isAppOfArity ``Eq.refl 2 && t.appFn!.appArg!.isConstOf ``Bool && !t.hasLooseBVars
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
/-- the constants for the kernel without the computations, and the equations that are left -/
unsafe def logicOf (typeOf : Name → Option ConstantInfo) (news : Std.HashMap Name ConstantInfo) : IO (Std.HashMap Name ConstantInfo × Array ConstantInfo × Option Name) := do
  let mut l := news
  let mut places : Array ConstantInfo := #[]
  let one (v : TheoremVal) : Expr × Array ConstantInfo := let (e, s) := (cutTop typeOf v.name v.levelParams v.type v.value).run {}; (e, s.aux)
  let vs : Array TheoremVal := news.fold (fun a _ c => match c with | .thmInfo v => a.push v | _ => a) #[]
  let rs ← if pt ≤ 1 then pure (vs.map fun v => (v, one v)) else pure (← parMap (cutArray (← Runtime.markPersistent vs) (8 * pt)) fun vs => return vs.map fun v => (v, one v)).flatten
  for (v, e, aux) in rs do
    let n := v.name
    if aux.isEmpty then continue
    l := l.insert n (.thmInfo { v with value := e })
    for a in aux do
      -- a name that is taken already: the module goes to the kernel as it is
      if l.contains a.name || (typeOf a.name).isSome then return (news, #[], some a.name)
      l := l.insert a.name a
    places := places ++ aux
  return (l, places, none)

@[noinline] unsafe def run1 (dry : Bool) (lim : Nat) (low : Low) (path : Paths) (m0 : Name) (imps : Array Name) (d : ModuleData) : IO (Bool × String × Array CompactedRegion) := do
  let f ← match facts imps d with
    | .ok f => pure f
    | .error e => return (false, s!"{refused e}\t\t\t\t\t", #[])
  let news ← if pt > 1 then Runtime.markPersistent f.news else pure f.news
  let base := low.env
  let isBase (n : Name) := low.pos.contains n
  let ext := f.imps.filter (fun n => !isBase n)
  let mut x : Ext := {}
  let mut msg := ""
  let mut ok := false
  let logic := (← IO.getEnv "LOGIC").isSome
  let cuts ← IO.getEnv "CUTS"
  let mut good := "ok"
  let mut why := ""
  try
    for m in ext do x ← openFile isBase path m x
    -- with LOGIC=1 a refusal is no refusal (a cut computation can stop another one): the module goes through whole at once, and the line says why
    for lg in (if logic then [true, false] else [false]) do
      if logic && !lg then
        why := flat msg
        good := s!"LOGIC ok, left 0 computations of {news.size} constants, whole because the form without computations was refused: {(why.take 120).toString}"
      for prf in (if ext.isEmpty then [false] else [false, true]) do
        -- names that the kernel asked for in this round, together with the others in the definition that it had opened
        let mut more : List (Name × Name) := []
        for _ in [0:200] do
          let env ← if ext.isEmpty then pure base else do let (e, y) ← gather base isBase path ext lim prf more news x; x := y; pure e
          if let some n := x.short then
            msg := s!"the constant {n} was not found in the first {lim} files below (LIMIT, HINTS in the environment)"
            break
          if dry then msg := "nothing, a dry run without the kernel"; break
          try
            if lg then
              let y := x
              let (l, places, taken) ← logicOf (fun n => (news[n]?).orElse fun _ => ((y.tab[n]?).map (·.1)).orElse fun _ => base.find? n) news
              kernel l env
              good := s!"LOGIC ok, left {places.size} computations of {news.size} constants" ++ (match taken with | some n => s!", whole because the name {esc n} is taken" | none => if places.isEmpty then "" else s!", sum {sumOf places}")
              if let some dir := cuts then
                let a := places
                saveModuleData s!"{dir}/{m0}.olean" m0 { isModule := false, imports := d.imports, constNames := a.map (·.name), constants := a, extraConstNames := #[], entries := #[] }
            else kernel news env
            ok := true
          catch e => msg := toString e
          if ok || ext.isEmpty then break
          match unknown? msg with
          | some n =>
            if more.any (·.1 == n) then break
            let q := more.length
            for (c, m) in x.put do
              let v := needV c
              if v.contains n then more := v.map (·, m) ++ more
            if more.length == q then more := (n, .anonymous) :: more
          | none => break
        if ok || dry then break
      if ok || dry then break
  catch e => msg := toString e
  let r := x.regs
  return (ok, f.line (if ok then good else refused msg) (fun n => base.find? n <|> (x.tab[n]?).map (·.1)) ((x.seen.toList.map fun (n, h) => (n, if h == "not_read_whole" && x.hinted.contains n then "opened_by_a_hint" else h)) ++ low.far f low.cone.size (f.imps.toList ++ x.known.keys)), r)

unsafe def one (dry : Bool) (lim : Nat) (low : Low) (path : Paths) (m : Name) (f : String) : IO Res := do
  let t0 ← IO.monoNanosNow
  let c0 ← cpu
  try
    let ps ← parts f
    let (h, sz) ← shaParts (ps.map (·.toString))
    let ds ← readModuleDataParts ps
    let regs := ds.map (·.2)
    let n := match ds.back? with | some d => d.1.constNames.size | none => 0
    let (ok, s, rs) ← match ds.back? with
      | some d => run1 dry lim low path m (importsOf (ds.map (·.1))) d.1
      | none => pure (false, s!"{refused "no data in the file"}\t\t\t\t\t", #[])
    for r in rs do r.free
    for r in regs do r.free
    return { ok, text := whole s!"{esc m}\t{h}\t{sz}\t{n}\t{((← IO.monoNanosNow) - t0) / 1000}\t{(← cpu) - c0}\t{s}" }
  catch e =>
    return { ok := false, text := whole s!"{esc m}\t\t0\t0\t{((← IO.monoNanosNow) - t0) / 1000}\t{(← cpu) - c0}\t{refused (toString e)}\t\t\t\t\t" }

/-! ### going on after a break
With OUT=file in the environment the lines go to file.part, and at the end this becomes file. What a run left that broke off is moved to file.old first. Its lines are taken over when they are whole, say ok, come from the same program over the same common files, and when the module file and all files that were read as data still have the sha256 that stands in the line. They keep the number of their run, and the first lines of these runs go into the new file. Everything else is done again. -/
structure Old where
  heads : Array String := #[]
  lines : Std.HashMap String String := {}
/-- where the lines go, what is there already, and what is to do at the end. `head`: the first line of this run -/
def openOut (head : String) : IO (IO.FS.Stream × Old × IO Unit) := do
  let some f ← IO.getEnv "OUT" | do
    IO.print head
    return (← IO.getStdout, {}, pure ())
  let (fin, part, old) := (System.FilePath.mk f, System.FilePath.mk (f ++ ".part"), System.FilePath.mk (f ++ ".old"))
  if ← fin.pathExists then throw <| IO.userError s!"{f} is there already, this list is done"
  if ← part.pathExists then
    -- a line that was cut stays alone on its line
    let h ← IO.FS.Handle.mk old .append
    h.putStr ((← IO.FS.readFile part) ++ "\n")
    h.flush
    IO.FS.removeFile part
  let mut x : Old := {}
  let mut runs : Std.HashSet String := {}
  if ← old.pathExists then
    let me := head.splitOn "\t"
    for l in (← IO.FS.readFile old).splitOn "\n" do
      let c := l.splitOn "\t"
      if c.length == 8 && c.headD "" == "#run" then
        if (c.drop 2).take 5 == (me.drop 2).take 5 && !runs.contains (c.getD 1 "") then
          runs := runs.insert (c.getD 1 "")
          x := { x with heads := x.heads.push (l ++ "\n") }
      else if c.length == 14 && (c.getD 6 "" == "ok" || (c.getD 6 "").startsWith "LOGIC ok") && runs.contains (c.getD 12 "") && ((shaStr ("\t".intercalate (c.take 13) ++ "\t")).take 16).toString == c.getD 13 "" then
        x := { x with lines := x.lines.insert (c.headD "") (l ++ "\n") }
  let h ← IO.FS.Handle.mk part .write
  -- the oldest run first: its start is the one that counts for a look at change times
  h.putStr (String.join x.heads.toList ++ head)
  h.flush
  return (IO.FS.Stream.ofHandle h, x, do
    h.flush
    IO.FS.rename part fin
    if ← old.pathExists then IO.FS.removeFile old)
/-- does the line of an earlier run still hold? `sha`: the sha256 of the file of the module as it is now -/
def holds (line : String) (sha : String) (low : Low) (path : Paths) : IO Bool := do
  let c := line.splitOn "\t"
  if c.getD 1 "" != sha then return false
  for e in (c.getD 11 "").splitOn "," do
    if e.isEmpty then continue
    if nosha.isSome && (e.endsWith " files read as data without their sha256" || e.endsWith "=opened_by_a_hint") then continue
    let [n, h] := e.splitOn "=" | return false
    let m := n.toName
    let g ← match low.pos[m]? with
      | some j => pure low.sha[j]!
      | none => match ← path.find? m with
        | some f => pure (← shaParts ((← parts f).map (·.toString))).1
        | none => pure ""
    if g != h then return false
  return true

unsafe def worker (dry : Bool) (lim : Nat) (low : Low) (path : Paths) (l : Array (Name × String)) (i : IO.Ref Nat) (out : IO.FS.Stream) (old : Old) (bad took : IO.Ref Nat) : IO Unit := do
  repeat
    let k ← i.modifyGet fun k => (k, k + 1)
    if h : k < l.size then
      if let some line := old.lines[esc l[k].1]? then
        if ← try holds line (← shaParts ((← parts l[k].2).map (·.toString))).1 low path catch _ => pure false then
          out.putStr line
          out.flush
          took.modify (· + 1)
          continue
      let r ← one dry lim low path l[k].1 l[k].2
      unless r.ok do bad.modify (· + 1)
      out.putStr r.text
      out.flush
    else break

/-- The common modules themselves, from the empty environment on. Every module is checked over the constants of all modules before it, in the order in which their files are loaded, and that is after its imports (`lowOf` looks). The environments share their memory. `only`: lines for these modules, no others -/
unsafe def chain (bs : Array Name) (nt : Nat) (only : Option NameHashSet) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let base ← loadBase bs
  let ms := base.header.modules.map (·.module)
  let ds := base.header.moduleData
  let fs ← baseFiles base nt
  let low ← Runtime.markPersistent (← lowOf base fs)
  let mut env ← loadBase #[]
  let mut snaps : Array Kernel.Environment := Array.mkEmpty ds.size
  let mut todo : Array Nat := #[]
  for m in ms, d in ds, k in [0:ds.size] do
    if only.all (·.contains m) then todo := todo.push k
    snaps := snaps.push env
    for c in d.constants do env := putRaw env c
  let (envs, fs, ms, ks) ← Runtime.markPersistent (snaps, fs, ms, todo)
  let (out, old, fin) ← openOut (← runLine (commonText base fs) ms.size (base.constants.fold (fun k _ _ => k + 1) 0))
  let old ← Runtime.markPersistent old
  let t1 ← IO.monoMsNow
  IO.eprintln s!"chain: {ms.size} modules, {t1 - t0} ms, {← rss} kB"
  let i ← IO.mkRef 0
  let bad ← IO.mkRef 0
  let took ← IO.mkRef 0
  let work : IO Unit := do
    repeat
      let j ← i.modifyGet fun k => (k, k + 1)
      if h : j < ks.size then
        let k := ks[j]
        if let (some d, some env, some (h, z), some m) := (ds[k]?, envs[k]?, fs[k]?, ms[k]?) then
          if let some line := old.lines[esc m]? then
            if ← holds line h low {} then
              out.putStr line
              out.flush
              took.modify (· + 1)
              continue
          let t ← IO.monoNanosNow
          let c ← cpu
          let (ok, s) ← match facts (importsOf #[d]) d with
            | .error e => pure (false, s!"{refused e}\t\t\t\t\t")
            | .ok f => do
              let msg ← try kernel f.news env; pure "ok" catch e => pure (refused (toString e))
              pure (msg == "ok", f.line msg base.find? (low.far f k f.imps.toList))
          unless ok do bad.modify (· + 1)
          out.putStr (whole s!"{esc m}\t{h}\t{z}\t{d.constNames.size}\t{((← IO.monoNanosNow) - t) / 1000}\t{(← cpu) - c}\t{s}")
          out.flush
      else break
  if nt ≤ 1 then work
  else for t in (← (List.range nt).mapM fun _ => IO.asTask (prio := .dedicated) work) do IO.ofExcept t.get
  fin
  IO.eprintln s!"modules: {ks.size}, refused: {← bad.get}, taken over: {← took.get}, {(← IO.monoMsNow) - t1} ms with {nt} threads, {← rss} kB"
  return if (← bad.get) = 0 then 0 else 5

def usage := "bulk BASE.txt LIST.txt THREADS [MORE.txt]
BASE.txt  names of the common imports, one a line
LIST.txt  modules to check, one a line: name, or name, tab, path of the olean file. Without a path the file is looked for in the folders of LEAN_PATH
MORE.txt  not needed when all files lie in LEAN_PATH: paths of modules that may be read as data without a check, the same form (those of LIST.txt always may)
Result on stdout, one line a module: name, sha256 of the file, bytes, constants, microseconds, processor time of the thread in microseconds, ok or REFUSED and the reason, axioms that the module declares, other axioms than propext, Classical.choice, Quot.sound that its constants mention, unsafe or partial constants (not checked), imports, files read as data with their sha256 (also common modules that are used and to which no opened file leads), number of the run, 16 digits of the sha256 of the line up to here. Names with %XX for control characters, comma and percent sign. The first line: #run, number of the run, version, sha256 of the program, sha256 of the text that --common prints, number of common modules, of constants, start. OUT in the environment: the lines go to this file (OUT.part until the end) and not to stdout. When a run broke off, the same call takes over what OUT.part holds, see the README. LIMIT in the environment: how many files a module may read as data (5000). HINTS: a file with lines constant, tab, module, for constants that are far down. TRACE=1: names that need further files, on stderr. DRY=1: everything but the kernel, to measure the time of the rest, no line says ok
bulk --show LIST.txt               name, number of constants, axioms declared, all imports
bulk --chain BASE.txt THREADS [ONLY.txt]   the common modules themselves, each over the modules before it, from the empty environment on. The same lines. ONLY: lines for these modules, no others
bulk --common BASE.txt [THREADS]   the files of all common modules: name, sha256, bytes, constants
bulk --names LIST.txt THREADS DIR PARTS   records (name, statement, content, 24 more bits of the name with the place in the list and the sort of constant), four 64 bit numbers a constant, into DIR/<thread>_<part>.bin, part = name mod PARTS, and the files behind it into DIR/files_<thread>.tsv. KEY in the environment: a number drawn by lot, the same for all tables and for --where
bulk --where LIST.txt DIR PARTS CONSTANT..   the modules that hold these constants, from the table of --names, in the form of HINTS"

/-- the folders of LEAN_PATH and the library of the toolchain -/
def roots : IO (List System.FilePath) := do
  if (← searchPathRef.get).isEmpty then initSearchPath (← findSysroot)
  searchPathRef.get
/-- first column of a list -/
def names (f : String) : IO (Array Name) := return (← IO.FS.lines f).filterMap fun l => let n := ((l.splitOn "\t").headD "").trimAscii.toString; if n.isEmpty then none else some n.toName
def table (f : String) : IO (Array (Name × String)) := do
  let mut a := #[]
  let ps : Paths := { roots := ← roots }
  for l in (← IO.FS.lines f) do
    match l.splitOn "\t" with
    | [n, p] => a := a.push (n.toName, p)
    | [n] => unless n.trimAscii.isEmpty do a := a.push (n.toName, ← ps.find n.toName)
    | _ => unless l.trimAscii.isEmpty do throw <| IO.userError s!"bad line in {f}: {l}"
  return a

def hNames (l : List Name) : UInt64 := l.foldl (fun h n => mx h (hName n)) 41
def b2 (b : Bool) : UInt64 := if b then 1 else 2
/-- sort of constant, statement, content -/
unsafe def hConst (c : ConstantInfo) : HM (UInt64 × UInt64 × UInt64) := do
  let s := mx (hNames c.levelParams) (← hExpr c.type)
  match c with
  | .axiomInfo v => return (0, s, mx (mx 50 s) (b2 v.isUnsafe))
  | .defnInfo v => return (1, s, mx (mx (mx 51 s) (← hExpr v.value)) (match v.safety with | .safe => 1 | .unsafe => 2 | .partial => 3))
  | .thmInfo v => return (2, s, mx (mx 52 s) (← hExpr v.value))
  | .opaqueInfo v => return (3, s, mx (mx (mx 53 s) (← hExpr v.value)) (b2 v.isUnsafe))
  | .quotInfo v => return (4, s, mx (mx 54 s) (match v.kind with | .type => 1 | .ctor => 2 | .lift => 3 | .ind => 4))
  | .inductInfo v => return (5, s, [hNat v.numParams, hNat v.numIndices, hNames v.all, hNames v.ctors, hNat v.numNested, b2 v.isRec, b2 v.isUnsafe, b2 v.isReflexive].foldl mx (mx 55 s))
  | .ctorInfo v => return (6, s, [hName v.induct, hNat v.cidx, hNat v.numParams, hNat v.numFields, b2 v.isUnsafe].foldl mx (mx 56 s))
  | .recInfo v =>
    let mut h := [hNames v.all, hNat v.numParams, hNat v.numIndices, hNat v.numMotives, hNat v.numMinors, b2 v.k, b2 v.isUnsafe].foldl mx (mx 57 s)
    for r in v.rules do h := mx (mx (mx h (hName r.ctor)) (hNat r.nfields)) (← hExpr r.rhs)
    return (7, s, h)
def put (a : ByteArray) (x : UInt64) : ByteArray := Id.run do
  let mut a := a
  for i in [0:8] do a := a.push (x >>> (8 * i.toUInt64)).toUInt8
  return a
@[noinline] unsafe def names1 (d : ModuleData) (k : Nat) (np : UInt64) (bufs : Array ByteArray) : Array ByteArray := Id.run do
  let mut bufs := bufs
  let mut st : Std.HashMap USize UInt64 := {}
  for n in d.constNames, c in d.constants do
    let ((q, s, h), st') := (hConst c).run st
    st := st'
    let x := hName n
    bufs := bufs.modify (x % np).toNat fun a => put (put (put (put a x) s) h) ((hName2 n <<< 40) ||| (k.toUInt64 <<< 8) ||| q)
  return bufs
unsafe def namesW (l : Array (Name × String)) (i : IO.Ref Nat) (dir : String) (w np : Nat) : IO Nat := do
  let hs ← (Array.range np).mapM fun p => IO.FS.Handle.mk s!"{dir}/{w}_{p}.bin" .write
  -- which files the table was made from, `verdict.py` compares
  let fh ← IO.FS.Handle.mk s!"{dir}/files_{w}.tsv" .write
  fh.putStr s!"#key\t{key}\t{version}\n"
  let mut bufs : Array ByteArray := Array.replicate np ByteArray.empty
  let mut tot := 0
  repeat
    let k ← i.modifyGet fun k => (k, k + 1)
    if h : k < l.size then
      let ps ← parts l[k].2
      fh.putStr s!"{esc l[k].1}\t{(← shaParts (ps.map (·.toString))).1}\n"
      let ds ← readModuleDataParts ps
      let some d := ds.back? | throw <| IO.userError s!"no data in {l[k].2}"
      tot := tot + d.1.constNames.size
      bufs := names1 d.1 k np.toUInt64 bufs
      for r in ds.map (·.2) do r.free
      for p in [0:np] do
        if bufs[p]!.size > 1000000 then
          if let some h := hs[p]? then h.write bufs[p]!
          bufs := bufs.set! p ByteArray.empty
    else break
  for h in hs, b in bufs do h.write b
  return tot
@[noinline] unsafe def show1 (n : Name) (f : String) : IO (String × Array CompactedRegion) := do
  let ds ← readModuleDataParts (← parts f)
  let some d := ds.back? | throw <| IO.userError s!"no data in {f}"
  return (s!"{esc n}\t{d.1.constNames.size}\t{",".intercalate ((d.1.constants.toList.filter (· matches .axiomInfo _)).map (esc ·.name))}\t{",".intercalate ((importsOf (ds.map (·.1))).toList.map esc)}", ds.map (·.2))
unsafe def go (args : List String) : IO UInt32 := do
  match args with
  | ["--show", lf] =>
    for (n, f) in (← table lf) do
      let (s, rs) ← show1 n f
      IO.println s
      for r in rs do r.free
    return 0
  | "--chain" :: bf :: nt :: only =>
    discard roots
    let only ← only.head?.mapM fun f => return (← names f).foldl (·.insert ·) ({} : NameHashSet)
    return (← chain (← names bf) nt.toNat! only)
  | "--common" :: bf :: nt =>
    discard roots
    let base ← loadBase (← names bf)
    IO.print (commonText base (← baseFiles base ((nt.head?.bind String.toNat?).getD 8)))
    return 0
  | "--where" :: lf :: dir :: np :: cs =>
    let l ← table lf
    let np := np.toNat!.toUInt64
    let fs := (← System.FilePath.readDir dir).map (·.path)
    for c in cs do
      let h := hName c.toName
      for f in fs do
        unless f.toString.endsWith s!"_{(h % np).toNat}.bin" do continue
        let a ← IO.FS.readBinFile f
        let w := put ByteArray.empty h
        for i in [0:a.size / 32] do
          if a.extract (32 * i) (32 * i + 8) == w then
            let k := (List.range 8).foldl (fun s j => s + (a.get! (32 * i + 24 + j)).toNat <<< (8 * j)) 0
            if k >>> 40 == (hName2 c.toName).toNat then IO.println s!"{c}\t{(l[(k >>> 8) % 2 ^ 32]?.map (·.1)).getD .anonymous}"
    return 0
  | ["--names", lf, nt, dir, np] =>
    let l ← Runtime.markPersistent (← table lf)
    IO.FS.createDirAll dir
    let i ← IO.mkRef 0
    let t0 ← IO.monoMsNow
    let ts ← (List.range nt.toNat!).mapM fun w => IO.asTask (prio := .dedicated) (namesW l i dir w np.toNat!)
    let mut tot := 0
    for t in ts do tot := tot + (← IO.ofExcept t.get)
    IO.eprintln s!"modules: {l.size}, constants: {tot}, {(← IO.monoMsNow) - t0} ms with {nt} threads, {← rss} kB"
    return 0
  | _ => pure ()
  let (bf, lf, nt, more) ← match args with
    | [b, l, n] => pure (b, l, n, none)
    | [b, l, n, m] => pure (b, l, n, some m)
    | _ => IO.eprintln usage; return 2
  discard roots
  let t0 ← IO.monoMsNow
  let base ← loadBase (← names bf)
  let fs ← baseFiles base nt.toNat!
  let low ← Runtime.markPersistent (← lowOf base fs)
  let l ← table lf
  let ex ← match more with | some m => table m | none => pure #[]
  let mut path : Std.HashMap Name String := {}
  for (n, p) in ex ++ l do
    if low.pos.contains n then throw <| IO.userError s!"{n} is one of the common imports"
    if let some q := path[n]? then if q != p then throw <| IO.userError s!"{n} has two paths"
    path := path.insert n p
  let nc := base.constants.fold (fun k _ _ => k + 1) 0
  let t1 ← IO.monoMsNow
  let (out, old, fin) ← openOut (← runLine (commonText base fs) fs.size nc)
  let old ← Runtime.markPersistent old
  IO.eprintln s!"common imports: {fs.size} modules, {nc} constants, {t1 - t0} ms, {← rss} kB"
  let mut hint : Std.HashMap Name Name := {}
  if let some hf ← IO.getEnv "HINTS" then
    for l in (← IO.FS.lines hf) do
      if let [n, m] := l.splitOn "\t" then hint := hint.insert n.toName m.toName
  let pathP ← Runtime.markPersistent ({ tab := path, hint, roots := ← roots } : Paths)
  let lP ← Runtime.markPersistent l
  let i ← IO.mkRef 0
  let bad ← IO.mkRef 0
  let took ← IO.mkRef 0
  let dry := (← IO.getEnv "DRY").isSome
  let lim := ((← IO.getEnv "LIMIT").bind String.toNat?).getD 5000
  let nt := nt.toNat!
  if nt ≤ 1 then worker dry lim low pathP lP i out old bad took
  else
    let ts ← (List.range nt).mapM fun _ => IO.asTask (prio := .dedicated) (worker dry lim low pathP lP i out old bad took)
    for t in ts do IO.ofExcept t.get
  fin
  let t2 ← IO.monoMsNow
  IO.eprintln s!"modules: {l.size}, refused: {← bad.get}, taken over: {← took.get}, {t2 - t1} ms with {nt} threads, {← rss} kB"
  return if (← bad.get) = 0 then 0 else 5
end Bulk
unsafe def main (args : List String) : IO UInt32 := do
  Bulk.strict
  try Bulk.go args catch e => IO.eprintln s!"the call broke off: {e}"; return 4
