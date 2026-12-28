module
public import Lean
import all Lean.Environment
/-! FastCheck.lean (Lean 4.35.0). A checking program with a fast import: every constant of a module TOP goes through the kernel at trust level 0, over an environment that holds the constants of ALL modules below TOP.

HOW THE ENVIRONMENT IS MADE
1. Reading the modules: Lean's own `importModulesCore`, called once for an early part of the imports (may be hours before) and once for the imports of TOP. The function goes through an import list from left to right and keeps its state, so two calls give the state of one call.
2. The two tables name -> constant and name -> module: C threads (ftab.c) with the slots and the order of `Lean.finalizeImport`. A name that comes a second time is judged here by Lean's own private `subsumesInfo`, in the order of the modules, as finalizeImport does it; a second constant that neither replaces nor equals the first one ends the run (Lean: "environment already contains").
3. PROOF OF THE TABLES, with Lean's own look-up `Std.HashMap.get?`, many tasks: every constant of every module is found under its name, and it is the very object of the file (or, for a doubled name, one that Lean's own `subsumesInfo` puts above it: same kind, same statement); nothing else stands in the table: the entries are counted, and their number = the number of names whose entry is the object of their own file = number of names - doubles (an entry too much, or a name twice, would make it larger); with --deep every entry is looked at too: it stands in its slot, no name twice in a slot, and the constant carries the name under which it stands (Lean's import takes constNames from the file as well).
4. With --compare Lean's own finalizeImport runs on the same state, and both tables are compared entry by entry (small loads only).
6. FASTCHECK_STAGES=2 (with FASTCHECK_EARLY, FASTCHECK_LAZY=1, child processes, FASTCHECK_PARTS=2 or more): a load in two stages. Everything below the early root is entered, judged and asked for before the text comes (stage 1); behind GO only the modules that are new, over the whole table (stage 2). The text's own list of modules must begin with that of stage 1.
Not made: the states of the environment extensions (notation, simp sets, namespaces). The kernel does not use them; the text of TOP is not elaborated here, its compiled constants are checked.
5. With --table FILE (module TAB path, for every module outside the library) or --farm DIR (link folder DIR/Module/Path.olean) the files are mapped by many threads (fmap.c) in place of importModulesCore; the order of the modules is Lean's (walk over the import lists); checked here: every import of every module stands before it, all imports of TOP are there, and every module of the list is imported by a later one or by TOP.
USAGE: fastcheck [--threads N] [--deep] [--top-file FILE] [--table FILE | --farm DIR | --compare | --early FILE --wait FILE [--names N]] TOP      LEAN_PATH as for lean.  Last line: FASTCHECK OK .. or FASTCHECK FAIL ..; exit code 0 or 4. -/
open Lean
set_option linter.unusedVariables false

@[extern "ft_new"] opaque ftNew (nb1 nb2 threads io room : USize) : BaseIO USize
@[extern "ft_add"] opaque ftAdd (h : USize) (md ir : @& Array ModuleData) (lo hi : USize) : BaseIO USize
@[extern "ft_sizes"] opaque ftSizes (md ir : @& Array ModuleData) (which threads : USize) : BaseIO USize
@[extern "ft_count"] opaque ftCount (h w : USize) : BaseIO USize
@[extern "ft_dupn"] opaque ftDupN (h p : USize) : BaseIO USize
@[extern "ft_dupmod"] opaque ftDupMod (h p i : USize) : BaseIO USize
@[extern "ft_dupci"] opaque ftDupCi (h p i : USize) : BaseIO ConstantInfo
@[extern "ft_dupval"] opaque ftDupVal (h p i : USize) : BaseIO ConstantInfo
@[extern "ft_dupset"] opaque ftDupSet (h p i : USize) : BaseIO USize
@[extern "ft_duplink"] opaque ftDupLink (h p lo : USize) : BaseIO USize
@[extern "ft_dupprev"] opaque ftDupPrev (h p i : USize) : BaseIO ConstantInfo
@[extern "ft_dupvaddr"] opaque ftDupVAddr (h p i : USize) : BaseIO USize
@[extern "ft_fin"] opaque ftFin (h : USize) : BaseIO (Std.HashMap Name ConstantInfo × Std.HashMap Name ModuleIdx)
@[extern "ft_cputime"] opaque ftCpuTime (z : USize) : BaseIO USize   -- microseconds of processor time of the calling thread
@[extern "ft_digest"] opaque ftDigest1 (a : @& Std.HashMap Name ConstantInfo) (threads : USize) : BaseIO UInt64
@[extern "ft_digest"] opaque ftDigest2 (a : @& Std.HashMap Name ModuleIdx) (threads : USize) : BaseIO UInt64
@[extern "fm_new"] opaque fmNew (table : @& String) (threads : USize) : BaseIO USize
@[extern "fm_farm"] opaque fmFarm (dir : @& String) (threads max : USize) : BaseIO USize
@[extern "fm_run"] opaque fmRun (h : USize) (topfile : @& String) (imports : @& Array Import) : BaseIO USize
@[extern "fm_io"] opaque fmIo (h io mm : USize) : BaseIO USize
@[extern "fm_grow"] opaque fmGrow (h : USize) (table : @& String) : BaseIO USize
@[extern "fm_top"] opaque fmTop (h : USize) (im : @& Array Import) : BaseIO USize
@[extern "fm_libin"] opaque fmLibIn (h i : USize) : BaseIO USize
@[extern "fm_closeall"] opaque fmCloseAll (h : USize) : BaseIO USize
@[extern "fm_next"] opaque fmNext (h : USize) : BaseIO USize
@[extern "fm_add"] opaque fmAdd (h k v : USize) : BaseIO USize
@[extern "fm_res"] opaque fmRes (h k : USize) : BaseIO USize
@[extern "fm_fork"] opaque fmFork (h np nt : USize) (one : Bool) (md ir : @& Array ModuleData) (t1 : @& Std.HashMap Name ConstantInfo) (t2 : @& Std.HashMap Name ModuleIdx) (maps : @& Array (Std.HashMap Name Nat)) (lzb q K c : USize) : BaseIO USize
@[extern "fm_more"] opaque fmMore (h : USize) : BaseIO USize
@[extern "fm_late"] opaque fmLate (h : USize) : BaseIO USize
@[extern "fm_has"] opaque fmHas (h : USize) (n : @& Name) : BaseIO USize
-- FASTCHECK_SMALL=3 (two passes over the files), see fmap.c and ftab.c
@[extern "fm_pre"] opaque fmPre (h c : USize) : BaseIO USize
-- FASTCHECK_PARTS=K (the table in K parts, one after the other in memory), see fmap.c before `nodes`
@[extern "fm_parts"] opaque fmParts (h : USize) : BaseIO USize
@[extern "fm_part"] opaque fmPart (h c : USize) : BaseIO USize
@[extern "fm_partnum"] opaque fmPartNum (h c : USize) : BaseIO USize
@[extern "fm_partend"] opaque fmPartEnd (h : USize) : BaseIO USize
@[extern "ft_part"] opaque ftPart (h K c : USize) : BaseIO USize
@[extern "ft_partsum"] opaque ftPartSum (h c threads : USize) : BaseIO UInt64
@[extern "ft_digestp"] opaque ftDigestPart (a : @& Std.HashMap Name ConstantInfo) (K c threads : USize) : BaseIO UInt64
-- FASTCHECK_STAGES=2 (a load in two stages: everything below the early root before the text comes, the new modules behind GO), see fmap.c
@[extern "fm_stages"] opaque fmStages (h : USize) : BaseIO USize
@[extern "fm_stageend"] opaque fmStageEnd (h : USize) : BaseIO USize
@[extern "ft_stageend"] opaque ftStageEnd (h : USize) : BaseIO USize
@[extern "ft_dupfirst"] opaque ftDupFirst (h p i : USize) : BaseIO USize
@[extern "ft_libdiff"] opaque ftLibDiff (h c : USize) : BaseIO USize
@[extern "fm_samehead"] opaque fmSameHeadM (a b : @& Array ModuleData) (n : USize) : BaseIO USize
@[extern "fm_samehead"] opaque fmSameHeadN (a b : @& Array Name) (n : USize) : BaseIO USize
@[extern "fm_look"] opaque fmLook (h : USize) : BaseIO USize
@[extern "fm_sums"] opaque fmSums (h : USize) (md ir : @& Array ModuleData) (w : USize) : BaseIO USize
@[extern "fm_ahead"] opaque fmAhead (h m : USize) : BaseIO USize
@[extern "fm_mark"] opaque fmMark (h m : USize) : BaseIO USize
@[extern "fm_unmarked"] opaque fmUnmarked (h : USize) : BaseIO USize
@[extern "fm_lazy"] opaque fmLazy (h : USize) : BaseIO USize
@[extern "fm_blocks"] opaque fmBlocks (h : USize) : BaseIO USize
@[extern "fm_blk"] opaque fmBlk (h b : USize) : BaseIO USize
@[extern "fm_mod"] opaque fmMod (h b j : USize) : BaseIO USize
@[extern "fm_real"] opaque fmReal (h m : USize) : BaseIO USize
@[extern "fm_drop"] opaque fmDrop (h b : USize) : BaseIO USize
@[extern "fm_pin"] opaque fmPin (h a : USize) : BaseIO USize
@[extern "fm_visit"] opaque fmVisit (h m : USize) : BaseIO USize
@[extern "fm_impsum"] opaque fmImpSum (h : USize) (md : @& Array ModuleData) : BaseIO USize
@[extern "fm_nreal"] opaque fmNReal (h w : USize) : BaseIO USize
@[extern "ft_pre"] opaque ftPre (h p : USize) : BaseIO USize
@[extern "fm_lates"] opaque fmLates (h lo hi g n : USize) : BaseIO USize
@[extern "fm_bad"] opaque fmBad (h : USize) : BaseIO USize
@[extern "fm_err"] opaque fmErr (h : USize) : BaseIO String
@[extern "fm_nlib"] opaque fmNLib (h : USize) : BaseIO USize
@[extern "fm_lib"] opaque fmLib (h i : USize) : BaseIO Name
@[extern "fm_who"] opaque fmWho (h i : USize) : BaseIO String
@[extern "fm_order"] opaque fmOrder (h : USize) (ln : @& Array Name) (ld : @& Array ModuleData) : BaseIO USize
@[extern "fm_arr"] opaque fmArrM (h which : USize) (la : @& Array ModuleData) : BaseIO (Array ModuleData)
@[extern "fm_arr"] opaque fmArrN (h which : USize) (la : @& Array Name) : BaseIO (Array Name)
@[extern "ft_same"] opaque ftSame1 (a b : @& Std.HashMap Name ConstantInfo) : BaseIO USize
@[extern "ft_same"] opaque ftSame2 (a b : @& Std.HashMap Name ModuleIdx) : BaseIO USize

/-- threads for work that waits for disks (reading files, first touch of pages): environment FASTCHECK_IO, else as many as the others -/
def ioThreads (T : Nat) : IO USize := return (((← IO.getEnv "FASTCHECK_IO").bind (·.toNat?)).getD T).toUSize

/-- say something with the time since the start -/
def say (t0 : Nat) (s : String) : IO Unit := do
  IO.println s!"{((← IO.monoMsNow) - t0) / 1000} s: {s}"; (← IO.getStdout).flush

/-- the module data of a state, as the first lines of `finalizeImport` take them -/
def dataOf (s : ImportState) : IO (Array ModuleData × Array ModuleData) := do
  let modules := s.moduleNames.filterMap (s.moduleNameMap[·]?)
  if modules.size != s.moduleNames.size then throw <| IO.userError "a module name without a module"
  let md ← modules.mapM fun mod => do
    let some data := mod.mainModule? | throw <| IO.userError s!"missing data file for module {mod.module}"
    return data
  let ir ← modules.mapM fun mod => do
    let some data := mod.irData? false | throw <| IO.userError s!"missing IR data file for module {mod.module}"
    return data
  return (md, ir)

def slots (cap : Nat) : Nat := (cap * 4 / 3).nextPowerOfTwo

/-- the doubled names of partition p from number lo on, in the order of the modules; returns (doubles, replaced, first refusal) -/
def judgeDups (h : USize) (t1 : Std.HashMap Name ConstantInfo) (p lo : Nat) : IO (Nat × Nat × Option (Name × Nat)) := do
  let n := (← ftDupN h p.toUSize).toNat
  let mut rep := 0; let mut bad : Option (Name × Nat) := none
  for i in [lo:n] do
    let new ← ftDupCi h p.toUSize i.toUSize
    let prev ← ftDupVal h p.toUSize i.toUSize
    if subsumesInfo t1 new prev then let _ ← ftDupSet h p.toUSize i.toUSize; rep := rep + 1
    else if !subsumesInfo t1 prev new then
      if bad.isNone then bad := some (new.name, (← ftDupMod h p.toUSize i.toUSize).toNat)
  return (n - lo, rep, bad)

structure V1 where
  names : Nat := 0
  same : Nat := 0
  other : Nat := 0
  lost : Nat := 0
  wrong : Nat := 0
  idxOwn : Nat := 0
  idxEarlier : Nat := 0
  idxBad : Nat := 0
  mods : Nat := 0
  imps : Nat := 0
  impBad : Nat := 0
  extra : Nat := 0
  twice : Nat := 0

/-- FASTCHECK_STAGES=2: what the first stage leaves for the second one; in a load of one stage nothing (lo = 0) -/
structure Stage where
  lo : Nat := 0                    -- the number of its modules: they are the first ones of the text's list
  h : USize := 0                   -- the table
  nb : Nat × Nat := (0, 0)         -- its slots
  maps : Array (Std.HashMap Name Nat) := #[]   -- module name -> place
  tw : Nat := 0
  seen : Nat := 0                  -- names seen, entries, doubled names
  e1 : Nat := 0
  e2 : Nat := 0
  dn : Nat := 0
  dt : Nat × Nat := (0, 0)         -- doubled names judged, replaced
  v : V1 := {}                     -- its look-ups
  nums : Array UInt64 := #[]       -- of every part: the number of its slots and library entries before the look-ups
  ents : Array Nat := #[]          -- of every part: its entries
  dups : Array Nat := #[]          -- of every partition: its doubled names
  lib : ImportState := {}          -- Lean's state with the library modules
  names : Array Name := #[]        -- the list itself
  md : Array ModuleData := #[]
  ir : Array ModuleData := #[]

/-- FASTCHECK_PARTS=K (a power of two): the part of a name is given by the lowest bits of the number from which Lean's `Std.HashMap` takes the slot of a name (`mkIdx (hash)`, the scrambled hash). So all names of one slot belong to one part. If the C part had put a name into another part than this function says, the name would not be in the table when it is asked for: LOST. -/
def partOf (K : UInt64) (n : Name) : UInt64 :=
  let h := hash n; let f := h ^^^ (h >>> 32); let f := f ^^^ (f >>> 16)
  f &&& (K - 1)

/-- every constant of module m is found by Lean's own look-up: the very object that stands in the file (compared by address; the object itself is not opened, that would read all files as a whole). With K > 1 only the names of part c are asked for; the imports and the extra names of the module are looked at in round 0 -/
unsafe def checkModule (one lz : Bool) (md ir : Array ModuleData) (t1 : Std.HashMap Name ConstantInfo) (t2 : Std.HashMap Name ModuleIdx) (fh : USize) (maps : Array (Std.HashMap Name Nat)) (K c : UInt64) (m : Nat) (v0 : V1) : IO V1 := do
  let mut v := v0
  let d := md[m]!
  v := { v with mods := v.mods + 1 }
  if fh != 0 && c == 0 then
    for im in d.imports do
      v := { v with imps := v.imps + 1 }
      match maps[(im.module.hash % maps.size.toUInt64).toNat]![im.module]? with
      | some j => if j ≥ m then v := { v with impBad := v.impBad + 1 } else let _ ← fmMark fh j.toUSize
      | none => v := { v with impBad := v.impBad + 1 }
  for cname in d.constNames, cinfo in d.constants do
    if K != 1 && partOf K cname != c then continue
    v := { v with names := v.names + 1 }
    let mut r := t1[cname]?
    -- FASTCHECK_LAZY: only the parts of the file that a look-up needs were read. A name that is not found, or that has another constant than this file's, may be a doubled name whose text and statement were not read: the real file is put in place, and Lean is asked again
    if lz then
      let own := match r with | some ci => ptrEq ci cinfo | none => false
      if !own then
        let _ ← fmReal fh m.toUSize
        r := t1[cname]?
    match r with
    | none => v := { v with lost := v.lost + 1 }
    | some ci =>
      if ptrEq ci cinfo then v := { v with same := v.same + 1 }
      else if ci.name == cname && subsumesInfo t1 ci cinfo then v := { v with other := v.other + 1 }
      else v := { v with wrong := v.wrong + 1 }
    if !one then match t2[cname]? with
    | none => v := { v with idxBad := v.idxBad + 1 }
    | some k => if k.toNat == m then v := { v with idxOwn := v.idxOwn + 1 } else if k.toNat < m then v := { v with idxEarlier := v.idxEarlier + 1 } else v := { v with idxBad := v.idxBad + 1 }
  for x in (if c == 0 then ir[m]!.extraConstNames else #[]) do
    v := { v with extra := v.extra + 1 }
    if !one then match t2[x]? with
    | some k => if k.toNat ≤ m then pure () else v := { v with idxBad := v.idxBad + 1 }
    | none => v := { v with idxBad := v.idxBad + 1 }
  return v

/-- all modules, in blocks that the threads take one after the other -/
unsafe def checkModules (one : Bool) (md ir : Array ModuleData) (t1 : Std.HashMap Name ConstantInfo) (t2 : Std.HashMap Name ModuleIdx) (next : IO.Ref Nat) (step : Nat) (fh : USize := 0) (maps : Array (Std.HashMap Name Nat) := #[]) (lzb : Nat := 0) : IO V1 := do
  let mut v : V1 := {}
  -- FASTCHECK_SMALL=3 (fh ≠ 0): the order test of checkOrder is done here as well, so that every file is read once more only; the blocks of modules come in a mixed order (modules that stand side by side lie on one disk): block k * q mod nb, q without a common divisor with nb, so every block comes exactly once; the modules are counted
  -- FASTCHECK_LAZY=1 (lzb = the number of its blocks): the blocks are neighbours by address (fm_blocks); each module that comes is noted, a module that comes twice is counted, so that with the number of all modules each has come exactly once
  let nb := if lzb != 0 then lzb else (md.size + step - 1) / step
  let mut q := 1
  if fh != 0 then
    q := 1000003
    while Nat.gcd q nb != 1 do q := q + 2
  repeat
    let k ← next.modifyGet fun k => (k, k + 1)
    if k ≥ nb then break
    if lzb != 0 then
      let b := (k * q % nb).toUSize
      let n := (← fmBlk fh b).toNat
      for j in [0:n] do
        let m := (← fmMod fh b j.toUSize).toNat
        if (← fmVisit fh m.toUSize) != 0 then v := { v with twice := v.twice + 1 }
        v ← checkModule one true md ir t1 t2 fh maps 1 0 m v
      let _ ← fmDrop fh b
      continue
    let lo := k * q % nb * step
    let hi := min md.size (lo + step)
    if fh != 0 then
      for m in [lo:min hi (lo + 32)] do let _ ← fmAhead fh m.toUSize
    for m in [lo:hi] do
      if fh != 0 && m + 32 < hi then let _ ← fmAhead fh (m + 32).toUSize
      v ← checkModule one false md ir t1 t2 fh maps 1 0 m v
  return v

/-- FASTCHECK_LAZY: the work of one thread of a child process (fm_fork): the same blocks and the same look-ups as in checkModules, the numbers added in shared memory. 0 = done, 1 = an error -/
@[export g1_child_work]
unsafe def childWork (one : Bool) (md ir : Array ModuleData) (t1 : Std.HashMap Name ConstantInfo) (t2 : Std.HashMap Name ModuleIdx) (maps : Array (Std.HashMap Name Nat)) (fh lzb q K c : USize) : BaseIO USize := do
  let r ← (show IO V1 from do
    let mut v : V1 := {}
    repeat
      let k := (← fmNext fh).toNat
      if k ≥ lzb.toNat then break
      let b := (k * q.toNat % lzb.toNat).toUSize
      let n := (← fmBlk fh b).toNat
      for j in [0:n] do
        let m := (← fmMod fh b j.toUSize).toNat
        if (← fmVisit fh m.toUSize) != 0 then v := { v with twice := v.twice + 1 }
        v ← checkModule one true md ir t1 t2 fh maps K.toUInt64 c.toUInt64 m v
      let _ ← fmDrop fh b
    return v).toBaseIO
  match r with
  | .error _ => return 1
  | .ok v =>
    for (k, n) in [(1, v.names), (2, v.same), (3, v.other), (4, v.lost), (5, v.wrong), (6, v.idxOwn), (7, v.idxEarlier), (8, v.idxBad), (9, v.extra), (10, v.mods), (11, v.imps), (12, v.impBad), (13, v.twice)] do let _ ← fmAdd fh (Nat.toUSize k) n.toUSize
    return 0

/-- every entry of the slots lo .. hi-1: right slot for its name, no name twice in a slot; deep: the constant carries this name (opens every constant: small loads only; Lean's import takes that from the files too) -/
unsafe def checkSlots (deep : Bool) (t1 : Std.HashMap Name ConstantInfo) (next : IO.Ref Nat) (step : Nat) (K c : Nat) : IO (Nat × Nat) := do
  let b := t1.inner.inner.buckets
  let mut n := 0; let mut bad := 0
  repeat
    let lo ← next.modifyGet fun k => (k, k + step)
    if lo ≥ b.size then break
    for j in [lo:min b.size (lo + step)] do
      if K != 1 && j % K != c then continue
      let mut l := b[j]!
      repeat
        match l with
        | .nil => break
        | .cons k v tl =>
          n := n + 1
          let h := hash k; let f := h ^^^ (h >>> 32); let f := f ^^^ (f >>> 16)
          if (f &&& (b.size - 1).toUInt64).toNat != j || (deep && !(k == v.name)) then bad := bad + 1
          let mut r := tl
          repeat
            match r with
            | .nil => break
            | .cons k' _ tl' => if k == k' then bad := bad + 1
                                r := tl'
          l := tl
  return (n, bad)

/-- FASTCHECK_LAZY: the number of entries, and every pair of entries of one slot whose names have the same 64-bit hash. Two entries with the same name have the same hash and lie in the same slot, so if all these pairs are different names, no name stands twice in the table. The names are compared by Lean's own `==`, with the real files in their places (the second reading is over, all places are closed again, an access maps the file). In the usual mode the look-up shows a second entry by itself; in this mode it can meet a name of another file whose text is not in memory at that moment, and would pass it by (planted: faults3_v1.py, number 9). -/
unsafe def countTwins (t1 : Std.HashMap Name ConstantInfo) (next : IO.Ref Nat) (pairs : IO.Ref (Array (Name × Name))) (away : IO.Ref Nat) (step : Nat) (K c : Nat) : IO (Nat × Nat) := do
  let b := t1.inner.inner.buckets
  let mut n := 0; let mut bad := 0; let mut off := 0
  repeat
    let lo ← next.modifyGet fun k => (k, k + step)
    if lo ≥ b.size then break
    for j in [lo:min b.size (lo + step)] do
      if K != 1 && j % K != c then continue
      let mut l := b[j]!
      repeat
        match l with
        | .nil => break
        | .cons k _ tl =>
          n := n + 1
          let h := hash k
          -- the entry stands in the slot in which Lean's look-up seeks its name. A load in two stages asks for the names of the first stage before the new entries are put in front of theirs: if the lists of two slots were exchanged at that, every number would be right and only this one not
          let f := h ^^^ (h >>> 32); let f := f ^^^ (f >>> 16)
          if (f &&& (b.size - 1).toUInt64).toNat != j then off := off + 1
          let mut r := tl
          repeat
            match r with
            | .nil => break
            | .cons k' _ tl' =>
              if h == hash k' then
                pairs.modify (·.push (k, k'))
                if k == k' then bad := bad + 1
              r := tl'
          l := tl
  away.modify (· + off)
  return (n, bad)

/-- the numbers of two runs together -/
def V1.add (a b : V1) : V1 := { names := a.names + b.names, same := a.same + b.same, other := a.other + b.other, lost := a.lost + b.lost, wrong := a.wrong + b.wrong, idxOwn := a.idxOwn + b.idxOwn, idxEarlier := a.idxEarlier + b.idxEarlier, idxBad := a.idxBad + b.idxBad, extra := a.extra + b.extra, mods := a.mods + b.mods, imps := a.imps + b.imps, impBad := a.impBad + b.impBad, twice := a.twice + b.twice }

/-- the number of entries in all slots of the table; no name and no constant is touched -/
unsafe def countEntries (t1 : Std.HashMap Name ConstantInfo) (next : IO.Ref Nat) (step : Nat) : IO (Nat × Nat) := do
  let b := t1.inner.inner.buckets
  let mut n := 0
  repeat
    let lo ← next.modifyGet fun k => (k, k + step)
    if lo ≥ b.size then break
    for j in [lo:min b.size (lo + step)] do
      let mut l := b[j]!
      repeat
        match l with
        | .nil => break
        | .cons _ _ tl => n := n + 1; l := tl
  return (n, 0)

unsafe def tasks (n : Nat) (f : IO α) : IO (Array α) := do
  let ts ← (Array.range n).mapM fun _ => IO.asTask (prio := .dedicated) f
  ts.mapM fun t => IO.ofExcept t.get

def zeros (n : Nat) : ByteArray := Id.run do
  let mut a := ByteArray.emptyWithCapacity n
  for _ in [0:n] do a := a.push 0
  return a

/-- every import of every module stands before the module, and no module name stands twice (own small tables of Lean's HashMap, one for each task); every import of TOP has a place; every module of the list is named as an import by a later module or by TOP, so the list holds exactly the modules below TOP. Returns (imports, wrong ones, modules that nobody names) -/
unsafe def orderMaps (names : Array Name) (T : Nat) (old : Array (Std.HashMap Name Nat) := #[]) (lo : Nat := 0) : IO (Array (Std.HashMap Name Nat) × Nat) := do   -- old, lo: the tables of the first stage hold the first lo names already
  let k := T.toUInt64
  let parts ← (Array.range T).mapM fun t => IO.asTask (prio := .dedicated) do
    let mut m : Std.HashMap Name Nat := match old[t]? with | some m => m | none => Std.HashMap.emptyWithCapacity (names.size / T + 16)
    let mut tw := 0
    for h : i in [lo:names.size] do
      let n := names[i]
      if (n.hash % k).toNat == t then
        if m.contains n then tw := tw + 1
        m := m.insert n i
    return (← Runtime.markPersistent m, tw)
  let ps ← parts.mapM fun t => IO.ofExcept t.get
  let maps := ps.map (·.1)
  return (← Runtime.markPersistent maps, ps.foldl (fun a b => a + b.2) 0)

unsafe def checkOrder (names : Array Name) (md : Array ModuleData) (top : Array Import) (T : Nat) : IO (Nat × Nat × Nat) := do
  let k := T.toUInt64
  let (maps, tw) ← orderMaps names T
  let mut bad := tw
  let next ← IO.mkRef 0
  let rs ← tasks T do
    let mut n := 0; let mut b := 0; let mut named := zeros md.size
    repeat
      let lo ← next.modifyGet fun k => (k, k + 1024)
      if lo ≥ md.size then break
      for i in [lo:min md.size (lo + 1024)] do
        for im in md[i]!.imports do
          n := n + 1
          match maps[(im.module.hash % k).toNat]![im.module]? with
          | some j => if j ≥ i then b := b + 1 else named := named.set! j 1
          | none => b := b + 1
    return (n, b, named)
  let mut byTop := zeros md.size
  for im in top do
    match maps[(im.module.hash % k).toNat]![im.module]? with
    | some j => byTop := byTop.set! j 1
    | none => bad := bad + 1
  let marks ← Runtime.markPersistent ((rs.map (·.2.2)).push byTop)
  let nx ← IO.mkRef 0
  let us ← tasks T do
    let mut u := 0
    repeat
      let lo ← nx.modifyGet fun k => (k, k + 4096)
      if lo ≥ md.size then break
      for i in [lo:min md.size (lo + 4096)] do
        if !(marks.any fun a => a.get! i != 0) then u := u + 1
    return u
  return (rs.foldl (fun a b => a + b.1) 0, rs.foldl (fun a b => a + b.2.1) bad, us.foldl (· + ·) 0)

def oneLine (s : String) : String := (s.replace "\n" " | ").replace "\t" " "

/-- three small declarations over the environment of the run: a true theorem is accepted; a false one (1 = 2 by reflexivity) and one that rests on a name that nobody declares are refused by the kernel -/
def controls (env : Kernel.Environment) : IO (Bool × String) := do
  let nat := mkConst ``Nat; let one := mkRawNatLit 1; let two := mkRawNatLit 2; let u := [Level.succ Level.zero]
  let eq (a b : Expr) := mkApp3 (mkConst ``Eq u) nat a b; let rfl' (a : Expr) := mkApp2 (mkConst ``Eq.refl u) nat a
  let try' (n : Name) (ty v : Expr) : Option String := match env.addDeclCore 0 0 (.thmDecl { name := n, levelParams := [], type := ty, value := v, all := [n] }) none with
    | .ok _ => none
    | .error e => some (match e with | .unknownConstant .. => "unknown constant" | .declTypeMismatch .. => "type mismatch" | .thmTypeIsNotProp .. => "no proposition" | .appTypeMismatch .. => "type mismatch in an application" | .alreadyDeclared .. => "declared already" | _ => "refused")
  let a := try' `G1FastCheck.control.isTrue (eq one one) (rfl' one)
  let b := try' `G1FastCheck.control.isFalse (eq one two) (rfl' one)
  let c := try' `G1FastCheck.control.absent (eq one one) (mkConst `G1FastCheck.control.nobodyDeclaresThis)
  let w (x : Option String) := match x with | none => "accepted" | some s => s!"refused ({s})"
  return (a.isNone && b.isSome && c == some "unknown constant", s!"true theorem {w a}, false theorem {w b}, theorem on a missing name {w c}")

/-- the packages of the library; every other module needs a row in the table -/
def isLib (m : Name) : Bool :=
  [`Init, `Lean, `Std, `Lake, `Mathlib, `Batteries, `Aesop, `Qq, `ProofWidgets, `Plausible, `LeanSearchClient, `ImportGraph, `Cli].contains m.getRoot

/-! MORE MODULES A SECOND TIME THROUGH THE KERNEL (environment variable FASTCHECK_ALSO = "imports" for the direct imports of TOP that are no library modules, or a file with one module name a line). The environment of a run holds the constants of these modules already, so they are given to the kernel under new names: every name that the module itself declares gets the prefix G1Again, in the names, statements, proofs, constructors and recursors of the module; all other names stay. The module's own theorems therefore stand on the renamed ones, never on the ones that are there already; a constant that rests on itself finds nobody ("unknown constant"). Lean's own `replay` does the rest. One run over a text that imports the closing theorems of many inputs is then a full load for each of them. -/
def again : Name → Name
  | .anonymous => `G1Again
  | .str p s => .str (again p) s
  | .num p n => .num (again p) n

partial def againExpr (own : Std.HashSet Name) (e : Expr) : Expr :=
  e.replace fun
    | .const n ls => if own.contains n then some (.const (again n) ls) else none
    | .proj s i b => if own.contains s then some (.proj (again s) i (againExpr own b)) else none
    | _ => none

def againInfo (own : Std.HashSet Name) (c : ConstantInfo) : ConstantInfo :=
  let n (x : Name) : Name := if own.contains x then again x else x
  let v (y : ConstantVal) : ConstantVal := { y with name := n y.name, type := againExpr own y.type }
  match c with
  | .axiomInfo a => .axiomInfo { a with toConstantVal := v a.toConstantVal }
  | .defnInfo a => .defnInfo { a with toConstantVal := v a.toConstantVal, value := againExpr own a.value, all := a.all.map n }
  | .thmInfo a => .thmInfo { a with toConstantVal := v a.toConstantVal, value := againExpr own a.value, all := a.all.map n }
  | .opaqueInfo a => .opaqueInfo { a with toConstantVal := v a.toConstantVal, value := againExpr own a.value, all := a.all.map n }
  | .quotInfo a => .quotInfo a
  | .inductInfo a => .inductInfo { a with toConstantVal := v a.toConstantVal, all := a.all.map n, ctors := a.ctors.map n }
  | .ctorInfo a => .ctorInfo { a with toConstantVal := v a.toConstantVal, induct := n a.induct }
  | .recInfo a => .recInfo { a with toConstantVal := v a.toConstantVal, all := a.all.map n, rules := a.rules.map fun r => { r with ctor := n r.ctor, rhs := againExpr own r.rhs } }

/-- THE DATA OF THE INDUCTIVE TYPES. Lean's replay makes a type new out of its statement and its constructors and compares constructors and recursors whole; what stands beside the type in the file (number of parameters and indices, the types of the block, the constructors, nested, recursive, unsafe, reflexive) it does not compare. The kernel uses these data (is it a structure, may a field be taken), so they must be those that the kernel has made itself. `e` = the environment after the replay, `f` = the name under which the type stands there. Types that are not checked (unsafe) are passed over, as everywhere here. Result: the types with other data -/
def indOther (e : Kernel.Environment) (cs : Array ConstantInfo) : Array Name :=
  cs.filterMap fun c => match c with
    | .inductInfo a => if a.isUnsafe then none else match e.find? a.name with
      | some (.inductInfo x) => if x.numParams == a.numParams && x.numIndices == a.numIndices && x.all == a.all && x.ctors == a.ctors && x.numNested == a.numNested && x.isRec == a.isRec && x.isUnsafe == a.isUnsafe && x.isReflexive == a.isReflexive then none else some a.name
      | _ => some a.name
    | _ => none

/-- two constants field for field, the mark unsafe included -/
def sameInfo (x y : ConstantInfo) : Bool :=
  let v (a b : ConstantVal) : Bool := a.name == b.name && a.levelParams == b.levelParams && a.type == b.type
  match x, y with
  | .axiomInfo a, .axiomInfo b => v a.toConstantVal b.toConstantVal && a.isUnsafe == b.isUnsafe
  | .defnInfo a, .defnInfo b => v a.toConstantVal b.toConstantVal && a.value == b.value && a.hints == b.hints && a.safety == b.safety && a.all == b.all
  | .thmInfo a, .thmInfo b => v a.toConstantVal b.toConstantVal && a.value == b.value && a.all == b.all
  | .opaqueInfo a, .opaqueInfo b => v a.toConstantVal b.toConstantVal && a.value == b.value && a.isUnsafe == b.isUnsafe && a.all == b.all
  | .inductInfo a, .inductInfo b => v a.toConstantVal b.toConstantVal && a.numParams == b.numParams && a.numIndices == b.numIndices && a.all == b.all && a.ctors == b.ctors && a.numNested == b.numNested && a.isRec == b.isRec && a.isUnsafe == b.isUnsafe && a.isReflexive == b.isReflexive
  | .ctorInfo a, .ctorInfo b => v a.toConstantVal b.toConstantVal && a.induct == b.induct && a.cidx == b.cidx && a.numParams == b.numParams && a.numFields == b.numFields && a.isUnsafe == b.isUnsafe
  | .recInfo a, .recInfo b => v a.toConstantVal b.toConstantVal && a.all == b.all && a.numParams == b.numParams && a.numIndices == b.numIndices && a.numMotives == b.numMotives && a.numMinors == b.numMinors && a.rules == b.rules && a.k == b.k && a.isUnsafe == b.isUnsafe
  | _, _ => false

/-- THE ONE RULE. `env` = the environment before the replay, `e` = behind it, `m` = the constants of the file under the names with which they were given to the kernel. Everything that the kernel has added (the second map of the constants) is held against the file, BOTH WAYS: (a) each constant that the kernel has added stands in the file and is the same field for field, the mark unsafe included; (b) each constant of the file that the kernel has not added says unsafe or partial, and is no type of a block, no constructor and no recursor of a type that the kernel has added. Lean's replay passes over every constant that says unsafe or partial: so a constructor or a recursor that says so of itself, or one that is left out of the file, would otherwise pass unseen. Result: what does not fit -/
def oneRule (env e : Kernel.Environment) (m : Std.HashMap Name ConstantInfo) : Array String := Id.run do
  let added := e.constants.map₂.foldl (init := (#[] : Array (Name × ConstantInfo))) fun a n c => if (env.constants.map₂.find? n).isSome then a else a.push (n, c)
  let mut names : Std.HashSet Name := {}; let mut types : Std.HashSet Name := {}; let mut out : Array String := #[]
  for (n, x) in added do
    names := names.insert n
    if let .inductInfo _ := x then types := types.insert n
  for (n, x) in added do
    match m[n]? with
    | none => out := out.push s!"{n}: the kernel adds it, the file does not have it"
    | some c => if !sameInfo x c then out := out.push s!"{n}: the kernel has another constant than the file (kind, statement, proof, data or the mark unsafe)"
  for (n, c) in m do
    if names.contains n then continue
    if !(c.isUnsafe || c.isPartial) then out := out.push s!"{n}: the file has it, the kernel has not added it"
    else
      let of : List Name := match c with
        | .inductInfo a => n :: a.all
        | .ctorInfo a => [a.induct]
        | .recInfo a => a.all
        | _ => []
      if of.any types.contains then out := out.push s!"{n}: says unsafe or partial, but belongs to a type that is checked"
  return out

/-- (accepted, constants, text) -/
def recheck (env : Kernel.Environment) (d : ModuleData) : IO (Bool × Nat × String) := do
  let mut own : Std.HashSet Name := {}; let mut ax : Array Name := #[]; let mut nu := 0
  for c in d.constants do
    own := own.insert c.name
    if let .axiomInfo a := c then ax := ax.push a.name
    if c.isUnsafe || c.isPartial then nu := nu + 1
  if !ax.isEmpty then return (false, 0, s!"AXIOM constants in the module: {ax.toList.take 5}")
  if own.size != d.constants.size || d.constants.map (·.name) != d.constNames then return (false, 0, "a name twice, or constNames and constants do not fit")
  let mut m : Std.HashMap Name ConstantInfo := {}
  for c in d.constants do
    let c' := againInfo own c
    if (env.find? c'.name).isSome then return (false, 0, s!"{c'.name} is there already")
    m := m.insert c'.name c'
  if m.size != own.size then return (false, 0, "renaming is not one to one")
  try
    let e ← env.replay m
    let miss := d.constants.filter fun c => !c.isUnsafe && !c.isPartial && !(match e.find? (again c.name) with | some x => x.type == againExpr own c.type && x.levelParams == c.levelParams | none => false)
    if !miss.isEmpty then return (false, 0, s!"{miss.size} constants are not in the environment after the check: {(miss.map (·.name)).toList.take 3}")
    let io := indOther e (d.constants.map (againInfo own))
    if !io.isEmpty then return (false, 0, s!"{io.size} inductive types whose data in the file are not those that the kernel makes: {io.toList.take 3}")
    let ru := oneRule env e m
    if !ru.isEmpty then return (false, 0, s!"{ru.size} constants of the kernel and of the file are not the same: {ru.toList.take 3}")
    return (true, d.constants.size, s!"{d.constants.size} constants through the kernel (unsafe or partial, not checked: {nu})")
  catch ex => return (false, 0, oneLine (toString ex))

/-! THE LIGHT FORM OF THE SECOND PASS (FASTCHECK_LOGIC=1): the form LOGIC=1 of the program in the folder kernel-over-compiled-files, over the one great environment. The functions from boolRefl to logicOf are those of its Bulk.lean, letter by letter: a closed `@Eq.refl Bool b` where an equation of two closed Booleans is expected gives way to a new axiom of exactly this equation; everything else goes to the kernel as it stands. What a line then says: the constants of the module follow from what the imports say and from the listed equations; how many these are stands in the line. A module whose light form is refused goes through whole at once, and its line says so. -/
@[extern "bulk_sha_str"] opaque shaStr (s : @& String) : String
/-! that program's check of the numbers that a file stores with its names and terms -/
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
/-! that program's sum over the equations -/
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
unsafe def logicOf (typeOf : Name → Option ConstantInfo) (news : Std.HashMap Name ConstantInfo) : Std.HashMap Name ConstantInfo × Array ConstantInfo × Option Name := Id.run do
  let mut l := news
  let mut places : Array ConstantInfo := #[]
  for (n, c) in news do
    let .thmInfo v := c | continue
    let (e, s) := (cutTop typeOf n v.levelParams v.type v.value).run {}
    if s.aux.isEmpty then continue
    l := l.insert n (.thmInfo { v with value := e })
    for a in s.aux do
      -- a name that is taken already: the module goes to the kernel as it is
      if l.contains a.name || (typeOf a.name).isSome then return (news, #[], some a.name)
      l := l.insert a.name a
    places := places ++ s.aux
  return (l, places, none)

/-- what the light form may change, asked before the kernel: every constant of the file keeps name, kind, universe names, statement and data, only the proof of a theorem may be another one; what comes new are axioms, each an equation of two closed Booleans; nothing else -/
def lightFault (m l : Std.HashMap Name ConstantInfo) (places : Array ConstantInfo) : Option String := Id.run do
  if l.size != m.size + places.size then return some "other constants than those of the file and the equations"
  for (n, c) in m do
    match c, l[n]? with
    | .thmInfo a, some (.thmInfo b) => if !(a.name == b.name && a.levelParams == b.levelParams && a.type == b.type && a.all == b.all) then return some s!"{n}: another statement"
    | c, some b => if !sameInfo c b then return some s!"{n}: changed"
    | _, none => return some s!"{n}: gone"
  for p in places do
    match p with
    | .axiomInfo a =>
      let t := a.type
      if m.contains a.name || !(l[a.name]? matches some (.axiomInfo _)) then return some s!"{a.name}: an equation under a name of the file"
      if a.isUnsafe || !(t.isAppOfArity ``Eq 3 && t.appFn!.appFn!.appArg!.isConstOf ``Bool && !t.hasLooseBVars && !t.hasFVar && !t.hasMVar) then return some s!"{a.name}: no equation of two closed Booleans"
    | _ => return some "something else than an axiom came new"
  return none

/-- the prefix G1Again taken back -/
partial def unAgain (bk : Std.HashMap Name Name) (e : Expr) : Expr :=
  e.replace fun
    | .const n ls => (bk[n]?).map fun x => .const x ls
    | .proj s i b => (bk[s]?).map fun x => .proj x i (unAgain bk b)
    | _ => none

/-- as `recheck`, in the light form: the same questions before and behind the kernel (names, axioms of the file, types and their data, the one rule both ways, here against what was given to the kernel) -/
unsafe def recheckLogic (env : Kernel.Environment) (d : ModuleData) : IO (Bool × Nat × String) := do
  let mut own : Std.HashSet Name := {}; let mut ax : Array Name := #[]; let mut nu := 0
  for c in d.constants do
    own := own.insert c.name
    if let .axiomInfo a := c then ax := ax.push a.name
    if c.isUnsafe || c.isPartial then nu := nu + 1
  if !ax.isEmpty then return (false, 0, s!"AXIOM constants in the module: {ax.toList.take 5}")
  if own.size != d.constants.size || d.constants.map (·.name) != d.constNames then return (false, 0, "a name twice, or constNames and constants do not fit")
  -- the stored numbers, as the program in the folder kernel-over-compiled-files asks them
  let mut st : Seen := {}
  let imn : Array Name := d.imports.map fun (i : Import) => i.module
  let (okn, s1) := (do return (← imn.allM okN) && (← d.constNames.allM okN) : Look Bool).run st
  st := s1
  if !okn then return (false, 0, "a hash that the file stores with the name of an import or a constant is wrong")
  for c in d.constants do
    let (o, s2) := (okC c).run st
    st := s2
    if !o then return (false, 0, s!"a number that the file stores with the terms of {c.name} (hash, loose variables) is wrong")
  -- an axiom beside the three that one of the constants names (sorryAx and the like)
  let ow := own
  let axs : Array Name := st.men.toArray.filter fun (n : Name) => !ow.contains n && n != ``propext && n != ``Classical.choice && n != ``Quot.sound && (match env.find? n with | some (.axiomInfo _) => true | _ => false)
  if !axs.isEmpty then return (false, 0, s!"names the axiom {axs.toList.take 3}")
  let mut m : Std.HashMap Name ConstantInfo := {}
  let mut back : Std.HashMap Name Name := {}
  for c in d.constants do
    let c' := againInfo own c
    if (env.find? c'.name).isSome then return (false, 0, s!"{c'.name} is there already")
    m := m.insert c'.name c'
    back := back.insert c'.name c.name
  if m.size != own.size || back.size != own.size then return (false, 0, "renaming is not one to one")
  let mut why := ""
  try
    let mm := m
    let (l, places, taken) := logicOf (fun n => (mm[n]?).orElse fun _ => env.find? n) mm
    if let some f := lightFault mm l places then throw <| IO.userError s!"light form: {f}"
    let e ← env.replay l
    let miss := d.constants.filter fun c => !c.isUnsafe && !c.isPartial && !(match e.find? (again c.name) with | some x => x.type == againExpr own c.type && x.levelParams == c.levelParams | none => false)
    if !miss.isEmpty then throw <| IO.userError s!"{miss.size} constants are not in the environment after the check: {(miss.map (·.name)).toList.take 3}"
    let io := indOther e (d.constants.map (againInfo own))
    if !io.isEmpty then throw <| IO.userError s!"{io.size} inductive types whose data in the file are not those that the kernel makes: {io.toList.take 3}"
    let ru := oneRule env e l
    if !ru.isEmpty then throw <| IO.userError s!"{ru.size} constants of the kernel and of the file are not the same: {ru.toList.take 3}"
    -- that program's sum: over the equations with the module's own names, as they stand in the file
    let bk := back
    let own' : Array ConstantInfo := places.map fun p => match p with
      | .axiomInfo a => .axiomInfo { a with type := unAgain bk a.type }
      | c => c
    return (true, d.constants.size, s!"LOGIC ok, left {places.size} computations of {d.constants.size} constants{match taken with | some n => s!", whole because the name {n} is taken" | none => if places.isEmpty then "" else s!", sum {sumOf own'}"} (unsafe or partial, not checked: {nu})")
  catch ex => why := oneLine (toString ex)
  let (ok, n, t) ← recheck env d
  if ok then return (true, n, s!"LOGIC ok, left 0 computations of {n} constants, whole because the form without computations was refused: {(why.take 160).toString} (unsafe or partial, not checked: {nu})")
  return (false, n, t)

/-- from the arrays of all modules in order: tables, their proof, the environment, the kernel. FASTCHECK_STAGES=2: called twice. `first` = the first stage: it ends when the tables are proved for its modules, and leaves what it has found there. `st` = what the first stage has left: then only the modules from st.lo on are entered, judged and asked for, over the whole table -/
unsafe def finish (t0 : Nat) (top : Name) (tmd : ModuleData) (T : Nat) (names : Array Name) (md ir : Array ModuleData) (h0 : USize) (done : Nat) (nb0 : Nat × Nat) (state? : Option ImportState) (deep : Bool) (fh : USize := 0) (st : Stage := {}) (first : Option (IO.Ref Stage) := none) : IO UInt32 := do
  let mut h := h0; let mut nb := nb0
  let sg := if first.isSome then "STAGE 1: " else if st.lo != 0 then "STAGE 2: " else ""
  -- FASTCHECK_COMPACT=1: the table name -> module number is left out (an empty map). In Lean only the elaborator reads it (getModuleIdxFor?, realized constants), the kernel never; it saves half of the memory of the tables
  -- FASTCHECK_SMALL=1 or 2: as COMPACT, and the keys of the table are copies of the Name objects (ftab.c), so the texts of the names stay in the files and may leave the memory
  let small := h0 == 0 && ((← IO.getEnv "FASTCHECK_SMALL") == some "1" || (← IO.getEnv "FASTCHECK_SMALL") == some "2" || fh != 0)
  let one := h0 == 0 && ((← IO.getEnv "FASTCHECK_COMPACT") == some "1" || small)
  let nc := (← if fh != 0 then fmSums fh md ir 0 else ftSizes md ir 0 (← ioThreads T)).toNat; let nx := (← if fh != 0 then fmSums fh md ir 1 else ftSizes md ir 1 (← ioThreads T)).toNat
  say t0 s!"{sg}NAMES {nc} constants, {nx} extra names; Lean's own tables would have {slots nc} and {slots (nc + nx)} slots"
  if st.lo != 0 then h := st.h; nb := st.nb     -- the table of the first stage goes on
  if h == 0 then
    -- FASTCHECK_SLOTS=k: 2^k slots (at least 256, at most Lean's own number), for a text whose table would not fit otherwise. Lean's `Std.HashMap.get?` takes the slot from the number of slots that the table has, so it finds every name in any power of two; the lists in the slots only get longer. Every name is looked up afterwards as always. The room for the entries stays that of Lean's own number of slots
    let ks := ((← IO.getEnv "FASTCHECK_SLOTS").bind String.toNat?).getD 0
    if first.isSome && ks == 0 then IO.println "FASTCHECK FAIL FASTCHECK_STAGES wants FASTCHECK_SLOTS: the number of names of the text is not known yet"; return 4
    let sl (n : Nat) : Nat := if ks == 0 then slots n else if first.isSome then 2 ^ ks else min (slots n) (2 ^ ks)
    nb := (max 256 (sl nc), max 256 (sl (nc + nx)))
    if ks != 0 then say t0 s!"SLOTS CHOSEN: the tables get {nb.1} and {if one then 0 else nb.2} slots; Lean's own number would be {slots nc} and {slots (nc + nx)}"
    let room := max 256 (slots nc) / 4 * 3 + (if one then 192 else max 256 (slots (nc + nx)) / 4 * 3)
    h ← ftNew nb.1.toUSize (if one then 0 else nb.2).toUSize T.toUSize (← ioThreads T) room.toUSize
  let io := (← ioThreads T).toNat
  let lz := fh != 0 && (← fmLazy fh) != 0
  let procs := (((← IO.getEnv "FASTCHECK_PROCS").bind (·.toNat?)).getD 16)
  let forked := lz && procs > 1
  -- FASTCHECK_PARTS=K: K rounds over the parts of the table. Round c enters the names of part c, judges their doubles, asks for every name of part c of every module, counts the slots of part c. The table `t1` is the same block of slots in every round; what stands in the slots of the earlier parts is not touched any more (shown at the end by ftPartSum and fmPartEnd). K = 1: one round, nothing else than before
  let kp ← if fh != 0 then fmParts fh else pure 1
  let K := if forked then kp.toNat else 1
  if !forked && kp != 1 then IO.println "FASTCHECK FAIL FASTCHECK_PARTS without child processes"; return 4
  if sg != "" && K < 2 then IO.println "FASTCHECK FAIL FASTCHECK_STAGES without FASTCHECK_PARTS"; return 4
  let fr (p : Nat) : Nat := st.dups[p]?.getD 0     -- the doubled names of partition p that the first stage has judged
  let mut t1 : Std.HashMap Name ConstantInfo := {}; let mut t2 : Std.HashMap Name ModuleIdx := {}
  let mut maps := st.maps; let mut tw := st.tw; let mut lzb := 0
  let mut seen := st.seen; let mut e1 := st.e1; let mut e2 := st.e2; let mut dn := st.dn
  let mut dt := st.dt              -- doubled names judged, replaced by the later one
  let mut v := st.v                -- the look-ups of all rounds
  let mut ents : Array Nat := #[]  -- the entries of every part
  let mut look : Option (Task (Except IO.Error USize)) := none
  let mut offs := 0                -- entries that do not stand in the slot of their name
  let mut w := (0, 0)              -- entries counted in all rounds, the same name twice in a slot
  let mut nums : Array UInt64 := #[]
  let digs := (← IO.getEnv "FASTCHECK_DIGESTS") != some "0"; let mut dg : UInt64 := 0   -- the number of the table: the sum over the parts
  let mut fits := 0                -- rounds in which as many names were asked as entered, and as many entries counted as made
  for c in [0:K] do
    let s0 := seen; let e0 := e1
    let tag := if K == 1 then "" else s!"{sg}PART {c + 1} of {K}: "
    if K > 1 then
      let _ ← fmPart fh c.toUSize
      let _ ← ftPart h K.toUSize c.toUSize
      -- second stage: the pieces of this part are back with their old numbers (fmPart), its slots and library entries are compared here, before anything new is linked
      if st.lo != 0 then
        if st.nums[c]? != some (← ftPartSum h c.toUSize T.toUSize) then IO.println "FASTCHECK FAIL a part of the table was changed between the two stages"; return 4
    if fh != 0 then let _ ← ftPre h (← fmPre fh c.toUSize)
    let _ ← ftAdd h md ir (max done st.lo).toUSize md.size.toUSize
    let (a1, a2) ← ftFin h
    let a1 ← Runtime.markPersistent a1; let a2 ← Runtime.markPersistent a2
    t1 := a1; t2 := a2
    seen := (← ftCount h 0).toNat; e1 := (← ftCount h 1).toNat; e2 := (← ftCount h 2).toNat; dn := (← ftCount h 3).toNat
    let d0 := dn - dt.1              -- the doubled names of this round; they lie in the partitions p with p % K = c
    if one then say t0 s!"{tag}COMPACT: the table name -> module number is not made; the kernel does not read it"
    if small then say t0 s!"{tag}SMALL: the keys of the table are copies of the names' heads (32 bytes); nothing of the module files is kept in memory"
    if fh != 0 then say t0 s!"{tag}TWO PASSES: the entries were made while the files were read for the first time; look-up and order test read each file once more"
    say t0 s!"{tag}TABLES {nb.1} and {if one then 0 else nb.2} slots: {seen} names seen, {e1} and {e2} entries, {dn} doubles"
    -- Lean goes through the occurrences c₀, c₁, .. of a name in the order of the modules and puts the later one in place of the kept one whenever `subsumesInfo later kept` holds (finalizeImport). If this holds for every occurrence against the one directly before it, Lean keeps c₁, then c₂, .. and refuses nothing. So all these pairs are judged first, by the same `subsumesInfo`, with many threads: the statements lie all over the files, and one helper name can stand in a million modules; one thread that reads them one after the other needs half an hour when the memory is full. If one pair fails, the loop itself decides, in order (judgeDups)
    let mut chain := false
    if d0 > 0 then
      let pl ← IO.mkRef 0
      let ls ← tasks (min T 256) do
        let mut q := 0
        repeat
          let p ← pl.modifyGet fun k => (k, k + 1)
          if p ≥ 256 then break
          if p % K == c then q := q + (← ftDupLink h p.toUSize (fr p).toUSize).toNat
        return q
      let mut un : Array (Nat × Nat) := #[]
      for p in [0:256] do
        if p % K != c then continue
        let n := (← ftDupN h p.toUSize).toNat - fr p
        for b in [0:n / 64 + 1] do un := un.push (p, b)
      let us ← Runtime.markPersistent un
      let nx ← IO.mkRef 0
      let ok ← tasks (min (← ioThreads T).toNat 1024) do
        let mut q := 0
        repeat
          let u ← nx.modifyGet fun k => (k, k + 1)
          if u ≥ us.size then break
          let (p, b) := us[u]!; let n := (← ftDupN h p.toUSize).toNat
          for i in [fr p + 64 * b:min n (fr p + 64 * b + 64)] do
            if subsumesInfo a1 (← ftDupCi h p.toUSize i.toUSize) (← ftDupPrev h p.toUSize i.toUSize) then q := q + 1
        return q
      let oks := ok.foldl (· + ·) 0
      chain := ls.foldl (· + ·) 0 == d0 && oks == d0
      say t0 s!"{tag}DOUBLES: {oks} of {d0} later occurrences may stand in place of the occurrence before them{if chain then "" else "; the loop of Lean decides, in order"}"
    let pr ← IO.mkRef 0
    let again ← IO.mkRef (0, 0, 0)   -- second stage: names of the first one that have a later constant now (all, those of the library), wrong ones
    let ds ← tasks (min T 256) do
      let mut a := (0, 0, (none : Option (Name × Nat)))
      repeat
        let p ← pr.modifyGet fun k => (k, k + 1)
        if p ≥ 256 then break
        if p % K != c then continue
        let n := (← ftDupN h p.toUSize).toNat
        -- second stage: the constants of the first stage that stand in the table under the names that come again
        let mut old : Array (ConstantInfo × USize) := #[]
        if st.lo != 0 && d0 > 0 then
          for i in [fr p:n] do
            let k ← ftDupFirst h p.toUSize i.toUSize
            if k != 0 then old := old.push (← ftDupPrev h p.toUSize i.toUSize, k)
        if chain then
          for i in [fr p:n] do let _ ← ftDupSet h p.toUSize i.toUSize
          a := (a.1 + (n - fr p), a.2.1 + (n - fr p), a.2.2)
        else
          let (n, r, b) ← judgeDups h a1 p (fr p)
          a := (a.1 + n, a.2.1 + r, a.2.2 <|> b)
        -- and these names are asked for again after the change, as a module of the first stage would do it: either its own constant stands there still, or a later one that Lean's rule puts above it
        for (o, k) in old do
          match a1[o.name]? with
          | some ci =>
            if ptrEq ci o then pure ()
            else if ci.name == o.name && subsumesInfo a1 ci o then again.modify fun (x, y, z) => (x + 1, y + (if k == 2 then 1 else 0), z)
            else again.modify fun (x, y, z) => (x, y, z + 1)
          | none => again.modify fun (x, y, z) => (x, y, z + 1)
      return a
    let d := ds.foldl (fun a b => (a.1 + b.1, a.2.1 + b.2.1, a.2.2 <|> b.2.2)) (0, 0, none)
    if let some (n, m) := d.2.2 then
      IO.println s!"FASTCHECK FAIL import {names[m]!} failed, environment already contains '{n}' from {match a2[n]? with | some k => toString names[k.toNat]! | none => "an earlier module"}"
      return 4
    dt := (dt.1 + d.1, dt.2 + d.2.1)
    say t0 s!"{tag}DOUBLES judged {d.1}, replaced by the later one {d.2.1}, refused 0"
    let (ag, al, aw) ← again.get
    if st.lo != 0 then
      say t0 s!"{tag}NAMES OF THE FIRST STAGE that a new module declares again: {ag} have the later constant now, asked for once more with Std.HashMap.get?, same statement (library names among them {al}), WRONG {aw}"
      if aw != 0 then IO.println "FASTCHECK FAIL a name of the first stage is not right after the new modules were entered"; return 4
    let r1 ← IO.mkRef 0
    if c == 0 && fh != 0 then
      let (ma, mt) ← orderMaps names T maps st.lo
      maps := ma; tw := tw + mt
    let om := maps
    if lz then
      let _ ← fmCloseAll fh
      -- the constants that stand in the table for doubled names are asked for by other modules as well: their files are mapped for good before the second reading
      let pq ← IO.mkRef 0
      let _ ← tasks (min (max T io) 1024) do
        let mut q := 0
        repeat
          let u ← pq.modifyGet fun k => (k, k + 1)
          if u ≥ 256 * 64 then break
          let p := u / 64
          if p % K != c then continue
          let n := (← ftDupN h p.toUSize).toNat - fr p; let g := (n + 63) / 64
          for i in [fr p + g * (u % 64):fr p + min n (g * (u % 64 + 1))] do let r ← fmPin fh (← ftDupVAddr h p.toUSize i.toUSize); q := q + r.toNat
        return q
      if c == 0 then lzb := (← fmBlocks fh).toNat
      say t0 s!"{tag}LAZY: {lzb} blocks for the second reading; files mapped until now {← fmNReal fh 0}, for good {← fmNReal fh 1}"
    -- the numbers of part c, now that its entries are linked and its doubled names judged: at the end every piece, slot and library entry must still give them
    if K > 1 then
      let bad ← fmPartNum fh c.toUSize
      -- second stage: in the pieces and library entries of the first one nothing has changed but key and constant of the names counted above
      if bad != 0 || (st.lo != 0 && (← ftLibDiff h c.toUSize).toNat != al) then IO.println s!"FASTCHECK FAIL entries of the first stage were changed ({bad} pieces)"; return 4
      nums := nums.push (← ftPartSum h c.toUSize T.toUSize)
    let mut v0 : V1 := {}
    if forked && lzb != 0 then     -- lzb = 0: no module to ask for
      let mut q := 1000003
      while Nat.gcd q lzb != 1 do q := q + 2
      if (← fmFork fh procs.toUSize ((max T (min 1024 io) + procs - 1) / procs).toUSize one md ir a1 a2 om lzb.toUSize q.toUSize K.toUSize c.toUSize) == 0 then IO.println "FASTCHECK FAIL a child process of the second reading did not end well"; return 4
      let g := fun (k : Nat) => do let x ← fmRes fh k.toUSize; pure x.toNat
      v0 := { names := ← g 1, same := ← g 2, other := ← g 3, lost := ← g 4, wrong := ← g 5, idxOwn := ← g 6, idxEarlier := ← g 7, idxBad := ← g 8, extra := ← g 9, mods := ← g 10, imps := ← g 11, impBad := ← g 12, twice := ← g 13 }
    let x ← if forked then pure #[v0] else tasks (if small then max T (min 1024 io) else T) (checkModules one md ir a1 a2 r1 256 fh om lzb)
    let x := x.foldl V1.add {}
    v := v.add x
    -- the names of the first stage that have a later constant now no longer have the object of their own file
    v := { v with same := v.same - ag, other := v.other + ag }
    -- two stages, behind the last look-up: every file once more, while the rest goes on
    if st.lo != 0 && c + 1 == K then look := some (← IO.asTask (prio := .dedicated) (fmLook fh))
    say t0 s!"{tag}LOOK-UP of every constant with Std.HashMap.get?: {x.names} names, {x.same} the object of the file, {x.other} doubled with the same statement, LOST {x.lost}, WRONG {x.wrong}; module numbers own {x.idxOwn}, earlier {x.idxEarlier}, WRONG {x.idxBad}; extra names {x.extra}"
    let r2 ← IO.mkRef 0
    -- Nothing else stands in the table: the look-up has found every name, and `v.same` names have as their entry the very object of their own file, so the table has at least that many entries; it is enough to count them: an entry of another name, or a second entry of the same name, would make the number larger. With --deep every entry is looked at as well (its slot, no name twice in it). With K > 1: the slots of this part, while they are in memory
    let tws ← IO.mkRef #[]; let away ← IO.mkRef 0
    let y ← tasks T (if deep then checkSlots deep a1 r2 65536 K c else if lz then countTwins a1 r2 tws away 65536 K c else countEntries a1 r2 65536)
    let y := y.foldl (fun a b => (a.1 + b.1, a.2 + b.2)) (0, 0)
    w := (w.1 + y.1, w.2 + y.2)
    offs := offs + (← away.get)
    say t0 s!"{tag}SLOTS: {y.1} entries in the table, {x.same} names have the object of their own file as entry, {if deep then s!"looked at one by one, WRONG {y.2}" else "counted"}; size field {a1.size}"
    if lz then say t0 s!"{tag}LAZY: modules looked at {x.mods}, twice {x.twice}; imports {x.imps}, in the first reading {← fmImpSum fh md}; files mapped {← fmNReal fh 0}"
    if lz && !deep then
      let ps ← tws.get
      say t0 s!"{tag}LAZY: pairs of entries with the same 64-bit hash of the name {ps.size}, of these the same name {y.2}; entries that do not stand in the slot of their name {← away.get}"
      for (x, y) in ps.extract 0 40 do IO.println s!"SAME HASH {hash x}\t{x}\t{y}\t{if x == y then "THE SAME NAME" else "different names"}"
    -- second stage: the slots hold the entries of the first one and the new ones; the new names with their own object are the new entries and the names of the first stage that got the later constant
    let en := st.ents[c]?.getD 0
    ents := ents.push y.1
    if x.names == seen - s0 && x.same + x.other == x.names && y.1 == en + (e1 - e0) && x.same == (e1 - e0) + ag then fits := fits + 1
    if K > 1 && digs then dg := dg + (← ftDigestPart a1 K.toUSize c.toUSize T.toUSize)
  if K > 1 then
    -- all parts are what they were before their names were asked for: the pieces (those on the disk are read once more), the slots, the entries of the library
    if first.isNone then
      let bad := (← fmPartEnd fh).toNat; let mut good := 0
      for c in [0:K] do if nums[c]? == some (← ftPartSum h c.toUSize T.toUSize) then good := good + 1
      say t0 s!"PARTS: the table is whole, {K} parts; slots and library entries as before the look-ups of their part: {good} of {K}; pieces with another content than then: {bad}; rounds in which the names asked are as many as the names entered and the entries counted as many as made: {fits}"
      if bad != 0 || good != K then IO.println "FASTCHECK FAIL a part of the table was changed after it was made"; return 4
    if sg != "" then say t0 s!"{if first.isSome then "STAGE 1, all its parts" else "BOTH STAGES together, the table that the kernel reads"}:"
    say t0 s!"TABLES {nb.1} and {if one then 0 else nb.2} slots: {seen} names seen, {e1} and {e2} entries, {dn} doubles"
    say t0 s!"DOUBLES judged {dt.1}, replaced by the later one {dt.2}, refused 0"
    say t0 s!"LOOK-UP of every constant with Std.HashMap.get?: {v.names} names, {v.same} the object of the file, {v.other} doubled with the same statement, LOST {v.lost}, WRONG {v.wrong}; module numbers own {v.idxOwn}, earlier {v.idxEarlier}, WRONG {v.idxBad}; extra names {v.extra}"
    say t0 s!"SLOTS: {w.1} entries in the table, {v.same} names have the object of their own file as entry, {if deep then s!"looked at one by one, WRONG {w.2}" else "counted"}; size field {t1.size}"
    say t0 s!"LAZY: modules looked at {v.mods} in {K} rounds, twice {v.twice}; imports {v.imps}, in the first reading {← fmImpSum fh md}; files mapped {← fmNReal fh 0}"
  let impSum ← if lz then do let q ← fmImpSum fh md; pure q.toNat else pure v.imps   -- a separate step: an action inside of an expression would run in every mode, also where there is no loader (fh = 0)
  let okT := offs == 0 && v.twice == 0 && v.imps == impSum && v.mods == K * md.size && (K == 1 || fits == K) && v.names == nc && v.lost == 0 && v.wrong == 0 && v.idxBad == 0 && v.extra == nx && w.2 == 0 && w.1 == t1.size && w.1 == nc - dn && w.1 == v.same && v.other ≤ dn && dt.1 == dn && seen == nc && t2.size ≤ nc + nx
  if !okT then IO.println "FASTCHECK FAIL the tables are not right"; return 4
  if (← IO.getEnv "FASTCHECK_DIGESTS") == some "0" then say t0 "DIGESTS of the tables not asked for" else say t0 s!"DIGESTS of the tables {← if K > 1 then pure dg else ftDigest1 t1 T.toUSize} {← ftDigest2 t2 T.toUSize}"
  if let some r := first then
    let mut dups := #[]
    for p in [0:256] do dups := dups.push (← ftDupN h p.toUSize).toNat
    let _ ← ftStageEnd h; let _ ← fmStageEnd fh
    r.set { lo := md.size, h, nb, maps, tw, seen, e1, e2, dn, dt, v, nums, ents, dups }
    say t0 s!"STAGE 1 has ended: {md.size} modules, {seen} names; its table lies on the disk"
    return 0
  let (ni, no, nn) ← if fh == 0 then checkOrder names md tmd.imports T else
    let mut bad := tw + v.impBad
    for im in tmd.imports do
      match maps[(im.module.hash % maps.size.toUInt64).toNat]![im.module]? with
      | some j => let _ ← fmMark fh j.toUSize
      | none => bad := bad + 1
    pure (v.imps, bad, (← fmUnmarked fh).toNat)
  say t0 s!"ORDER: {ni} imports, each module after everything that it imports, no module twice, all {tmd.imports.size} imports of TOP in the list; WRONG {no}; modules of the list that neither a later module nor TOP imports: {nn}"
  if no != 0 || nn != 0 then IO.println "FASTCHECK FAIL the order is not right"; return 4
  if let some s := state? then
    let env0 ← finalizeImport s tmd.imports {} (trustLevel := 0) (leakEnv := false) (loadExts := false)
    let k0 := env0.base.private
    let a ← ftSame1 t1 k0.constants.map₁; let b ← ftSame2 t2 k0.const2ModIdx
    say t0 s!"COMPARE with Lean's own finalizeImport: slots that differ {a} and {b} (0 and 0 = equal entry by entry); sizes {k0.constants.map₁.size} and {k0.const2ModIdx.size}"
    if a != 0 || b != 0 then IO.println "FASTCHECK FAIL the tables differ from Lean's own"; return 4
  let exts ← mkInitialExtensionStates
  let env : Kernel.Environment := { constants := SMap.fromHashMap t1 false, quotInit := true, const2ModIdx := t2, extensions := exts, irBaseExts := exts, header := { trustLevel := 0, imports := tmd.imports } }
  let mut m : Std.HashMap Name ConstantInfo := {}; let mut nu := 0; let mut ax : Array Name := #[]; let mut old : Array Name := #[]
  for c in tmd.constants do
    m := m.insert c.name c
    if c.isUnsafe || c.isPartial then nu := nu + 1
    if let .axiomInfo a := c then ax := ax.push a.name
    if t1.contains c.name then old := old.push c.name
  if !ax.isEmpty then IO.println s!"FASTCHECK FAIL {top}: AXIOM constants in the module: {ax.toList.take 5}"; return 4
  -- Lean's replay passes over a theorem that stands below with the same statement, without a look at its proof: so a TOP that has such a name is refused here
  if !old.isEmpty then IO.println s!"FASTCHECK FAIL {top}: {old.size} names of TOP stand below it already, their proofs in TOP would not be looked at: {old.toList.take 3}"; return 4
  try
    let env' ← env.replay m
    let miss := tmd.constants.filter fun c => !c.isUnsafe && !c.isPartial && !(match env'.find? c.name with | some d => d.type == c.type && d.levelParams == c.levelParams | none => false)
    if !miss.isEmpty then IO.println s!"FASTCHECK FAIL {top}: {miss.size} constants are not in the environment after the check: {(miss.map (·.name)).toList.take 3}"; return 4
    let io := indOther env' tmd.constants
    if !io.isEmpty then IO.println s!"FASTCHECK FAIL {top}: {io.size} inductive types whose data in the file are not those that the kernel makes: {io.toList.take 3}"; return 4
    let ru := oneRule env env' m
    if !ru.isEmpty then IO.println s!"FASTCHECK FAIL {top}: {ru.size} constants of the kernel and of the file are not the same: {ru.toList.take 3}"; return 4
    say t0 "KERNEL done"
    let c ← controls env'
    say t0 s!"CONTROLS over the same environment: {c.2}"
    if !c.1 then IO.println "FASTCHECK FAIL the controls are not right"; return 4
    let mut also := ""
    if let some al ← IO.getEnv "FASTCHECK_ALSO" then
      let want ← if al == "imports" then pure ((tmd.imports.map (·.module)).filter fun n => !isLib n) else pure ((← IO.FS.lines al).filterMap fun l => let l := l.trimAscii.toString; if l.isEmpty then none else some l.toName)
      let set ← Runtime.markPersistent (want.foldl (fun (s : Std.HashSet Name) n => s.insert n) {})
      let r3 ← IO.mkRef 0
      let found ← tasks T do
        let mut f : Array (Name × Nat) := #[]
        repeat
          let lo ← r3.modifyGet fun k => (k, k + 4096)
          if lo ≥ names.size then break
          for i in [lo:min names.size (lo + 4096)] do if set.contains names[i]! then f := f.push (names[i]!, i)
        return f
      let place := found.foldl (fun (m : Std.HashMap Name Nat) f => f.foldl (fun m (n, i) => m.insert n i) m) {}
      let gone := want.filter fun n => !place.contains n
      if !gone.isEmpty then IO.println s!"FASTCHECK FAIL ALSO: {gone.size} modules of the list are not below {top}: {gone.toList.take 5}"; return 4
      say t0 s!"ALSO: {want.size} modules a second time through the kernel"
      -- FASTCHECK_TIMES=1: one line LIVE for each module as soon as it is done, with the processor time of its own thread. FASTCHECK_PLANTED=name,name: modules of the list that hold a planted fault; each of them must be refused, every other one accepted. The check itself (recheck) is unchanged
      let live := (← IO.getEnv "FASTCHECK_TIMES") == some "1"
      let light := (← IO.getEnv "FASTCHECK_LOGIC") == some "1"
      if light then say t0 "THE SECOND PASS RUNS IN THE LIGHT FORM (FASTCHECK_LOGIC=1): closed calculations are taken as stated and counted in each line"
      let planted : Std.HashSet Name := (((← IO.getEnv "FASTCHECK_PLANTED").getD "").splitOn ",").foldl (fun s n => if n.isEmpty then s else s.insert n.toName) {}
      let r4 ← IO.mkRef 0
      let rs ← tasks (min T (max 1 want.size)) do
        let mut o : Array (Nat × Bool × Nat × String) := #[]
        repeat
          let k ← r4.modifyGet fun k => (k, k + 1)
          if k ≥ want.size then break
          let c0 ← ftCpuTime 0; let w0 ← IO.monoMsNow
          let (ok, n, s) ← if light then recheckLogic env md[place[want[k]!]!]! else recheck env md[place[want[k]!]!]!
          let c1 ← ftCpuTime 0; let w1 ← IO.monoMsNow
          if live then IO.println s!"LIVE {k} {if ok then "OK" else "FAIL"} {want[k]!}: {s}; {c1.toNat - c0.toNat} us of this processor, {w1 - w0} ms"; (← IO.getStdout).flush
          o := o.push (k, ok, n, s)
        return o
      let rs := (rs.foldl (· ++ ·) #[]).qsort fun a b => a.1 < b.1
      for (k, ok, _, s) in rs do IO.println s!"ALSO {if ok then "OK" else "FAIL"} {want[k]!}: {s}"
      let c2 ← controls env'
      say t0 s!"CONTROLS over the same environment behind the list: {c2.2}"
      if !c2.1 then IO.println "FASTCHECK FAIL the controls behind the list are not right"; return 4
      let pl := rs.filter fun r => planted.contains want[r.1]!
      let soft := pl.filter fun r => r.2.1
      if !soft.isEmpty then IO.println s!"FASTCHECK FAIL ALSO: {soft.size} of {pl.size} planted faults were accepted"; return 4
      let bad := rs.filter fun r => !r.2.1 && !planted.contains want[r.1]!
      if rs.size != want.size || !bad.isEmpty then IO.println s!"FASTCHECK FAIL ALSO: {bad.size} of {want.size} modules refused"; return 4
      also := s!"; also accepted a second time in this environment{if light then " IN THE LIGHT FORM (closed calculations as stated)" else ""}: {want.size - pl.size} modules with {rs.foldl (fun a r => a + r.2.2.1) 0} constants{if pl.isEmpty then "" else s!"; planted faults in the list {pl.size}, each refused"}"
      say t0 "ALSO done"
    if let some t := look then
      let b ← IO.ofExcept t.get
      say t0 s!"FILES ONCE MORE: every file of the {names.size} modules outside the library has device, inode, size and change time of the first reading; others: {b}"
      if b != 0 then IO.println "FASTCHECK FAIL a file was exchanged since the first reading"; return 4
    IO.println s!"FASTCHECK OK {top}: {tmd.constants.size} constants through the kernel (unsafe or partial, not checked: {nu}) over {names.size} modules, {e1} names; doubled names {dn}, names of TOP that stood below it {old.size}{also}"
    return 0
  catch e =>
    IO.println s!"FASTCHECK FAIL {top}: {oneLine (toString e)}"
    return 4

/-- the library modules that the files name, by Lean's own importModulesCore (s0: the state of the first stage, else an empty one: the function keeps what it has read and goes on). Returns the state, names, module data, IR data, number of named ones; none = refused -/
unsafe def library (t0 : Nat) (h : USize) (s0 : ImportState) : IO (Option (ImportState × Array Name × Array ModuleData × Array ModuleData × Nat)) := do
  -- FASTCHECK_LEANREADS=<file, one name a line>: modules outside the library that were compiled with Lean's module system (their data lie in .olean, .olean.server, .olean.private). They have no row in the table and stand in LEAN_PATH; Lean's own importModulesCore reads them together with the library (for an ordinary TOP it loads every module below it with all its parts)
  let special ← match ← IO.getEnv "FASTCHECK_LEANREADS" with
    | some p => pure ((← IO.FS.lines p).filterMap fun l => let l := l.trimAscii.toString; if l.isEmpty then none else some l.toName)
    | none => pure #[]
  let mut li : Array Import := #[]
  let mut gone : Array (Name × Nat) := #[]
  for i in [0:(← fmNLib h).toNat] do
    if (← fmLibIn h i.toUSize) == 0 then continue   -- two parts: a name that only a file of the first part names, and that file does not lie below the text
    let n ← fmLib h i.toUSize
    if !isLib n && !special.contains n then gone := gone.push (n, i)
    li := li.push { module := n }
  if !gone.isEmpty then
    for (n, i) in gone.toList.take 200 do say t0 s!"NO ROW: {n}, imported by {← fmWho h i.toUSize}"
    IO.println s!"FASTCHECK FAIL {gone[0]!.1} has no row in the table and is no library module ({gone.size} such names)"; return none
  let (_, s) ← (importModulesCore li).run s0
  -- every module that Lean has read here is a library module or stands in the list, also those that only a listed module imports
  let own := s.moduleNames.filter fun n => !isLib n
  let strange := own.filter fun n => !special.contains n
  if !strange.isEmpty then IO.println s!"FASTCHECK FAIL read by Lean's own reader, but neither library nor in the list: {strange.toList.take 5} ({strange.size} such modules)"; return none
  if !own.isEmpty then say t0 s!"READ BY LEAN'S OWN importModulesCore outside the library (module system), {own.size} modules: {own.toList}"
  let (lm, lr) ← dataOf s
  let ln ← Runtime.markPersistent s.moduleNames; let lm ← Runtime.markPersistent lm; let lr ← Runtime.markPersistent lr
  return some (s, ln, lm, lr, li.size)

/-- the modules through the parallel loader: a table module -> file for everything that is not in the library -/
unsafe def goTable (t0 : Nat) (top0 : Name) (T : Nat) (table : String) (topfile : Option String) (deep : Bool) : IO UInt32 := do
  -- FASTCHECK_EARLY=ROOT.olean, FASTCHECK_GO=FILE: reading in two parts. TABLE is then an earlier table and ROOT a module that imports what is known already; their files are read and mapped at once. Then the program waits for FILE: three lines, the table of the text, the name of the text, its file. Only what is new or has another file is read then. Files of the first part that do not lie below the text are left out (fmOrder walks from the imports of the text). Everything after the reading is the same as always
  let early ← IO.getEnv "FASTCHECK_EARLY"; let early := if (← IO.getEnv "FASTCHECK_SMALL") == some "3" && !table.startsWith "FOLDER:" then early else none
  let h ← if table.startsWith "FOLDER:" then fmFarm (table.drop 7).toString T.toUSize 134217728 else fmNew table T.toUSize
  let _ ← fmIo h (← ioThreads T) (((← IO.getEnv "FASTCHECK_MM").bind (·.toNat?)).getD 4).toUSize
  let mut nl := 0
  let mut top := top0
  let mut topfile := topfile
  let mut st : Stage := {}
  if let some e := early then
    let some go ← IO.getEnv "FASTCHECK_GO" | IO.println "FASTCHECK FAIL FASTCHECK_EARLY without FASTCHECK_GO"; return 4
    let (r, _) ← readModuleData e
    say t0 s!"EARLY ROOT {e}: {r.imports.size} imports, first table {table}"
    let mut files ← fmRun h e r.imports
    while (← fmBad h) == 0 && nl < (← fmLate h).toNat do
      let k := (← fmLate h).toNat; let n := max 1 (min (min T 128) (k - nl)); let lo := nl; let nx ← IO.mkRef 0
      let _ ← tasks n do
        let g ← nx.modifyGet fun j => (j, j + 1)
        fmLates h lo.toUSize k.toUSize g.toUSize n.toUSize
      nl := k
      files ← fmMore h
    if (← fmBad h) != 0 then IO.println s!"FASTCHECK FAIL loader, early part: {← fmErr h}"; return 4
    -- FASTCHECK_STAGES=2: the tables for these files are made and proved now
    if (← fmStages h) != 0 then
      say t0 s!"EARLY PART: {files} files read, {nl} of them set aside; STAGE 1 begins"
      let some (s, ln, lm, lr, nli) ← library t0 h {} | return 4
      if (← fmOrder h ln lm) == 0 then IO.println s!"FASTCHECK FAIL order: {← fmErr h}"; return 4
      let names ← fmArrN h 2 ln; let md ← fmArrM h 0 lm; let ir ← fmArrM h 1 lr
      say t0 s!"STAGE 1: MODULES {names.size}; library: {nli} named, {ln.size} modules by Lean's own importModulesCore"
      let left ← IO.mkRef ({} : Stage)
      let x ← finish t0 `G1FastCheck.stage1 r T names md ir 0 0 (0, 0) none deep h {} (some left)
      if x != 0 then return x
      st := { (← left.get) with lib := s, names, md, ir }
    say t0 s!"EARLY PART: {files} files read, {nl} of them set aside; WAITING for {go}"
    (← IO.getStdout).flush
    while !(← System.FilePath.pathExists go) do IO.sleep 500
    let l := (← IO.FS.lines go).map fun x => x.trimAscii.toString
    if l.size < 3 then IO.println s!"FASTCHECK FAIL {go}: three lines wanted (table, module, file)"; return 4
    top := l[1]!.toName; topfile := some l[2]!
    say t0 s!"GO: table {l[0]!}, text {top}, {l[2]!}"
    if (← fmGrow h l[0]!) == 0 then IO.println s!"FASTCHECK FAIL loader: {← fmErr h}"; return 4
  let f ← match topfile with | some p => pure (p : System.FilePath) | none => findOLean top
  let (tmd, _) ← readModuleData f
  say t0 s!"TOP {top} {f}: {tmd.constants.size} constants, {tmd.imports.size} imports"
  let mut files ← if early.isSome then fmTop h tmd.imports else fmRun h f.toString tmd.imports
  -- files whose address is taken: Lean's own reader copies them to a free place; there may be many (sets whose addresses cross), so many tasks share them
  while (← fmBad h) == 0 && nl < (← fmLate h).toNat do
    let k := (← fmLate h).toNat; let n := max 1 (min (min T 128) (k - nl)); let lo := nl; let nx ← IO.mkRef 0
    let _ ← tasks n do
      let g ← nx.modifyGet fun j => (j, j + 1)
      fmLates h lo.toUSize k.toUSize g.toUSize n.toUSize
    nl := k
    files ← fmMore h
  if (← fmBad h) != 0 then IO.println s!"FASTCHECK FAIL loader: {← fmErr h}"; return 4
  let some (s, ln, lm, lr, nli) ← library t0 h st.lib | return 4
  say t0 s!"FILES {files}, mapped by {T} threads, {nl} of them copied by Lean's own reader because their address was taken; library: {nli} named, {ln.size} modules by Lean's own importModulesCore"
  let k ← fmOrder h ln lm
  if k == 0 then IO.println s!"FASTCHECK FAIL order: {← fmErr h}"; return 4
  let names ← fmArrN h 2 ln; let md ← fmArrM h 0 lm; let ir ← fmArrM h 1 lr
  if (← fmHas h top) != 0 || ln.contains top then IO.println "FASTCHECK FAIL TOP is below itself"; return 4
  say t0 s!"MODULES {names.size}"
  -- the list of the text begins with that of the first stage: fmOrder has compared the numbers of the modules, here the objects
  if st.lo != 0 then
    if (← fmSameHeadN names st.names st.lo.toUSize) == 0 || (← fmSameHeadM md st.md st.lo.toUSize) == 0 || (← fmSameHeadM ir st.ir st.lo.toUSize) == 0 then IO.println "FASTCHECK FAIL the modules of the text do not begin with those of the first stage"; return 4
    say t0 s!"STAGE 2: the first {st.lo} modules are those of the first stage, one by one, in the same order; new {names.size - st.lo}"
  finish t0 top tmd T names md ir 0 0 (0, 0) none deep (if (← IO.getEnv "FASTCHECK_SMALL") == some "3" then h else 0) st

unsafe def go (top : Name) (T : Nat) (compare : Bool) (early wait : Option String) (names? : Option Nat) (table topfile : Option String) (deep : Bool) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  initSearchPath (← findSysroot)
  if let some tb := table then return (← goTable t0 top T tb topfile deep)
  let mut s : ImportState := default
  let mut h : USize := 0; let mut done := 0; let mut nb := (0, 0)
  if let some e := early then
    let im := (← IO.FS.lines e).filterMap fun l => if l.isEmpty then none else some ({ module := l.toName } : Import)
    let (_, s1) ← (importModulesCore im).run s
    s := s1
    say t0 s!"EARLY PART: {im.size} imports, {s.moduleNames.size} modules read"
    if let some n := names? then
      let (md, ir) ← dataOf s
      nb := (slots n, slots n)
      h ← ftNew nb.1.toUSize nb.2.toUSize T.toUSize (← ioThreads T) (nb.1 / 4 * 3 + nb.2 / 4 * 3).toUSize
      let _ ← ftAdd h md ir 0 md.size.toUSize
      done := md.size
      say t0 s!"EARLY PART entered into tables with {nb.1} slots"
    if let some w := wait then
      say t0 s!"WAITING for {w}"
      while !(← System.FilePath.pathExists w) do IO.sleep 2000
      say t0 "GO"
  let f ← match topfile with | some p => pure (p : System.FilePath) | none => findOLean top
  let (tmd, _) ← readModuleData f
  say t0 s!"TOP {top} {f}: {tmd.constants.size} constants, {tmd.imports.size} imports"
  let before := s.moduleNames.size
  let (_, s2) ← (importModulesCore tmd.imports).run s
  s := s2
  if s.moduleNameMap.contains top then throw <| IO.userError "TOP is below itself"
  say t0 s!"MODULES {s.moduleNames.size} ({s.moduleNames.size - before} read now)"
  let (md, ir) ← dataOf s
  let md ← Runtime.markPersistent md; let ir ← Runtime.markPersistent ir
  finish t0 top tmd T s.moduleNames md ir h done nb (if compare then some s else none) deep

public unsafe def main (a : List String) : IO UInt32 := do
  let rec loop (a : List String) (T : Nat) (c : Bool) (e w : Option String) (n : Option Nat) (tb tf : Option String) (dp : Bool) : IO UInt32 := match a with
    | "--deep" :: r => loop r T c e w n tb tf true
    | "--table" :: x :: r => loop r T c e w n (some x) tf dp
    | "--farm" :: x :: r => loop r T c e w n (some ("FOLDER:" ++ x)) tf dp
    | "--top-file" :: x :: r => loop r T c e w n tb (some x) dp
    | "--threads" :: x :: r => loop r x.toNat! c e w n tb tf dp
    | "--compare" :: r => loop r T true e w n tb tf dp
    | "--early" :: x :: r => loop r T c (some x) w n tb tf dp
    | "--wait" :: x :: r => loop r T c e (some x) n tb tf dp
    | "--names" :: x :: r => loop r T c e w x.toNat? tb tf dp
    | [t] => go t.toName T c e w n tb tf dp
    | _ => do IO.eprintln "usage: fastcheck [--threads N] [--compare] [--early FILE [--names N] [--wait FILE]] TOP"; return 2
  try loop a 16 false none none none none none false catch e => do IO.println s!"FASTCHECK FAIL {oneLine (toString e)}"; return 4
