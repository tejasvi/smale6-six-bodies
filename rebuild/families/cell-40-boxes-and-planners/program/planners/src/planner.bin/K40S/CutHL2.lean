import K40S.Ev2C
import K40W.FilV6
import K40W.RootV1
import K40W.RootV2
import K40W.CovV2
import K40RN.GenV4

set_option autoImplicit false
set_option maxRecDepth 100000

/-!
# `K40S.CutHL2`: native count of ONE SOLUTION with the run `K40W.runD10` and a fixed rule; no theorem

After `K40S.CutF`, `K40S.Ev2C`. Start `rtF` (no data), general boxes (own level per direction), C2 test before the letters, spot test before `ev3`, second pass on larger squares (mixB, then fold).
Cost units .1 ms on a quiet box: box 700 (+ 170 with the C2 test), record of a chart 90, fold of a box 40, of a chart 150, mixed 170 (660 where the light mass has no register), fold 500.
-/

namespace K40S.CutHL2

open K40W K40W.Flt PT PT.L35 K40S.Ev2C

nativize nodN := PT.T1b.ck0, PT.T1b.ckp, PT.T1b.ckq, PT.T1b.ckj, PT.T1b.rp0a, PT.T1b.rp0b, PT.T1b.rpm, PT.T1b.cp1, PT.T1b.cp2, PT.T1b.rq0a, PT.T1b.rq0b, PT.T1b.rqm, PT.T1b.cq1, PT.T1b.cq2, PT.T1b.rj0a, PT.T1b.rj0b, PT.T1b.rjm, PT.T1b.cj1, PT.T1b.cj2, PT.T1b.va, PT.T1b.vb, PT.T1b.vm, PT.T1b.v2a, PT.T1b.v2b, PT.T1b.v2m, PT.T1b.u2a, PT.T1b.u2b, PT.T1b.u2m, PT.T1b.u3a, PT.T1b.u3b, PT.T1b.u3m

def nodC {A : Type} (x : T1b.T1I) (lp lq lj : FR) (K : NR → Option A) : Option A :=
  let (ck0, ckp, ckq, ckj, rp0a, rp0b, rpm, cp1, cp2, rq0a, rq0b, rqm, cq1, cq2, rj0a, rj0b, rjm, cj1, cj2, va, vb, vm, v2a, v2b, v2m, u2a, u2b, u2m, u3a, u3b, u3m) := nodN x
  bsel (ck0 && (ckp && (ckq && ckj)))
    (letR rp0a rp0b rpm cp1 cp2 lp fun hp => letR rq0a rq0b rqm cq1 cq2 lq fun hq => letR rj0a rj0b rjm cj1 cj2 lj fun hj =>
      mulF ⟨v2a, v2b, v2m, 30⟩ ⟨va, vb, vm, 30⟩ fun v3 =>
        K ⟨⟨T1b.T1I.ua x, T1b.T1I.ub x, T1b.T1I.um x, 30⟩, ⟨va, vb, vm, 30⟩, ⟨u2a, u2b, u2m, 30⟩, ⟨v2a, v2b, v2m, 30⟩, ⟨u3a, u3b, u3m, 30⟩, v3, hp, hq, hj⟩)
    none

def near1 (e : ℕ) (x : FR) : Bool := match (subF x oneF fun z => some (Nat.ble (Nat.shiftLeft (tm z.m) e) (Nat.shiftLeft 1 z.q)) : Option Bool) with | some true => true | _ => false
/-- the spot test, only where the centre of the square is near `u = ± 1` -/
def spotN (e : ℕ) (M : T1b.MB1) (n : Nk) : Bool :=
  if e == 0 || n.k < 3 then false else
  let h : Float := (2 ^ (n.k - 1) : Nat).toFloat
  let ur := (n.X.toFloat + 0.5) / h - 1; let ui := (n.Y.toFloat + 0.5) / h - 1
  let a := ur * ur - ui * ui - 1; let b := 2 * ur * ui
  if a * a + b * b > 0.004 then false else
  let (ck0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, v2a, v2b, v2m, u2a, u2b, u2m, _, _, _) := nodN ⟨M, kA n, kB n, kM n, 0⟩
  near1 e ⟨u2a, u2b, u2m, 30⟩ && ck0 && near1 e ⟨v2a, v2b, v2m, 30⟩

/-- `ev3C` with switches: `t2` = with the second test, `m0` = pairs that are dead at the parent square (used when the branch number is the same); class 0 region, 1 size, 2 no value, 3 one letter missing: dead, 4 the same: alive, 5 dead by test 1 (and carry), 6 dead by test 2, 7 alive -/
def evH (t2 : Bool) (m0 : ℕ) (x : PT.T2c.T2I) : Option (ℕ × ℕ) × ℕ × ℕ :=
  let t := PT.T2c.T2I.t x
  let old : Option (ℕ × ℕ) := some (PT.T1b.T1I.old t, 15)
  if rgN t then (old, 2, 0) else if szN t then (old, 10, 1) else
  let (ck0, ckp, ckq, ckj, st, ck, dd, ep, eq, ej) := t1N t
  if !ck0 then (none, 8, 2) else
  let miss (v kP kM : Bool) : Option (ℕ × ℕ) × ℕ × ℕ := if v && kP && kM then (old, 40, 3) else (none, 40, 4)
  let one (_ : Unit) : Option (ℕ × ℕ) × ℕ × ℕ := (none, 15, 4)
  match ckp, ckq, ckj with
  | true, true, true =>
    let d0 := (if ck then dd else 0) ||| (if m0 != 0 && cpW (PT.T1b.T1I.old t) st then m0 else 0)
    if d0 &&& 15 == 15 then (some (st, d0), 22, 5) else
    if !t2 then (some (st, d0), 22, 7) else
    let (cvp, cvq, cvj, ip, iq, ij) := t2N x
    let (vp, pP, pM) := vk cvp ip
    let (vq, qP, qM) := vk cvq iq
    let (vj, jP, jM) := vk cvj ij
    let dc (b m : ℕ) (v k : Bool) : ℕ := if b &&& m == m then 0 else if v && k then m else 0
    let ct (b : ℕ × ℕ) (m m' : ℕ) : ℕ := if b.1 &&& m == m && b.1 &&& m' == m' then b.2 else b.2 + 20
    let sp (b : ℕ × ℕ) : ℕ × ℕ := (b.1 ||| (dc b.1 9 vp pP ||| dc b.1 6 vp pM), ct b 9 6)
    let sq (b : ℕ × ℕ) : ℕ × ℕ := (b.1 ||| (dc b.1 3 vq qP ||| dc b.1 12 vq qM), ct b 3 12)
    let sj (b : ℕ × ℕ) : ℕ × ℕ := (b.1 ||| (dc b.1 5 vj jP ||| dc b.1 10 vj jM), ct b 5 10)
    let d : ℕ × ℕ := (d0, 22)
    let d := if eq ≤ ep && ej ≤ ep then sj (sq (sp d)) else if ej ≤ eq then sj (sp (sq d)) else sq (sp (sj d))
    (some (st, d.1), d.2, if d.1 &&& 15 == 15 then 6 else 7)
  | true, true, false => if t2 then (let (_, _, cvj, _, _, ij) := t2N x; let (v, a, b) := vk cvj ij; miss v a b) else one ()
  | true, false, true => if t2 then (let (_, cvq, _, _, iq, _) := t2N x; let (v, a, b) := vk cvq iq; miss v a b) else one ()
  | false, true, true => if t2 then (let (cvp, _, _, ip, _, _) := t2N x; let (v, a, b) := vk cvp ip; miss v a b) else one ()
  | _, _, _ => (none, 15, 2)

def evwH (t2 : Bool) (M : T1b.MB1) (N : T2c.MB2) (n : Nk) (o : Option (ℕ × ℕ)) (cm : Bool) : Option (ℕ × ℕ) × ℕ × ℕ :=
  if n.k ≤ 30 then
    let um := kM n
    if um &&& WM == 0 then evH t2 (match o with | some p => if cm then 15 ^^^ (15 &&& p.2) else 0 | none => 0) ⟨⟨M, kA n, kB n, um, (o.map Prod.fst).getD 0⟩, N⟩ else (none, 1, 2)
  else (none, 1, 2)

structure Acc where
  boxes : ℕ := 0
  charts : ℕ := 0
  evs : ℕ := 0
  cost : ℕ := 0
  ccost : ℕ := 0
  fcost : ℕ := 0
  mc : ℕ := 0
  fc : ℕ := 0
  c2 : ℕ := 0
  noreg : ℕ := 0
  spot : ℕ := 0
  opn : ℕ := 0
  cut : Bool := false
  nb : Array ℕ := Array.replicate 48 0
  cb : Array ℕ := Array.replicate 48 0
  lv : Array ℕ := Array.replicate 48 0
  sc : Array ℕ := Array.replicate 256 0
  ts : Array ℕ := Array.replicate 8192 0
  dump : Array String := #[]
  plan : Array String := #[]
  sm : Array ℕ := Array.replicate 256 0
deriving Inhabited

def aliveF (o : Option (ℕ × ℕ)) (l d : ℕ) : ℕ :=
  match o with
  | none => 15 ^^^ (15 &&& d)
  | some p => if cpW p.1 l then p.2 ^^^ (p.2 &&& d) else 15 ^^^ (15 &&& d)

/-- switches of the first pass: spot, second test from level `lt` on, carry -/
structure SW1 where
  e : ℕ
  lt : ℕ
  cm : Bool
/-- first pass over one square down to the level `km`: living squares, evaluations, cost, spot squares, counts and costs per level and class -/
partial def rund (W : SW1) (M : T1b.MB1) (N : T2c.MB2) (km : ℕ) (n : Nk) (o : Option (ℕ × ℕ)) (st : List Nk × ℕ × ℕ × ℕ × Array ℕ × Array ℕ) : List Nk × ℕ × ℕ × ℕ × Array ℕ × Array ℕ :=
  if spotN W.e M n then (st.1, st.2.1, st.2.2.1 + 30, st.2.2.2.1 + 1, st.2.2.2.2) else
  let r := evwH (W.lt ≤ n.k) M N n o W.cm
  let (l, e, c, s, A, C) := st
  let st := (l, e + 1, c + r.2.1, s, A.modify (8 * n.k + r.2.2) (· + 1), C.modify (8 * n.k + r.2.2) (· + r.2.1))
  let q (o : Option (ℕ × ℕ)) := rund W M N km (cutK n 0) o (rund W M N km (cutK n 1) o (rund W M N km (cutK n 2) o (rund W M N km (cutK n 3) o st)))
  match r.1 with
  | none => if km ≤ n.k then (n :: st.1, st.2) else q o
  | some p =>
    let k0 := aliveF o p.1 p.2
    if k0 == 0 then st else if km ≤ n.k then (n :: st.1, st.2) else q (some (p.1, k0))

/-- the second pass on one larger square: does it end? (cost, mixed calls, fold calls) -/
def big1 (e : ℕ) (useMix useFold : Bool) (c : Fin 6) (R : MR2) (H : HNum) (F : FC) (M : T1b.MB1) (N : T2c.MB2) (n : Nk) : Bool × ℕ × ℕ × ℕ :=
  if spotN e M n then (true, 30, 0, 0) else
  let r := evwC M N n none
  match r.1 with
  | none => (false, r.2, 0, 0)
  | some p =>
    if p.2 == 15 then (true, r.2, 0, 0) else
    let x : T1b.T1I := ⟨M, kA n, kB n, kM n, 0⟩
    let z : Option (Bool × ℕ × ℕ × ℕ) := nodC x (slp c R) (slq c R) (slj c R) fun NN =>
      let a := if useMix then mixA c R H p.2 NN else some 0
      let (m, cm) := match a with | some m => (m, if useMix then 170 else 0) | none => (mixB c R H p.2 NN, 660)
      let d := p.2 ||| m
      if d == 15 then some (true, r.2 + cm, 1, 0) else
      if useFold then
        let f := orZ (folF c R F d NN)
        some ((d ||| f) == 15, r.2 + cm + 500, 1, 1)
      else some (false, r.2 + cm, 1, 0)
    z.getD (false, r.2, 0, 0)

/-- **the relation in registers**: `Ap Np Tq - Aq Nq Tp` is not 0 for the class -/
def prtF (c : Fin 6) (R : MR2) (d : ℕ) (N : NR) : Option ℕ :=
  mulF (sP1 c R) N.v2 fun a => mulF (sP2 c R) N.u2 fun b => subF a b fun B => mulF (sP3 c R) N.v2 fun e => subF (sP2 c R) e fun C =>
    mulF N.v3 N.hp fun kp => mulF N.u kp fun k1 => mulF B k1 fun X0 => mulF N.u N.hj fun j1 => mulF B j1 fun j2 => mulF N.u3 N.hj fun tj => mulF C tj fun j3 => addF j2 j3 fun X1 =>
      mulF N.v3 N.hq fun tq => mulF C tq fun X2 => subF X0 X1 fun m => addF X0 X1 fun p =>
        let one (i : ℕ) (x : Option FR) : ℕ := if (d >>> i) &&& 1 == 1 then 0 else match x with
          | none => 0
          | some y => match (nzF y fun b => some b : Option Bool) with | some true => 1 <<< i | _ => 0
        some (one 0 (addF m X2 some) ||| one 1 (subF m X2 some) ||| one 2 (addF p X2 some) ||| one 3 (subF p X2 some))

/-- masks of the six filters, one after the other until all pairs are dead; answer: set of filters (0 = the square is not ended), cost -/
def filN (c : Fin 6) (R : MR2) (H : HNum) (F : Option FC) (d0 : ℕ) (N : NR) (useF : Bool := true) : ℕ × ℕ :=
  let costs : Array ℕ := #[100, 170, 165, 165, 165, 500]
  let run (i : ℕ) (d : ℕ) : ℕ := match i with
    | 0 => orZ (prtF c R d N)
    | 1 => orZ (mixA c R H d N)
    | 2 => orZ (bigJ c R H d N)
    | 3 => orZ (bigQ c R H d N)
    | 4 => orZ (bigF c R H d N)
    | _ => match F with | some F => orZ (folF c R F d N) | none => 0
  -- single masks from d0 each, stop as soon as the union is full
  let (ms, _) := (List.range (if useF then 6 else 5)).foldl (fun (s : Array ℕ × ℕ) i => if s.2 == 15 then s else let m := run i d0; (s.1.push m, s.2 ||| m)) ((#[] : Array ℕ), d0)
  let best := (List.range (1 <<< ms.size)).foldl (fun (b : ℕ × ℕ) z =>
    let (u, k) := (List.range ms.size).foldl (fun (w : ℕ × ℕ) i => if (z >>> i) &&& 1 == 1 then (w.1 ||| ms[i]!, w.2 + costs[i]!) else w) (d0, 0)
    if u == 15 && k < b.2 then (z, k) else b) (0, 1000000)
  if best.2 == 1000000 then (0, 0) else best

/-- a tree: split, kept, or a leaf with its set of filters (0 = ev3 alone) -/
inductive Tr where
  | s (a b c d : Tr)
  | k
  | l (f : ℕ)
deriving Inhabited
partial def Tr.str : Tr → String
  | .s a b c d => "(" ++ a.str ++ b.str ++ c.str ++ d.str
  | .k => "."
  | .l f => if f == 1000 then "!" else String.singleton (Char.ofNat (63 + f))

/-- state of the planner on one square -/
structure TS where
  ev : ℕ := 0
  nf : ℕ := 0
  ts : Array ℕ
deriving Inhabited
/-- result on one square: kept squares, their area in units 4^-30, cost of the successful tests, tree -/
structure TR where
  liv : List Nk
  ar : ℕ
  c : ℕ
  t : Tr
deriving Inhabited

/-- **plan of one square**; `lx` = filters from this level on, `km` = deepest level, `pr` = keep the whole square when more than `pr / 16` of its area stays -/
partial def plan (W : SW1) (t : ℕ) (c : Fin 6) (R : MR2) (H : HNum) (F : Option FC) (M : T1b.MB1) (N : T2c.MB2) (lx km pr : ℕ) (n : Nk) (st : TS) : TR × TS :=
  let area : ℕ := 4 ^ (30 - n.k)
  let j := 8 * (32 * t + n.k)
  if spotN W.e M n then (⟨[], 0, 30, .l 0⟩, st) else
  let r := evwH true M N n none false
  let st := { st with ev := st.ev + 1, ts := st.ts.modify j (· + 1) }
  let split (st : TS) : TR × TS :=
    if km ≤ n.k then (⟨[n], area, 0, .k⟩, st) else
    let (a, st) := plan W t c R H F M N lx km pr (cutK n 0) st
    let (b, st) := plan W t c R H F M N lx km pr (cutK n 1) st
    let (e, st) := plan W t c R H F M N lx km pr (cutK n 2) st
    let (d, st) := plan W t c R H F M N lx km pr (cutK n 3) st
    let ar := a.ar + b.ar + e.ar + d.ar
    if 16 * ar > pr * area then (⟨[n], area, 0, .k⟩, st) else (⟨a.liv ++ b.liv ++ e.liv ++ d.liv, ar, a.c + b.c + e.c + d.c, .s a.t b.t e.t d.t⟩, st)
  match r.1 with
  | none => split st
  | some p =>
    if p.2 &&& 15 == 15 then (⟨[], 0, r.2.1, .l 0⟩, { st with ts := st.ts.modify (j + 1) (· + 1) }) else
    if n.k < lx then split st else
    let x : T1b.T1I := ⟨M, kA n, kB n, kM n, 0⟩
    match (nodC x (slp c R) (slq c R) (slj c R) fun NN => some (filN c R H F (p.2 &&& 15) NN) : Option (ℕ × ℕ)) with
    | none => split st
    | some (f, k) =>
      let st := { st with nf := st.nf + 1 }
      if f == 0 then split st else
      let sl := if f &&& 32 != 0 then 7 else if f &&& 16 != 0 then 6 else if f &&& 8 != 0 then 5 else if f &&& 4 != 0 then 4 else if f &&& 2 != 0 then 3 else 2
      (⟨[], 0, r.2.1 + k, .l f⟩, { st with ts := st.ts.modify (j + sl) (· + 1) })

/-- the tests on one square: a leaf (cost, set) or alive -/
def tst (W : SW1) (t : ℕ) (c : Fin 6) (R : MR2) (H : HNum) (F : Option FC) (M : T1b.MB1) (N : T2c.MB2) (lx : ℕ) (n : Nk) (st : TS) : Option (ℕ × ℕ) × TS :=
  let j := 8 * (32 * t + n.k)
  if spotN W.e M n then (some (30, 1000), st) else
  let r := evwH true M N n none false
  let st := { st with ev := st.ev + 1, ts := st.ts.modify j (· + 1) }
  match r.1 with
  | none => (none, st)
  | some p =>
    if p.2 &&& 15 == 15 then (some (r.2.1, 0), { st with ts := st.ts.modify (j + 1) (· + 1) }) else
    if n.k < lx then (none, st) else
    let x : T1b.T1I := ⟨M, kA n, kB n, kM n, 0⟩
    match (nodC x (slp c R) (slq c R) (slj c R) fun NN => some (filN c R H F (p.2 &&& 15) NN (lx + 2 ≤ n.k)) : Option (ℕ × ℕ)) with
    | none => (none, st)
    | some (f, k) =>
      let st := { st with nf := st.nf + 1 }
      if f == 0 then (none, st) else
      let sl := if f &&& 32 != 0 then 7 else if f &&& 16 != 0 then 6 else if f &&& 8 != 0 then 5 else if f &&& 4 != 0 then 4 else if f &&& 2 != 0 then 3 else 2
      (some (r.2.1 + k, f), { st with ts := st.ts.modify (j + sl) (· + 1) })

/-- parameters of the refinement: `ta / 4` = allowed growth, `lk` = levels to look ahead, `km` = deepest level, `kf` = forced level -/
structure AP where
  ta : ℕ
  lk : ℕ
  km : ℕ
  kf : ℕ
deriving Inhabited

/-- the living squares of one living square, level by level; per level the results of the four quarters of every living square: `lev[j]` = for each living square of the level before, four options (cost, set) -/
partial def refine (P : AP) (W : SW1) (t : ℕ) (c : Fin 6) (R : MR2) (H : HNum) (F : Option FC) (M : T1b.MB1) (N : T2c.MB2) (lx : ℕ) (n : Nk) (st : TS) : Array (Array (Option (ℕ × ℕ))) × ℕ × TS :=
  let rec go (j : ℕ) (cur : Array Nk) (lev : Array (Array (Option (ℕ × ℕ)))) (best nb : ℕ) (st : TS) : Array (Array (Option (ℕ × ℕ))) × ℕ × TS :=
    if cur.isEmpty || n.k + j ≥ P.km then (lev, best, st) else
    let (nxt, rs, st) := cur.foldl (fun (s : Array Nk × Array (Option (ℕ × ℕ)) × TS) m =>
      (List.range 4).foldl (fun (s : Array Nk × Array (Option (ℕ × ℕ)) × TS) i =>
        let q := cutK m ⟨i % 4, Nat.mod_lt _ (by norm_num)⟩
        let (r, st) := tst W t c R H F M N lx q s.2.2
        (if r.isNone then s.1.push q else s.1, s.2.1.push r, st)) s) ((#[] : Array Nk), (#[] : Array (Option (ℕ × ℕ))), st)
    let lev := lev.push rs
    let k := nxt.size
    if 4 * k ≤ P.ta * nb then go (j + 1) nxt lev (j + 1) (min k nb) st
    else if j + 1 - best ≥ P.lk || k > 3 * nb + 6 then (lev, best, st) else go (j + 1) nxt lev best nb st
  go 0 #[n] #[] 0 1 st

/-- the tree of the levels up to `best`, read from the level lists (`pos` = number of the living square within its level) -/
partial def build (lev : Array (Array (Option (ℕ × ℕ)))) (best j pos : ℕ) (n : Nk) : TR :=
  if j ≥ best then ⟨[n], 0, 0, .k⟩ else
  let row := lev[j]!
  -- number of the living square `(4 pos + i)` of the next level = living ones before it
  let cnt (z : ℕ) : ℕ := (List.range z).foldl (fun s i => if (row[i]!).isNone then s + 1 else s) 0
  let base := cnt (4 * pos)
  let (rs, _) := (List.range 4).foldl (fun (s : Array TR × ℕ) i =>
    match row[4 * pos + i]! with
    | some (k, f) => (s.1.push ⟨[], 0, k, .l f⟩, s.2)
    | none => (s.1.push (build lev best (j + 1) s.2 (cutK n ⟨i % 4, Nat.mod_lt _ (by norm_num)⟩)), s.2 + 1)) ((#[] : Array TR), base)
  let a := rs[0]!; let b := rs[1]!; let e := rs[2]!; let d := rs[3]!
  ⟨a.liv ++ b.liv ++ e.liv ++ d.liv, 0, a.c + b.c + e.c + d.c, .s a.t b.t e.t d.t⟩

/-- probe: from a living square always to one living quarter (`w` = which one); answer: does the path end, estimated number of leaves -/
partial def probe (P : AP) (W : SW1) (t : ℕ) (c : Fin 6) (R : MR2) (H : HNum) (F : Option FC) (M : T1b.MB1) (N : T2c.MB2) (lx w : ℕ) (n : Nk) (st : TS) : Bool × ℕ × TS :=
  -- est, mult in units of 1/16
  let rec go (j : ℕ) (n : Nk) (est mult : ℕ) (st : TS) : Bool × ℕ × TS :=
    if n.k ≥ P.km || est > 160000 then (false, est / 16, st) else
    let (al, st) := (List.range 4).foldl (fun (s : List Nk × TS) i =>
      let q := cutK n ⟨i % 4, Nat.mod_lt _ (by norm_num)⟩
      let (r, st) := tst W t c R H F M N lx q s.2
      (if r.isNone then q :: s.1 else s.1, st)) (([] : List Nk), st)
    let a := al.length
    let est := est + mult * (4 - a)
    if a == 0 then (true, est / 16 + 1, st) else
    go (j + 1) (al.getD ((w * (j + 1) + j * j) % a) n) est (mult * a) st
  go 0 n 0 16 st

/-- full search below a living square, at most `b` leaves; `none` = not ended -/
partial def full (P : AP) (W : SW1) (t : ℕ) (c : Fin 6) (R : MR2) (H : HNum) (F : Option FC) (M : T1b.MB1) (N : T2c.MB2) (lx : ℕ) (n : Nk) (b : ℕ) (st : TS) : Option (TR × ℕ) × TS :=
  if n.k ≥ P.km || b == 0 then (none, st) else
  let r := (List.range 4).foldl (fun (s : Option (Array TR × ℕ) × TS) i =>
    match s.1 with
    | none => s
    | some (A, b) =>
      if b == 0 then (none, s.2) else
      let q := cutK n ⟨i % 4, Nat.mod_lt _ (by norm_num)⟩
      match tst W t c R H F M N lx q s.2 with
      | (some (k, f), st) => (some (A.push ⟨[], 0, k, .l f⟩, b - 1), st)
      | (none, st) => match full P W t c R H F M N lx q b st with
        | (none, st) => (none, st)
        | (some (x, b), st) => (some (A.push x, b), st)) ((some ((#[] : Array TR), b) : Option (Array TR × ℕ)), st)
  match r with
  | (none, st) => (none, st)
  | (some (A, b), st) => let a := A[0]!; let x := A[1]!; let e := A[2]!; let d := A[3]!
    (some (⟨[], 0, a.c + x.c + e.c + d.c, .s a.t x.t e.t d.t⟩, b), st)

/-- the kept squares of a tree get a second chance: probe, then the full search -/
partial def again (P : AP) (W : SW1) (t : ℕ) (c : Fin 6) (R : MR2) (H : HNum) (F : Option FC) (M : T1b.MB1) (N : T2c.MB2) (lx em : ℕ) (n : Nk) (r : TR) (st : TS) : TR × TS :=
  match r.t with
  | .l _ => (r, st)
  | .k =>
    let (o1, e1, st) := probe P W t c R H F M N lx 0 n st
    if !o1 || e1 > em then (r, st) else
    let (o2, e2, st) := probe P W t c R H F M N lx 1 n st
    if !o2 || e2 > em then (r, st) else
    match full P W t c R H F M N lx n (4 * em) st with
    | (none, st) => (r, st)
    | (some (x, _), st) => (x, st)
  | .s a b e d =>
    -- the costs of the quarters are not kept apart: the cost of the tree is the old cost plus that of the new subtrees
    let go (i : Fin 4) (u : Tr) (st : TS) : TR × TS := again P W t c R H F M N lx em (cutK n i) ⟨match u with | .k => [cutK n i] | _ => [], 0, 0, u⟩ st
    let (a', st) := go 0 a st
    let (b', st) := go 1 b st
    let (e', st) := go 2 e st
    let (d', st) := go 3 d st
    (⟨a'.liv ++ b'.liv ++ e'.liv ++ d'.liv, 0, r.c + a'.c + b'.c + e'.c + d'.c, .s a'.t b'.t e'.t d'.t⟩, st)

/-- **plan of one square, adaptive** -/
partial def planA (P : AP) (W : SW1) (t : ℕ) (c : Fin 6) (R : MR2) (H : HNum) (F : Option FC) (M : T1b.MB1) (N : T2c.MB2) (lx : ℕ) (n : Nk) (st : TS) : TR × TS :=
  let (r, st) := tst W t c R H F M N lx n st
  match r with
  | some (k, f) => (⟨[], 0, k, .l f⟩, st)
  | none =>
    if n.k < P.kf then
      let (a, st) := planA P W t c R H F M N lx (cutK n 0) st
      let (b, st) := planA P W t c R H F M N lx (cutK n 1) st
      let (e, st) := planA P W t c R H F M N lx (cutK n 2) st
      let (d, st) := planA P W t c R H F M N lx (cutK n 3) st
      (⟨a.liv ++ b.liv ++ e.liv ++ d.liv, 0, a.c + b.c + e.c + d.c, .s a.t b.t e.t d.t⟩, st)
    else
      let (lev, best, st) := refine P W t c R H F M N lx n st
      (build lev best 0 0 n, st)

/-- state of the one pass -/
structure PS where
  liv : List Nk := []
  ev : ℕ := 0
  c : ℕ := 0
  fc : ℕ := 0
  sp : ℕ := 0
  mt : ℕ := 0
  ft : ℕ := 0
  sc : Array ℕ
  sm : Array ℕ
  ts : Array ℕ

/-- one square with all tests; `F` = none: no fold numbers -/
partial def onep (W : SW1) (t : ℕ) (c : Fin 6) (R : MR2) (H : HNum) (F : Option FC) (M : T1b.MB1) (N : T2c.MB2) (lm lf km : ℕ) (n : Nk) (o : Option (ℕ × ℕ)) (st : PS) : PS :=
  if spotN W.e M n then { st with c := st.c + 30, sp := st.sp + 1 } else
  let r := evwH true M N n o false
  let i := 8 * n.k + r.2.2
  let st := { st with ev := st.ev + 1, c := st.c + r.2.1, sc := st.sc.modify i (· + 1), sm := st.sm.modify i (· + r.2.1) }
  let sub (o : Option (ℕ × ℕ)) (st : PS) : PS := if km ≤ n.k then { st with liv := n :: st.liv } else
    onep W t c R H F M N lm lf km (cutK n 0) o (onep W t c R H F M N lm lf km (cutK n 1) o (onep W t c R H F M N lm lf km (cutK n 2) o (onep W t c R H F M N lm lf km (cutK n 3) o st)))
  match r.1 with
  | none => sub o st
  | some p =>
    let k0 := aliveF o p.1 p.2
    if k0 == 0 then st else
    if n.k < lm && n.k < lf then sub (some (p.1, k0)) st else
    let d0 := 15 ^^^ k0
    let x : T1b.T1I := ⟨M, kA n, kB n, kM n, 0⟩
    let j := 4 * (32 * t + n.k)
    let z : Option (ℕ × ℕ × ℕ × ℕ × Bool) := nodC x (slp c R) (slq c R) (slj c R) fun NN =>
      let (m, cm) := if n.k < lm then (0, 0) else match mixA c R H d0 NN with | some m => (m, 170) | none => (mixB c R H d0 NN, 660)
      let d := d0 ||| m
      let m1 := if n.k < lm then 0 else 1
      if d == 15 then some (d, cm, m1, 0, true) else
      match (if n.k < lf then none else F) with
      | some F => let f := orZ (folF c R F d NN); some (d ||| f, cm + 500, m1, 1, false)
      | none => some (d, cm, m1, 0, false)
    match z with
    | none => sub (some (p.1, k0)) st
    | some (d, cc, m1, f1, em) =>
      let st := { st with fc := st.fc + cc, mt := st.mt + m1, ft := st.ft + f1, ts := (((st.ts.modify j (· + m1)).modify (j + 1) (· + (if em then 1 else 0))).modify (j + 2) (· + f1)).modify (j + 3) (· + (if d == 15 && !em then 1 else 0)) }
      if d == 15 then st else sub (some (p.1, 15 ^^^ (15 &&& d))) st

structure BC where
  recs : Array (Option Rec)
  R : MR2
  H : HNum
  fb : Option FB

inductive BR where
  | non | c2 | ok (C : BC)

/-- as `K40W.smlE` (PartV13) -/
def smlN (e : ℕ) (a b : FR) : Bool :=
  Nat.ble (2 ^ e * (Nat.shiftLeft (tm a.m) b.q) + Nat.shiftLeft (oth 80 X1 b.m) a.q) (Nat.shiftLeft (Nat.max (adf (cz b.a) OF) (adf (cz b.b) OF)) a.q)
def preN (e : ℕ) (B : MBox) (b2 b3 : Bool) (w : FR) : Bool :=
  match (coF B.k1 B.i1 tF1 fun X => coF B.k2 B.i2 tF2 fun Y => coF B.k3 B.i3 tF3 fun s => rowF b2 b3 s w fun w3 => mulF X X fun x => mulF Y Y fun y =>
    invF w fun j => mulF x j fun r => mulF r r fun A2 => invF w3 fun j => mulF y j fun r => mulF r r fun A3 => subF A2 A3 fun a1 => subF A3 oneF fun a2 => subF oneF A2 fun a3 => some (smlN e a1 A2 || (smlN e a2 oneF || smlN e a3 oneF)) : Option Bool) with
  | some true => true
  | _ => false

/-- the start of a solution: family (as in `K40RN.CmdV8.startS`), number, tube box -/
structure QS where
  f : ℕ
  q : ℕ
  T : Option SCLeaf1.K40Q.BoxD
def rtS (b2 b3 : Bool) (z : QS) (B : MBox) : Option FR :=
  let j : Fin 4 := ⟨z.q % 4, Nat.mod_lt _ (by norm_num)⟩
  match z.f, z.T with
  | 1, _ => rtF b2 b3 j 6 B fun w => some w
  | 2, _ => rtF2 b2 b3 j 6 B fun w => some w
  | 0, some T => K40RN.G8.w8 b2 b3 (.tube T j 3 0) B fun w => some w
  | _, some T => K40RN.G8.w8 b2 b3 (.tube T j 0 3) B fun w => some w
  | _, none => none

def boxR (b2 b3 : Bool) (sw : ℕ) (q : QS) (B : MBox) : BR :=
  match rtS b2 b3 q B with
  | none => .non
  | some w => if sw != 0 && preN sw B b2 b3 w then .c2 else
    match (massG B b2 b3 w fun R => some R : Option MR2) with
    | none => .non
    | some R => let H := hnum B (gLow B (!b2 && !b3))
      .ok ⟨(List.range 6).toArray.map (fun c => mkRec ⟨c % 6, Nat.mod_lt _ (by norm_num)⟩ H R fun Q => some Q), R, H, fbG B R fun F => some F⟩

structure Rule where
  stops : Array ℕ
  dirs : Array ℕ
  lf : ℕ
  dks : ℕ
  mixAll : Bool
  e : ℕ
  sw : ℕ
  bud : ℕ
  md : ℕ
  lt : ℕ := 0
  cm : Bool := false
  lms : Array ℕ := #[]
  lfs : Array ℕ := #[]
  dt : ℕ := 99
  pr : ℕ := 12
  pl : Bool := false
  ap : AP := ⟨4, 2, 18, 6⟩
  smp : ℕ := 5
  em : ℕ := 100
deriving Inhabited

def sq (l : CL) : ℕ := l.foldl (fun s e => s + e.2.length) 0
/-- the living area in units of `2 ^ -40` of the full square -/
def area (l : CL) : Float := l.foldl (fun s e => e.2.foldl (fun s n => s + 1 / (4 ^ n.k : ℕ).toFloat) s) 0

def ancK (ks : ℕ) (n : Nk) : Nk := if n.k ≤ ks then n else ⟨ks, n.X >>> (n.k - ks), n.Y >>> (n.k - ks)⟩

/-- one run of a box at the halving number `t`: the squares of the list one after the other; `lms` = filters from this level, `stops` = deepest level (as a number of levels below the first level of the list when 100 is added) -/
def runBox (G : Rule) (C : BC) (t : ℕ) (l : CL) (a : Acc) : CL × Acc × String :=
  let lx := G.lms.getD t (G.lms.back!)
  let used := l.foldl (fun (s : ℕ) e => if e.2.isEmpty then s else s ||| (1 <<< e.1.c.val)) 0
  let nused := (List.range 6).foldl (fun (c : ℕ) b => if (used >>> b) &&& 1 == 1 then c + 1 else c) 0
  let a := { a with charts := a.charts + nused, ccost := a.ccost + 280 * nused }
  l.foldl (fun (acc : CL × Acc × String) e =>
    if e.2.isEmpty then acc else
    match C.recs.getD e.1.c.val none with
    | none => ((e.1, e.2) :: acc.1, acc.2)
    | some Q =>
      let M := withL Q.M1 e.1.l1 e.1.l2 e.1.ys
      let F : Option FC := match C.fb with | some fb => fcG e.1.c C.R fb fun x => some x | none => none
      let (rs, st) := e.2.foldl (fun (s : List TR × TS) n => let (r, st) := planA G.ap ⟨G.e, 0, false⟩ t e.1.c C.R C.H F M Q.M2 lx n s.2; let (r, st) := again G.ap ⟨G.e, 0, false⟩ t e.1.c C.R C.H F M Q.M2 lx G.em n r st; (r :: s.1, st)) ([], ({ ts := acc.2.1.ts } : TS))
      let liv := rs.foldl (fun (s : List Nk) r => r.liv ++ s) []
      let a := { acc.2.1 with evs := acc.2.1.evs + st.ev, cost := acc.2.1.cost + rs.foldl (fun s r => s + r.c) 0, mc := acc.2.1.mc + st.nf, ts := st.ts }
      let str := if G.pl then (e.2.reverse.zip rs).foldl (fun (s : String) z => s ++ s!" {e.1.c.val},{e.1.l1},{e.1.l2},{e.1.ys}:{z.1.k},{z.1.X},{z.1.Y}:{z.2.t.str}") acc.2.2 else acc.2.2
      (if liv.isEmpty then acc.1 else (e.1, liv) :: acc.1, a, str)) ([], a, "")

structure BX where
  k : Array ℕ
  i : Array ℕ
deriving Inhabited
def BX.half (B : BX) (d a : ℕ) : BX := ⟨B.k.modify d (· + 1), B.i.modify d (fun x => 2 * x + a)⟩
def BX.off (B : BX) : Bool := (B.i[1]! * 2 ^ B.k[0]! > (B.i[0]! + 1) * 2 ^ B.k[1]!) || (2 * (2 ^ B.k[2]!) ^ 2 ≤ (2 ^ B.k[2]! + B.i[2]!) ^ 2)
def BX.box (B : BX) : MBox := ⟨B.k[0]!, B.i[0]!, B.k[1]!, B.i[1]!, B.k[2]!, B.i[2]!⟩

def dmp (B : BX) (l : CL) : String := l.foldl (fun s e => e.2.foldl (fun s n => s ++ s!" {e.1.c.val},{e.1.l1},{e.1.l2},{n.k},{n.X},{n.Y}") s) s!"DUMP {B.k[0]!} {B.i[0]!} {B.k[1]!} {B.i[1]!} {B.k[2]!} {B.i[2]!}"

def tot (a : Acc) : ℕ := a.cost + a.ccost + a.fcost

/-- one box: constants and run -/
def one (b2 b3 : Bool) (q : QS) (G : Rule) (B : BX) (t : ℕ) (l : CL) (a : Acc) : CL × Acc :=
  if G.stops.getD t (G.stops.back!) == 0 then (l, a) else
  let a0 := tot a
  let a := { a with boxes := a.boxes + 1, ccost := a.ccost + 700 + (if G.sw != 0 then 170 else 0) }
  let (l', a, str) := match boxR b2 b3 G.sw q B.box with
    | .non => (l, { a with noreg := a.noreg + 1 }, " NOREG")
    | .c2 => ([], { a with c2 := a.c2 + 1 }, " C2")
    | .ok C => runBox G C t l a
  let a := if G.pl then { a with plan := a.plan.push s!"BOX {B.k[0]!} {B.i[0]!} {B.k[1]!} {B.i[1]!} {B.k[2]!} {B.i[2]!}{str}" } else a
  (l', { a with nb := a.nb.modify t (· + 1), cb := a.cb.modify t (· + (tot a - a0)), lv := a.lv.modify t (· + sq l'), dump := if t == G.dt then a.dump.push (dmp B l') else a.dump })

/-- value of a direction: on a sample of the kept squares, 5 points for a square that ends, 1 for a quarter that ends, in the two halves -/
def dval (b2 b3 : Bool) (q : QS) (G : Rule) (B : BX) (d : ℕ) (l : CL) : ℕ × ℕ :=
  let all : Array (Cas × Nk) := l.foldl (fun s e => e.2.foldl (fun s n => s.push (e.1, n)) s) #[]
  let m := min G.smp all.size
  let sm : List (Cas × Nk) := (List.range m).filterMap fun i => all[(2 * i + 1) * all.size / (2 * m)]?
  [0, 1].foldl (fun (s : ℕ × ℕ) h =>
    let H := B.half d h
    if H.off then (s.1 + 1000 * m, s.2) else
    match boxR b2 b3 G.sw q H.box with
    | .non => s
    | .c2 => (s.1 + 1000 * m, s.2)
    | .ok C => sm.foldl (fun (s : ℕ × ℕ) z =>
      match C.recs.getD z.1.c.val none with
      | none => s
      | some Q =>
        let M := withL Q.M1 z.1.l1 z.1.l2 z.1.ys
        let F : Option FC := match C.fb with | some fb => fcG z.1.c C.R fb fun x => some x | none => none
        match tst ⟨G.e, 0, false⟩ 0 z.1.c C.R C.H F M Q.M2 3 z.2 { ts := #[] } with
        | (some _, st) => (s.1 + 1000, s.2 + st.ev)
        | (none, st) =>
          let (o, e, st) := probe { G.ap with km := z.2.k + 7 } ⟨G.e, 0, false⟩ 0 z.1.c C.R C.H F M Q.M2 3 0 z.2 st
          (s.1 + (if o then 1000 - 60 * Nat.log2 (e + 1) else 400 - 20 * Nat.log2 (e + 1)), s.2 + st.ev)) s) (0, 0)

partial def sol (b2 b3 : Bool) (q : QS) (G : Rule) (B : BX) (t : ℕ) (l : CL) (a : Acc) : Acc :=
  let pls (a : Acc) (x : String) : Acc := if G.pl then { a with plan := a.plan.push x } else a
  if B.off then pls a "OFF" else
  if tot a > G.bud then { pls a "CUT" with cut := true } else
  let (l', a) := one b2 b3 q G B t l a
  if l'.isEmpty then a else
  if t ≥ G.md then { pls a "OPEN" with opn := a.opn + sq l' } else
  let d := if t < G.dirs.size then G.dirs[t]! else G.dirs[G.dirs.size - 3 + (t - G.dirs.size) % 3]!
  let (d, a) := if d < 3 then (d, a) else
    let v0 := dval b2 b3 q G B 0 l'; let v1 := dval b2 b3 q G B 1 l'; let v2 := dval b2 b3 q G B 2 l'
    let a := { a with evs := a.evs + v0.2 + v1.2 + v2.2, lv := a.lv.modify 47 (· + (v0.2 + v1.2 + v2.2)) }
    if v0.1 ≥ v1.1 && v0.1 ≥ v2.1 then (0, a) else if v1.1 ≥ v2.1 then (1, a) else (2, a)
  sol b2 b3 q G (B.half d 1) (t + 1) l' (sol b2 b3 q G (B.half d 0) (t + 1) l' (pls a s!"HALF {d}"))

/-! ## cases and parts (after `K40RN.Plan8.casesOf`) -/

/-- digit at the place `p` -/
def dgp (p a : ℕ) : ℤ := if p == 0 then ((cz a : ℕ) : ℤ) - (549755813888 : ℤ) else
  (((((a >>> (80 * p - 40)) + 2 ^ 39) >>> 40) + 549755813888) % 1099511627776 : ℕ) - (549755813888 : ℤ)
def flI (z : ℤ) : Float := if z ≥ 0 then z.toNat.toFloat else -((-z).toNat.toFloat)
def two (q : ℕ) : Float := (2 : Float) ^ q.toFloat
abbrev FC2 := Float × Float
def midF (x : FR) : FC2 := (flI (dgp 0 x.a) / two x.q, flI (dgp 0 x.b) / two x.q)
def movF (x : FR) (p : ℕ) : Float := let a := flI (dgp p x.a); let b := flI (dgp p x.b); Float.sqrt (a * a + b * b)
def cdiv (a b : FC2) : FC2 := let d := b.1 * b.1 + b.2 * b.2; ((a.1 * b.1 + a.2 * b.2) / d, (a.2 * b.1 - a.1 * b.2) / d)

/-- registers of `w2`, `w3` on a box -/
def wReg (b2 b3 : Bool) (q : QS) (B : BX) : Option (FR × FR) :=
  match rtS b2 b3 q B.box with
  | none => none
  | some w => (coF B.k[2]! B.i[2]! tF3 fun s => rowF b2 b3 s w fun w3 => some (w, w3) : Option (FR × FR))
def cbrtF (z : FC2) (m : ℕ) : ℕ × ℕ × ℕ :=
  let r := Float.sqrt (z.1 * z.1 + z.2 * z.2); let t := (Float.atan2 z.2 z.1 + 6.283185307179586 * m.toFloat) / 3; let R := Float.pow r (1 / 3)
  let f := fun (q : Float) (o : Float) => (Float.floor (q + o + 0.5)).toUInt64.toNat
  (f (R * Float.cos t * 1024) 8192, f (R * Float.sin t * 1024) 8192, f (Float.cos t * 1048576) 16777216 + 67108864 * f (Float.sin t * 1048576) 16777216)
def cov1 (w w3 : FR) (cs : List Cas) (c : Fin 6) : Bool := match chkC w w3 cs c (some true) with | some b => b | none => false
/-- the cases on a box, or the direction of the halves (0, 1, 2) -/
def casesE (b2 b3 : Bool) (q : QS) (B : BX) : Except ℕ (Array Cas) := Id.run do
  let some (w, w3) := wReg b2 b3 q B | return .error (if B.k[0]! ≤ B.k[1]! && B.k[0]! ≤ B.k[2]! then 0 else if B.k[1]! ≤ B.k[2]! then 1 else 2)
  let mut r : Array Cas := #[]
  for ch in List.finRange 6 do
    if cov1 w w3 [] ch then continue
    let z := cdiv (let p := oP ch (1, 0) (midF w) (midF w3); (-p.1, -p.2)) (oJ ch (1, 0) (midF w) (midF w3))
    let cs := (Array.range 3).map fun m => let q := cbrtF z m; (⟨ch, q.1, q.2.1, q.2.2⟩ : Cas)
    if !cov1 w w3 cs.toList ch then
      let g : Option FR := invF (oJ ch oneF w w3) fun iJ => mulF (oP ch oneF w w3) iJ fun g => some g
      let (x, y, z) := match g with | none => (1.0, 1.0, 1.0) | some g => (movF g 30, movF g 35, movF g 37)
      return .error (if x ≥ y && x ≥ z then 0 else if y ≥ z then 1 else 2)
    r := r ++ cs
  return .ok r

/-- a solution on a box, in parts until the cases cover -/
partial def parts (b2 b3 : Bool) (q : QS) (G : Rule) (B : BX) (deep : ℕ) (a : Acc) : Acc :=
  let pls (a : Acc) (x : String) : Acc := { a with plan := a.plan.push x }
  if B.off then pls a "POFF" else
  match casesE b2 b3 q B with
  | .error d => if deep == 0 then { pls a "NOCASES" with cut := true } else
    parts b2 b3 q G (B.half d 1) (deep - 1) (parts b2 b3 q G (B.half d 0) (deep - 1) (pls a s!"PHALF {d}"))
  | .ok cs =>
    let l : CL := cs.toList.map fun c => (c, [⟨0, 0, 0⟩])
    let a := { pls a (cs.foldl (fun s c => s ++ s!" {c.c.val},{c.l1},{c.l2},{c.ys}") "CASES") with dump := a.dump.push "part" }
    sol b2 b3 q G B 0 l a

def say (s : String) : IO Unit := do
  let o ← IO.getStdout
  o.putStr (s.push (Char.ofNat 10))
  o.flush
def arrS (A : Array ℕ) : String := A.foldl (fun s v => s ++ " " ++ toString v) ""
def nats (s : String) : Array ℕ := ((s.splitOn ",").filter (fun x => x.length > 0)).toArray.map (·.toNat!)

end K40S.CutHL2

