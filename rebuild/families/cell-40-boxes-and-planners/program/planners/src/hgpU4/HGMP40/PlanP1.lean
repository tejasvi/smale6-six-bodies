import HGM40.PlanM6
import HGMP40.ChartQ1

set_option autoImplicit false
set_option maxRecDepth 100000

/-!
# `HGMP40.PlanP1` (PlanM1 with a general box of masses, `SC2`, a try to end a box by a few further halvings before it becomes a part, keys of the parts): THE PLANNER for boxes of the chart of the row, on the planner library (`K40S.CutP11L`)

Outer tree of a cell (`outT`): `OFF`, `HALF d`, `SHEETS a1 a2 b1 b2` and four trees of sheets (`SOFF`, `SG`, `SHALF d`, `PART n`). Inner plan of a part (`inner`): `CASES ..`, `BOX ..`, `HALF d`, `OFF`.
A box = three levels and numbers in `(Re d + 8) / 16`, `(Im d + 8) / 16`, third parameter.
-/

namespace HGMP40

open K40W K40W.Flt PT PT.L35 K40S.CutP11L K40S.Ev2C
open HGM40 (offR offM offS massT c2W)

/-! ## floating point numbers of the chart (choice of directions only) -/

def csqF (z : FC2) : FC2 := let r := Float.sqrt (z.1 * z.1 + z.2 * z.2); (Float.sqrt ((r + z.1) / 2), (if z.2 ≥ 0 then 1 else -1) * Float.sqrt ((r - z.1) / 2))
def cabF (a : FC2) : Float := Float.sqrt (a.1 * a.1 + a.2 * a.2)
def tagF (z : FC2) : ℕ × ℕ := let r := cabF z; let f (x : Float) : ℕ := (Float.floor (128 + 100 * x / r + 0.5)).toUInt64.toNat; (f z.1, f z.2)
/-- the root on the side of its direction -/
def sidF (z : FC2) (d1 d2 : ℕ) : FC2 := if z.1 * (d1.toFloat - 128) + z.2 * (d2.toFloat - 128) < 0 then (-z.1, -z.2) else z

/-- what a cell needs -/
structure WS where
  b2 : Bool
  b3 : Bool
  C : MBox
  H : HNum
  S : Sh := ⟨228, 128, 228, 128⟩
  sp : Float
  sd : ℕ := 60
  q : Bool := false
  h1 : ℕ := 0
  lh : ℕ := 0

/-- `al` and the principal roots `a`, `b` of `1 / al`, `1 / be` at a point of the chart of the ratio -/
def rtsF (b2 b3 : Bool) (d1 d2 r : Float) : FC2 × FC2 × FC2 :=
  let t : FC2 := (r * r * d1, r * r * d2)
  let q : FC2 := (1 + t.1, t.2)
  let al : FC2 := if b2 then (-t.1, -t.2) else if b3 then q else cdiv (1, 0) q
  let be : FC2 := if b2 then q else if b3 then (-t.1, -t.2) else cdiv t q
  (al, cdiv (1, 0) (csqF al), cdiv (1, 0) (csqF be))
/-- `xi, eta, s` at a point of the chart -/
def ptF (w : WS) (d1 d2 r : Float) : Float × Float × Float :=
  let (_, a0, b0) := rtsF w.b2 w.b3 d1 d2 r
  let a := sidF a0 w.S.a1 w.S.a2; let b := sidF b0 w.S.b1 w.S.b2
  let r3 := r * r * r
  let im (t : Float) (z : FC2) : FC2 := (-t * z.2, t * z.1)
  let (h, h', e) : Float × Float × FC2 :=
    if w.b2 then let w2 := im r3 a; let z : FC2 := (1 + w2.1, w2.2); let h := cabF z / cabF b; let w3 := im h b; (r3, h, cdiv (-w3.1, -w3.2) z)
    else if w.b3 then let w3 := im r3 b; let z : FC2 := (1 + w3.1, w3.2); let h := cabF z / cabF a; let w2 := im h a; (h, r3, cdiv (-w2.1, -w2.2) z)
    else let z : FC2 := (a.1 + r3 * b.1, a.2 + r3 * b.2); let h := 1 / cabF z; let e := im h z; (h, h * r3, (-e.1, -e.2))
  (Float.pow h (1 / 3), Float.pow h' (1 / 3), Float.tan (Float.atan2 e.2 e.1 / 4))
/-- centre and half sides of a box -/
def cenB (B : MBox) : Float × Float × Float × Float × Float × Float :=
  let p (k : ℕ) : Float := Float.pow 2 k.toFloat
  (8 * (2 * B.i1.toFloat + 1) / p B.k1 - 8, 8 / p B.k1, 8 * (2 * B.i2.toFloat + 1) / p B.k2 - 8, 8 / p B.k2, (2 * B.i3.toFloat + 1) / p (B.k3 + 1), 1 / p (B.k3 + 1))
/-- largest movement of the masses in the three directions of the box, in widths of the level 5 (the same trees for every cell) -/
def sprd (w : WS) (B : MBox) : Array Float :=
  let (a, da, b, db, r, dr) := cenB B
  let g : Array Float := #[-1, 0, 1]
  let u (k : ℕ) : Float := Float.pow 2 k.toFloat
  let V : Array (Float × Float × Float) := Id.run do
    let mut V := #[]
    for x in g do for y in g do for z in g do V := V.push (ptF w (a + 0.98 * x * da) (b + 0.98 * y * db) (r + 0.98 * z * dr))
    return V
  let nm (p q : Float × Float × Float) : Float := max (Float.abs (p.1 - q.1) * u 5) (max (Float.abs (p.2.1 - q.2.1) * u 5) (Float.abs (p.2.2 - q.2.2) * u 5))
  (Array.range 3).map fun d =>
    let st := if d == 0 then 9 else if d == 1 then 3 else 1
    (Array.range 27).foldl (fun (m : Float) i => if (i / st) % 3 == 0 then max m (max (nm V[i]! V[i + 2 * st]!) (max (nm V[i]! V[i + st]!) (nm V[i + st]! V[i + 2 * st]!))) else m) 0
def argm (v : Array Float) : ℕ := if v[0]! ≥ v[1]! && v[0]! ≥ v[2]! then 0 else if v[1]! ≥ v[2]! then 1 else 2
/-- relative movement of a register in the three directions -/
def relM (x : FR) : Array Float := let m := cabF (midF x) + 1.0e-30; #[movF x 30 / m, movF x 35 / m, movF x 37 / m]
/-- the best direction when the roots or the cube root have no register: largest relative movement of `al`, `be`, of the third parameter and of the explicit mass -/
def dirN1 (w : WS) (B : MBox) : ℕ :=
  let (a, da, b, db, r, dr) := cenB B
  let (a0, _, _) := rtsF w.b2 w.b3 a b r
  let m := min (cabF a0) (cabF (1 - a0.1, -a0.2)) + 1.0e-30
  let ex (p : Float × Float × Float) : Float := if w.b2 then p.2.1 else p.1
  let c := ex (ptF w a b r)
  let mv (x y z : Float) : Float :=
    let (a1, _, _) := rtsF w.b2 w.b3 (a + x) (b + y) (r + z); let (a2, _, _) := rtsF w.b2 w.b3 (a - x) (b - y) (r - z)
    max (cabF (a1.1 - a2.1, a1.2 - a2.2) / (2 * m)) (max (3 * z / r) (3 * Float.abs (ex (ptF w (a + x) (b + y) (r + z)) - ex (ptF w (a - x) (b - y) (r - z))) / c))
  argm #[mv da 0 0, mv 0 db 0, mv 0 0 dr]
/-- the best direction while the letters have no sign: largest relative movement of `al`, `be` only (the principal roots may jump) -/
def dirN0 (_ : WS) (B : MBox) : ℕ :=
  let (a, da, b, db, r, dr) := cenB B
  argm #[r * r * da, r * r * db, 2 * r * cabF (a, b) * dr]
/-- the best direction when a letter has no register -/
def dirN2 (al be x y : FR) : ℕ :=
  match (invF x fun ix => invF y fun iy => mulF al ix fun a => mulF be iy fun b => subF b a fun a1 => addF b oneF fun a2 => addF oneF a fun a3 => some (a1, a2, a3) : Option (FR × FR × FR)) with
  | none => 0
  | some (a1, a2, a3) =>
    let sz (z : FR) : Float := (restF z).toFloat / (Nat.max (adf (cz z.a) OF) (adf (cz z.b) OF) + 1).toFloat
    let z := if sz a1 ≥ sz a2 && sz a1 ≥ sz a3 then a1 else if sz a2 ≥ sz a3 then a2 else a3
    let l := relM z
    -- the rest of the register against its linear movement; a large rest comes from the powers of the third parameter
    if sz z > 1.5 * l[argm l]! / Float.pow 2 z.q.toFloat then argm (relM (if sz be ≥ sz al then be else al)) else argm l

/-- the same with exact letters -/
def dirQ (w : WS) (B : MBox) (al be : FR) : ℕ :=
  match (chA w.b2 w.b3 w.S B al be fun x y w2 w3 => exQ w.b2 w.b3 w.S B al be x y w2 w3 fun A2 A3 a1 _ _ _ _ => subF A3 oneF fun a2 => subF oneF A2 fun a3 => some (a1, a2, a3) : Option (FR × FR × FR)) with
  | none => dirN1 w B
  | some (a1, a2, a3) =>
    let sz (z : FR) : Float := (restF z).toFloat / (Nat.max (adf (cz z.a) OF) (adf (cz z.b) OF) + 1).toFloat
    let z := if sz a1 ≥ sz a2 && sz a1 ≥ sz a3 then a1 else if sz a2 ≥ sz a3 then a2 else a3
    let l := relM z
    if sz z > 1.5 * l[argm l]! / Float.pow 2 z.q.toFloat then argm (relM (if sz be ≥ sz al then be else al)) else argm l

/-! ## one box -/

inductive BW where
  | off (n : ℕ) | non (n : ℕ) | c2 | ok (C : BC) (w2 w3 : FR)

/-- registers of a box, or why there are none; the tests in the order of the plan -/
def boxW (w : WS) (sw : ℕ) (B : MBox) (recs : Bool := true) : BW :=
  if offR w.b2 w.b3 w.C B then .off 0 else if offL w.b2 w.b3 w.S w.C B then .off 2 else
  match (alF w.b2 w.b3 B fun al be => some (al, be) : Option (FR × FR)) with
  | none => .non 0
  | some (al, be) =>
    match (chA w.b2 w.b3 w.S B al be fun x y w2 w3 => some (x, y, w2, w3) : Option (FR × FR × FR × FR)) with
    | none => .non 1
    | some (x, y, w2, w3) =>
      if offM w.C x y || offS w.b2 w.b3 w.C w2 w3 then .off 1 else
      if (if !w.b2 then sw != 0 && c23W sw al be x y else c2W sw al be x y) then .c2 else
      match (if w.q then masQ w.lh w.b2 w.b3 w.S B al be x y w2 w3 fun R => some R else massT x y w2 w3 fun R => some R : Option MR2) with
      | none => .non 2
      | some R =>
        if !recs then .ok ⟨#[], R, w.H, none⟩ w2 w3 else
        .ok ⟨(List.range 6).toArray.map (fun c => match (cub1 ⟨c % 6, Nat.mod_lt _ (by norm_num)⟩ 0 0 0 R fun M => some M : Option T1b.MB1) with
          | some M1 => cub2N ⟨c % 6, Nat.mod_lt _ (by norm_num)⟩ w.H R fun M2 => some (⟨M1, M2⟩ : Rec)
          | none => cub1K ⟨c % 6, Nat.mod_lt _ (by norm_num)⟩ 0 0 0 R fun M1 => cub2N ⟨c % 6, Nat.mod_lt _ (by norm_num)⟩ w.H R fun M2 => some (⟨M1, M2⟩ : Rec)), R, w.H, fbR x y R fun F => some F⟩ w2 w3

def bxS (B : BX) : String := s!"{B.k[0]!} {B.i[0]!} {B.k[1]!} {B.i[1]!} {B.k[2]!} {B.i[2]!}"

/-- the cases on a box, or the best direction -/
def casesW (w2 w3 : FR) : Except ℕ (Array Cas) := Id.run do
  let mut r : Array Cas := #[]
  for ch in List.finRange 6 do
    if cov1 w2 w3 [] ch then continue
    let z := cdiv (let p := oP ch (1, 0) (midF w2) (midF w3); (-p.1, -p.2)) (oJ ch (1, 0) (midF w2) (midF w3))
    let cs := (Array.range 3).map fun m => let q := cbrtF z m; (⟨ch, q.1, q.2.1, q.2.2⟩ : Cas)
    if !cov1 w2 w3 cs.toList ch then
      let g : Option FR := invF (oJ ch oneF w2 w3) fun iJ => mulF (oP ch oneF w2 w3) iJ fun g => some g
      return .error (match g with | some g => argm (relM g) | none => argm (relM (oJ ch oneF w2 w3)))
    r := r ++ cs
  return .ok r

/-- what to do with a box: direction of the halves with its reason, or the cases -/
inductive StW where
  | off | c2 | half (d : ℕ) (why : String) | go (cs : Array Cas)
def lookW (w : WS) (sw : ℕ) (B : BX) : StW :=
  match boxW w sw B.box false with
  | .off _ => .off
  | .c2 => .c2
  | .non 2 => match (alF w.b2 w.b3 B.box fun al be => chA w.b2 w.b3 w.S B.box al be fun x y _ _ => some (al, be, x, y) : Option (FR × FR × FR × FR)) with
    | some (al, be, x, y) => .half (if w.q then dirQ w B.box al be else dirN2 al be x y) "n2"
    | none => .half (dirN1 w B.box) "n?"
  | .non k => .half (dirN1 w B.box) s!"n{k}"
  | .ok _ w2 w3 =>
    let S := sprd w B.box
    if S[argm S]! > w.sp then .half (argm S) "s" else match casesW w2 w3 with
      | .error d => .half d "c"
      | .ok cs => .go cs

/-! ## the inner plan of a part -/

/-- one box: constants and run -/
def oneW (w : WS) (G : Rule) (B : BX) (t : ℕ) (l : CL) (a : Acc) : CL × Acc :=
  let a0 := tot a
  let a := { a with boxes := a.boxes + 1, ccost := a.ccost + 900 }
  let (l', a, str) := match boxW w G.sw B.box with
    | .non _ => (l, { a with noreg := a.noreg + 1 }, " NOREG")
    | .off k => ([], { a with spot := a.spot + 1 }, if k == 0 then "OFFR" else if k == 2 then "OFFL" else "OFF")
    | .c2 => ([], { a with c2 := a.c2 + 1 }, " C2")
    | .ok C _ _ =>
      let (est, ne) := if G.mxl == 0 then (0, 0) else sampL G.sme C 40 l
      let a : Acc := { a with evs := a.evs + ne }
      if G.mxl != 0 && est > G.mxl then (l, { a with noreg := a.noreg + 1, dump := a.dump.push s!"# BIG box {bxS B} estimate {est}" }, " NOREG") else runBox G C t l a
  let a := if G.pl then { a with plan := a.plan.push (if str.startsWith "OFF" then str else s!"BOX {bxS B}{str}") } else a
  (l', { a with nb := a.nb.modify t (· + 1), cb := a.cb.modify t (· + (tot a - a0)), lv := a.lv.modify t (· + sq l') })

/-- value of a direction on a sample of the living squares -/
def dvalW (w : WS) (G : Rule) (B : BX) (d : ℕ) (l : CL) : ℕ × ℕ :=
  let all : Array (Cas × Nk) := l.foldl (fun s e => e.2.foldl (fun s n => s.push (e.1, n)) s) #[]
  let m := min G.smp all.size
  let sm : List (Cas × Nk) := (List.range m).filterMap fun i => all[(2 * i + 1) * all.size / (2 * m)]?
  [0, 1].foldl (fun (s : ℕ × ℕ) h =>
    let H := B.half d h
    match boxW w G.sw H.box with
    | .non _ => s
    | .off _ => (s.1 + 1000 * m, s.2)
    | .c2 => (s.1 + 1000 * m, s.2)
    | .ok C _ _ => sm.foldl (fun (s : ℕ × ℕ) z =>
      match C.recs.getD z.1.c.val none with
      | none => s
      | some Q =>
        let M := withL Q.M1 z.1.l1 z.1.l2 z.1.ys
        let F : Option FC := match C.fb with | some fb => SCLK.V3.fcN z.1.c C.R fb fun x => some x | none => none
        let Fs : Option FC := match C.fb with | some fb => K40SZ.fcS z.1.c C.R fb fun x => some x | none => none
        let sr := smlR G.sme C.R z.1
        match tst ⟨G.e, 0, false, #[], 0, 0, G.cub, sr.1, sr.2, G.g1, G.g2, Fs, G.g3, G.gX⟩ 0 z.1.c C.R C.H F M Q.M2 3 z.2 { ts := #[] } with
        | (some _, st) => (s.1 + 1000, s.2 + st.ev)
        | (none, st) =>
          let (o, e, st) := probe { G.ap with km := z.2.k + 7 } ⟨G.e, 0, false, #[], 0, 0, G.cub, sr.1, sr.2, G.g1, G.g2, Fs, G.g3, G.gX⟩ 0 z.1.c C.R C.H F M Q.M2 3 0 z.2 st
          (s.1 + (if o then 1000 - 60 * Nat.log2 (e + 1) else 400 - 20 * Nat.log2 (e + 1)), s.2 + st.ev)) s) (0, 0)

/-- the direction when a box has no registers, as in `lookW` -/
def dirNR (w : WS) (G : Rule) (B : BX) : Option ℕ := match boxW w G.sw B.box false with
  | .non 2 => match (alF w.b2 w.b3 B.box fun al be => chA w.b2 w.b3 w.S B.box al be fun x y _ _ => some (al, be, x, y) : Option (FR × FR × FR × FR)) with
    | some (al, be, x, y) => some (if w.q then dirQ w B.box al be else dirN2 al be x y)
    | none => some (dirN1 w B.box)
  | .non _ => some (dirN1 w B.box)
  | _ => none

partial def solW (w : WS) (G : Rule) (B : BX) (t : ℕ) (l : CL) (a : Acc) : Acc :=
  let pls (a : Acc) (x : String) : Acc := if G.pl then { a with plan := a.plan.push x } else a
  let opnL (a : Acc) (x : String) (l : CL) : Acc :=
    if (a.dump.filter (·.startsWith "# OPN")).size ≥ 12 then a else
    let all := l.foldl (fun (s : Array (Cas × Nk)) e => e.2.foldl (fun s n => s.push (e.1, n)) s) #[]
    let lev := (List.range 20).foldl (fun s k => let n := (all.filter (·.2.k == k)).size; if n > 0 then s ++ s!" {k}:{n}" else s) ""
    { a with dump := a.dump.push ((all.extract 0 3).foldl (fun s z => s ++ s!" | {z.1.c.val},{z.1.l1},{z.1.l2} {z.2.k},{z.2.X},{z.2.Y}") s!"# OPN {x} box {bxS B} squares {all.size} levels{lev}") }
  if tot a > G.bud || (G.lim != 0 && tmE a.evs a.mc > G.lim) then { pls (opnL a "CUT" l) "CUT" with cut := true, opn := a.opn + sq l } else
  let nrg0 := a.noreg
  let (l', a) := oneW w G B t l a
  if l'.isEmpty then a else
  if t ≥ G.md then { pls (opnL a "OPEN" l') "OPEN" with opn := a.opn + sq l' } else
  let nr := if a.noreg > nrg0 then (match dirNR w G B with | some d => some d | none => if optN 4 == 1 then none else some (dirB (fun H => match boxW w G.sw H.box with | .ok C _ _ => (sampL G.sme C 12 l').1 | .non _ => 1000000 | _ => 0) (argm (sprd w B.box)) B)) else none
  let v0 := if nr.isSome then (0, 0) else dvalW w G B 0 l'; let v1 := if nr.isSome then (0, 0) else dvalW w G B 1 l'; let v2 := if nr.isSome then (0, 0) else dvalW w G B 2 l'
  let a := { a with evs := a.evs + v0.2 + v1.2 + v2.2, lv := a.lv.modify 47 (· + (v0.2 + v1.2 + v2.2)) }
  let S := sprd w B.box
  let ds := argm S
  let d := if nr.isSome then nr.getD 0 else if v0.1 == v1.1 && v1.1 == v2.1 then ds else
    let v (d : ℕ) (x : ℕ) : ℕ := if 16 * S[d]! < S[ds]! then 0 else x + 1
    let (a0, a1, a2) := (v 0 v0.1, v 1 v1.1, v 2 v2.1)
    if a0 ≥ a1 && a0 ≥ a2 then 0 else if a1 ≥ a2 then 1 else 2
  solW w G (B.half d 1) (t + 1) l' (solW w G (B.half d 0) (t + 1) l' (pls a s!"HALF {d}"))

/-- the plan of a part: cases, then the boxes -/
def inner (w : WS) (G : Rule) (B : BX) : Option Acc :=
  -- the leaves by sizes: switches from the cell, as in the run `SCLP.runN`
  let up (m k i : ℕ) : Bool := m * ((i + 1) * (i + 1)) ≤ 1 <<< (2 * k)
  let G : Rule := { G with g1 := (up 2 w.C.k1 w.C.i1 && up 16 w.C.k2 w.C.i2) || (up 16 w.C.k1 w.C.i1 && up 4 w.C.k2 w.C.i2), g2 := (up 2 w.C.k2 w.C.i2 && up 16 w.C.k1 w.C.i1) || (up 16 w.C.k2 w.C.i2 && up 4 w.C.k1 w.C.i1), g3 := C65S.KE.tnBE G.sw w.b2 w.C, gX := SCLU.CT.rgN SCLU.CT.inB2 w.b2 w.b3 w.C }
  match boxW w 0 B.box false with
  | .ok _ w2 w3 => match casesW w2 w3 with
    | .ok cs =>
      let a : Acc := { plan := #[cs.foldl (fun s c => s ++ s!" {c.c.val},{c.l1},{c.l2},{c.ys}") "CASES"] }
      some (solW w G B 0 (cs.toList.map fun c => (c, [⟨0, 0, 0⟩])) a)
    | .error _ => none
  | _ => none

/-! ## the outer tree -/

structure OS where
  pl : Array String := #[]
  off : ℕ := 0
  soff : ℕ := 0
  sg : ℕ := 0
  sl : ℕ := 0
  sc2 : ℕ := 0
  tri : ℕ := 0
  half : ℕ := 0
  sheets : ℕ := 0
  deep : ℕ := 0
  parts : Array (Sh × BX × ℕ × Float) := #[]
  why : Array (String × ℕ) := #[]
deriving Inhabited
def OS.add (s : OS) (x : String) : OS := { s with pl := s.pl.push x }
def OS.cnt (s : OS) (x : String) : OS := match s.why.findIdx? (·.1 == x) with
  | some i => { s with why := s.why.modify i fun p => (p.1, p.2 + 1) }
  | none => { s with why := s.why.push (x, 1) }

/-- a box that ends by the tests of the cell after at most `dp` further halvings: its lines -/
partial def tryO (w : WS) (sw : ℕ) (B : BX) (dp : ℕ) : Option (Array String) :=
  if offR w.b2 w.b3 w.C B.box || offG w.b2 w.b3 w.C B.box then some #["SG"] else
  if !w.b2 && offJ w.b3 w.C B.box then some #["SJ"] else
  if w.b3 && w.h1 != 0 && c13N w.h1 B.box then some #["SK"] else
  if !w.b2 && !w.b3 && offH w.C B.box then some #["SH"] else
  if offL w.b2 w.b3 w.S w.C B.box then some #["SL"] else
  match boxW w sw B.box false with
  | .off _ => some #["SOFF"]
  | .c2 => some #[if !w.b2 && !w.b3 then "SC3" else if w.b3 then "SC4" else "SC2"]
  | _ =>
    if dp == 0 then none else
    let S := sprd w B.box
    let d0 := argm S
    let d1 := argm (S.set! d0 (-1))
    let f (d : ℕ) : Option (Array String) := match tryO w sw (B.half d 0) (dp - 1) with
      | none => none
      | some a => match tryO w sw (B.half d 1) (dp - 1) with
        | none => none
        | some b => some (#[s!"SHALF {d}"] ++ a ++ b)
    match f d0 with
    | some a => some a
    | none => if dp ≥ 2 then f d1 else none

/-- one sheet -/
partial def outS (w : WS) (sw dt : ℕ) (B : BX) (deep : ℕ) (s : OS) : OS :=
  if offR w.b2 w.b3 w.C B.box || offG w.b2 w.b3 w.C B.box then { s.add "SG" with sg := s.sg + 1 } else
  if !w.b2 && offJ w.b3 w.C B.box then { s.add "SJ" with sg := s.sg + 1 } else
  if w.b3 && w.h1 != 0 && c13N w.h1 B.box then { s.add "SK" with sc2 := s.sc2 + 1 } else
  if !w.b2 && !w.b3 && offH w.C B.box then { s.add "SH" with sg := s.sg + 1 } else
  if offL w.b2 w.b3 w.S w.C B.box then { s.add "SL" with sl := s.sl + 1 } else
  match lookW w sw B with
  | .off => { s.add "SOFF" with soff := s.soff + 1 }
  | .half d y => if deep == 0 then { s.add s!"DEEP {w.S.a1} {w.S.a2} {w.S.b1} {w.S.b2} box {bxS B} {y}" with deep := s.deep + 1 } else outS w sw dt (B.half d 1) (deep - 1) (outS w sw dt (B.half d 0) (deep - 1) { (s.add s!"SHALF {d}").cnt y with half := s.half + 1 })
  | .c2 => { s.add (if !w.b2 && !w.b3 then "SC3" else if w.b3 then "SC4" else "SC2") with sc2 := s.sc2 + 1 }
  | .go cs => match (if dt == 0 then none else tryO w sw B dt) with
    | some a => { s with pl := s.pl ++ a, tri := s.tri + 1 }
    | none => let S := sprd w B.box
      { s.add "PART" with parts := s.parts.push (w.S, B, cs.size, S[argm S]!) }

/-- all sheets: the plane to the level `la`, the third parameter to the level `lr`; the sheets when the two letters have a side of the direction of the centre -/
partial def outA (w : WS) (sw la lr dt : ℕ) (B : BX) (deep : ℕ) (s : OS) : OS :=
  if offR w.b2 w.b3 w.C B.box then { s.add "OFF" with off := s.off + 1 } else
  let hv (d : ℕ) : OS := if deep == 0 then { s.add s!"DEEP {bxS B}" with deep := s.deep + 1 } else outA w sw la lr dt (B.half d 1) (deep - 1) (outA w sw la lr dt (B.half d 0) (deep - 1) { s.add s!"HALF {d}" with half := s.half + 1 })
  if B.k[2]! < lr then hv 2 else
  if B.k[0]! < 3 then hv 0 else if B.k[1]! < 3 then hv 1 else
  if offG w.b2 w.b3 w.C B.box then { s.add "OFF" with off := s.off + 1 } else
  if !w.b2 && offJ w.b3 w.C B.box then { s.add "OJ" with off := s.off + 1 } else
  if w.b3 && w.h1 != 0 && c13N w.h1 B.box then { s.add "OK" with sc2 := s.sc2 + 1 } else
  if !w.b2 && !w.b3 && offH w.C B.box then { s.add "OH" with off := s.off + 1 } else
  let nx := dirN0 w B.box
  if B.k[0]! < la || B.k[1]! < la then hv (if B.k[0]! ≤ B.k[1]! then 0 else 1) else
  let (a, _, b, _, r, _) := cenB B.box
  let (_, z2, z3) := rtsF w.b2 w.b3 a b r
  let t2 := tagF z2; let t3 := tagF z3
  let S : Sh := ⟨t2.1, t2.2, t3.1, t3.2⟩
  if !shC w.b2 w.b3 S B.box then hv nx else
  let s := { s.add s!"SHEETS {S.a1} {S.a2} {S.b1} {S.b2}" with sheets := s.sheets + 1 }
  [(false, false), (false, true), (true, false), (true, true)].foldl (fun s pq => outS { w with S := S.op pq.1 pq.2 } sw dt B w.sd s) s

def outer (w : WS) (sw la lr dt : ℕ) : OS := outA w sw la lr dt ⟨#[0, 0, 0], #[0, 0, 0]⟩ 80 {}

def mkW (d : Array ℕ) (sp : Float) : WS :=
  let b2 := d[0]! == 0; let b3 := d[0]! == 1
  let C : MBox := ⟨d[1]!, d[2]!, d[3]!, d[4]!, d[5]!, d[6]!⟩
  { b2 := b2, b3 := b3, C := C, H := hnum C (gLow C (!b2 && !b3)), sp := sp }
def mkG (e sw bud md lim lx mxl hul cub sme : ℕ) : Rule :=
  { stops := #[1], dirs := #[9, 9, 9], lf := 0, dks := 0, mixAll := true, e := e, sw := sw, bud := bud * 10000, md := md, lms := #[lx], dt := 99, pr := 0, pl := true, ap := ⟨4, 2, 18, 6⟩, smp := 3, em := 600, hul := hul, mxl := mxl, lim := lim * 1000, cub := cub, sme := sme }

/-- **both charts**: the outer tree in the chart of the row; a box on which the ratio is below 8 goes over to the whole square of the ratio (line `LINK`, then its tree; `LINK0` when this box of the third parameter was done before). Parts of the first chart are kept in `s0`, of the second in `s` -/
partial def outQ (w0 : HGM40.WS) (w : WS) (lp sw la lr dt : ℕ) (B : BX) (deep : ℕ) (s : HGM40.OS × OS × List (ℕ × ℕ)) : HGM40.OS × OS × List (ℕ × ℕ) :=
  let add (x : String) (s : HGM40.OS × OS × List (ℕ × ℕ)) := (s.1, s.2.1.add x, s.2.2)
  if HGM40.offR w.b2 w.b3 w.C B.box then add "OFF" s else
  let hv (d : ℕ) := if deep == 0 then add "DEEP" (s.1, { s.2.1 with deep := s.2.1.deep + 1 }, s.2.2) else outQ w0 w lp sw la lr dt (B.half d 1) (deep - 1) (outQ w0 w lp sw la lr dt (B.half d 0) (deep - 1) (add s!"HALF {d}" s))
  if B.k[2]! < lr then hv 2 else
  if B.k[0]! < 3 then hv 0 else if B.k[1]! < 3 then hv 1 else
  if HGM40.offG w.b2 w.b3 w.C B.box then add "OFF" s else
  if inP w.b2 w.b3 B.box then
    (if s.2.2.foldl (fun b p => b || (p.1 == B.k[2]! && p.2 == B.i[2]!)) false then add "LINK0" s else
      let o := outA w sw lp (B.k[2]!) dt ⟨#[0, 0, B.k[2]!], #[0, 0, B.i[2]!]⟩ 80 (s.2.1.add "LINK")
      (s.1, o, (B.k[2]!, B.i[2]!) :: s.2.2)) else
  let nx := (let (_, da, _, db, r, dr) := cenB B.box; let q := 1 / (1 + r * r); if !w.b2 && !w.b3 && 2 * r * q * q * dr > max da db then 2 else if B.k[0]! ≤ B.k[1]! then 0 else 1)
  if B.k[0]! < la || B.k[1]! < la then hv (if B.k[0]! ≤ B.k[1]! then 0 else 1) else
  let (a, _, b, _, r, _) := cenB B.box
  let (_, z2, z3) := HGM40.rtsF w.b2 w.b3 a b r
  let t2 := HGM40.tagF z2; let t3 := HGM40.tagF z3
  let S : HGM40.Sh := ⟨t2.1, t2.2, t3.1, t3.2⟩
  if !HGM40.shC w.b2 w.b3 S B.box then hv nx else
  let s1 := add s!"SHEETS {S.a1} {S.a2} {S.b1} {S.b2}" s
  [(false, false), (false, true), (true, false), (true, true)].foldl (fun s pq =>
    let o := HGM40.outS { w0 with S := S.op pq.1 pq.2 } (if w.b3 then 0 else sw) dt B 60 { s.1 with pl := #[] }
    ({ o with pl := #[] }, { s.2.1 with pl := s.2.1.pl ++ o.pl }, s.2.2)) s1

def outerQ (w0 : HGM40.WS) (w : WS) (lp sw la lr dt : ℕ) : HGM40.OS × OS := 
  if w.b2 || w.b3 then
    let (n, j) := if w.b2 then (w.C.k1, w.C.i1) else (w.C.k2, w.C.i2)
    let (k, i) := if n ≤ lr then (n, j) else (lr, j >>> (n - lr))
    let r := outQ w0 w lp sw la lr dt ⟨#[0, 0, k], #[0, 0, i]⟩ 80 ({}, ({} : OS).add s!"RB {k} {i}", []); (r.1, r.2.1)
  else let r := outQ w0 w lp sw la lr dt ⟨#[0, 0, 0], #[0, 0, 0]⟩ 80 ({}, {}, []); (r.1, r.2.1)

end HGMP40
