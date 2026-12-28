import SCLK.CmbV1

set_option autoImplicit false
set_option maxRecDepth 100000

/-!
# `SCLK.CmbP1`: planner side of the combined test `SCLK.CB.setW`: choice of the multipliers of one square; no theorem

The four functions of a pair (light mass `f`, energy `V`, relation `R`, fold number `J`) with the programs of the test itself; `scl_lp` (scl_lp.c) looks for `X = a f + b V + l R + m J` with `Im X = - 1` in the centre and little variation; `- i X` has the numbers of the leaf. Every choice is run through the test itself before it counts.
-/

namespace SCLK.CBP

open PT PT.L35 K40F K40W K40W.Flt K40SZ SCLK.V3 SCLK.CB

@[extern "scl_lp"] opaque lp (d : FloatArray) (use : UInt32) : FloatArray

def plc : Array ℕ := #[0, 30, 35, 37, 43, 60, 65, 67, 70, 72, 73, 74, 78, 80, 86, 90, 95, 97, 100, 102, 103, 104, 105, 107, 108, 109, 110, 111, 113, 115, 116, 117, 121, 123, 129]
def dgZ (p a : ℕ) : Float := let v := Nat.land (Nat.shiftRight (Nat.add a BB) (80 * p)) (nat_lit 0xffffffffffffffffffff); if v ≥ 2 ^ 79 then (v - 2 ^ 79).toFloat else - (2 ^ 79 - v).toFloat
/-- the 35 coefficients and the rest of a register, read with the scale 31 -/
def coeZ (x : FR) (o : FloatArray) : FloatArray :=
  let s : Float := 1 / 2147483648
  let o := plc.foldl (fun (o : FloatArray) p => (o.push (s * dgZ p x.a)).push (s * dgZ p x.b)) o
  o.push (s * ((x.m >>> 320) % (2 ^ 80)).toFloat)
def noZ (o : FloatArray) : FloatArray := (List.range 71).foldl (fun (o : FloatArray) i => o.push (if i == 70 then -1 else 0)) o
def puZ (o : Option FR) (d : FloatArray) : FloatArray := match o with | none => noZ d | some x => coeZ x d

/-- the functions of one pair: the programs in `stF`, `stV`, `stR`, `stJ` -/
def fnF (s2 s3 : Bool) (G : Option (FR × FR)) : Option FR := match G with | none => none | some p => pmF (s2 != s3) p.1 p.2 some
def fnV (s2 s3 : Bool) (E : Option E6) : Option FR := match E with | none => none | some e => pmF (!s2) e.k1 e.m2 fun a => pmF s3 a e.m3 fun k => mulF k k fun k2 => mulF k2 e.q3 some
def fnR (s2 s3 : Bool) (Q : Option (FR × FR × FR)) : Option FR := match Q with | none => none | some q => pmF s2 q.1 q.2.1 fun a => pmF s3 a q.2.2 some
def fnJ (s2 s3 : Bool) (J : Option J10) : Option FR := match J with
  | none => none
  | some j => pmF s2 j.p1 j.q1 fun a => pmF s3 a j.j1 fun R1 => pmF s2 j.p2 j.q2 fun a => pmF s3 a j.j2 fun R2 => pmF (s2 == s3) j.fj1 (ngF j.fq1) fun F1 => pmF (s2 == s3) j.fj2 (ngF j.fq2) fun F2 => mulF R1 F2 fun a => mulF R2 F1 fun b => subF a b some

/-- the 116 bits of a pair from the numbers of the program -/
def codeW (use : ℕ) (q : FloatArray) : ℕ :=
  let v : Array Float := #[-(q.get! 1), q.get! 3, -(q.get! 2), q.get! 5, -(q.get! 4), q.get! 7, -(q.get! 6)]
  let mx := v.foldl (fun (m : Float) x => max m x.abs) 0
  if !(mx > 0) then 0 else
  let r (i : ℕ) : ℕ := (Float.round (v[i]! / mx * 32700 + 32768)).toUInt64.toNat
  let p (i : ℕ) : ℕ := if v[i]! > 0 then (Float.round (v[i]! / mx * 32700)).toUInt64.toNat else 0
  use + (r 0 <<< 4) + (p 1 <<< 20) + (r 2 <<< 36) + (r 3 <<< 52) + (r 4 <<< 68) + (r 5 <<< 84) + (r 6 <<< 100)

/-- sets of functions, the cheap ones first (bits 0 `f`, 1 `V`, 2 `R`, 3 `J`) -/
def sets : List ℕ := [5, 7, 12, 13, 15]

/-- one pair: the first set of functions that ends it, or none -/
def pick1 (i : ℕ) (G : Option (FR × FR)) (E : Option E6) (Q : Option (FR × FR × FR)) (J : Option J10) : Option ℕ :=
  let s2 := i % 2 == 0; let s3 := i / 2 == 0
  let f := fnF s2 s3 G; let V := fnV s2 s3 E; let r := fnR s2 s3 Q; let j := fnJ s2 s3 J
  let d := puZ j (puZ r (puZ V (puZ f (FloatArray.emptyWithCapacity 284))))
  let have_ : ℕ := (if f.isSome then 1 else 0) + (if V.isSome then 2 else 0) + (if r.isSome then 4 else 0) + (if j.isSome then 8 else 0)
  let try1 (use : ℕ) (mg : Float) : Option ℕ :=
    let q := lp d use.toUInt32
    if q.get! 0 < mg then none else
    let w := codeW use q
    if w != 0 && cls w s2 s3 G E Q J == some true then some w else none
  -- all functions first: no other set can do more
  match try1 have_ 0.01 with
  | none => none
  | some w0 => match sets.findSome? (fun u => if u &&& have_ == u && u != have_ then try1 u 0.04 else none) with
    | some w => some w
    | none => some w0

/-- **the number of the test for one square**; `d0` = pairs that are dead without a filter; the first pair without multipliers ends it -/
def pick (c : Fin 6) (R : MR2) (H : HNum) (F : FC) (d0 : ℕ) (N : NR) : Option ℕ :=
  match gR c R N with
  | none => none
  | some r => match gF c R N with
    | none => none
    | some g =>
      let E := gFV c R N; let J := gJ c R F N; let Q := some r; let G := some g
      let W : Option ℕ := (List.range 4).foldl (fun (s : Option ℕ) i => match s with
        | none => none
        | some W => if (d0 >>> i) &&& 1 == 1 then some W else match pick1 i G E Q J with
          | none => none
          | some w => some (W + (w <<< (116 * i)))) (some 0)
      match W with
      | none => none
      | some 0 => none
      | some W => match setW (64 * W) c R H F d0 N with | some m => if (m ||| d0) &&& 15 == 15 then some (64 * W) else none | none => none

/-- price of the test in plain leaves: the functions that are made, then every pair -/
def prW (w : ℕ) : ℕ :=
  let z := w &&& 63; let W := w >>> 6
  let u := (List.range 4).foldl (fun s i => s ||| ((W >>> (116 * i)) &&& 15)) 0
  let b (k x : ℕ) : ℕ := if (u >>> k) &&& 1 == 1 then x else 0
  let old := (if z &&& 1 != 0 then 10 else 0) + (if z &&& 2 != 0 then 10 else 0) + (if z &&& 4 != 0 then 15 else 0) + (if z &&& 8 != 0 then 15 else 0) + (if z &&& 16 != 0 then 15 else 0)
  4 + old + b 0 3 + b 1 6 + b 2 6 + b 3 14 + (List.range 4).foldl (fun s i => let p := (W >>> (116 * i)) &&& 15; s + (if p &&& 1 != 0 then 1 else 0) + (if p &&& 2 != 0 then 2 else 0) + (if p &&& 4 != 0 then 1 else 0) + (if p &&& 8 != 0 then 3 else 0)) 0

/-- a number in base 16 with the letters a .. p, the first digit first, between `[` and `]` -/
def str16 (z : ℕ) : String :=
  let n := (Nat.log2 z) / 4 + 1
  "[" ++ (List.range n).foldl (fun (s : String) i => s.push (Char.ofNat (97 + (z >>> (4 * (n - 1 - i))) % 16))) "" ++ "]"

end SCLK.CBP
