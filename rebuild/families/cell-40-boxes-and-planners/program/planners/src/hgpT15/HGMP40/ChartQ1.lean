import HGMP40.ChartP1

set_option autoImplicit false
set_option maxRecDepth 100000

/-! # `HGMP40.ChartQ1`: exact letters in the chart of the ratio: `A3` (-,+), `A2` (+,-), `A3 / A2` (-,-) is the number of the box itself; the inverses and the quotients `w2 / x`, `w3 / y` from the letters `a, b` and the third parameter -/

namespace HGMP40

open K40W K40W.Flt PT PT.L35
open HGM40 (cjF zvF wcF gtF ltF icF ihF sgF rgF nsF isT offR offM offS massT c2W)

variable {A : Type}

/-- the number of the box -/
def dF (B : MBox) (K : FR → Option A) : Option A :=
  onlyIf (Nat.ble 3 B.k1) (onlyIf (Nat.ble 3 B.k2) (wcF (Nat.sub B.k1 3) B.i1 tF1 fun c1 => wcF (Nat.sub B.k2 3) B.i2 tF2 fun c2 => mulF iF c2 fun ic => addF c1 ic K))

/-- `A2, A3, A2 - A3, 1 / A2, 1 / A3, w2 / x, w3 / y` -/
def exQ (b2 b3 : Bool) (S : Sh) (B : MBox) (al be x y w w3 : FR) (K : FR → FR → FR → FR → FR → FR → FR → Option A) : Option A :=
  dF B fun d => coF B.k3 B.i3 tF3 fun r => bsel b2
    (invF y fun iy => isqF al fun ga => sgF ga S.a1 S.a2 fun a => K40S.CutP11L.mulN r a fun ra => K40S.CutP11L.mulN iF ra fun z2 => invF d fun i2 => K40S.CutP11L.mulN be iy fun e => K40S.CutP11L.mulN w3 iy fun z3 => K40S.CutP11L.mulN z3 z3 fun i3 => addF d e fun a1 => K d (ngF e) a1 i2 i3 z2 z3)
    (bsel b3
      (invF x fun ix => isqF be fun gb => sgF gb S.b1 S.b2 fun b => K40S.CutP11L.mulN r b fun rb => K40S.CutP11L.mulN iF rb fun z3 => invF d fun i3 => K40S.CutP11L.mulN al ix fun e => K40S.CutP11L.mulN w ix fun z2 => K40S.CutP11L.mulN z2 z2 fun i2 => subF (ngF e) d fun a1 => K (ngF e) d a1 i2 i3 z2 z3)
      (invF x fun ix => K40S.CutP11L.mulN al ix fun e => K40S.CutP11L.mulN w ix fun z2 => K40S.CutP11L.mulN z2 z2 fun i2 => K40S.CutP11L.mulN d (ngF e) fun A3 => subF oneF d fun od => K40S.CutP11L.mulN (ngF e) od fun a1 => invF d fun id => K40S.CutP11L.mulN id i2 fun i3 =>
        isqF al fun ga => sgF ga S.a1 S.a2 fun a => isqF be fun gb => sgF gb S.b1 S.b2 fun b => K40S.CutP11L.mulN r b fun rb => invF a fun ia => K40S.CutP11L.mulN rb ia fun u => K40S.CutP11L.mulN z2 u fun z3 => K (ngF e) A3 a1 i2 i3 z2 z3))

def remH (E qe qp : ℕ) : ℕ := Nat.add (Nat.div (Nat.mul 35 (Nat.mul (Nat.pow E 4) (Nat.shiftLeft 1 qp))) (Nat.shiftLeft 64 (Nat.mul 4 qe))) 1
/-- `(1 + e) ^ (-1/2)` for `|e| ≤ th / 8` -/
def pisqH (th : ℕ) (e : FR) (k : FR → Option A) : Option A :=
  frc (tm e.m) fun E => onlyIf (Nat.ble (Nat.mul 8 E) (Nat.mul th (Nat.shiftLeft 1 e.q)))
    (mulF (natF 5 29) e fun a1 => subF (natF 6 29) a1 fun a2 => mulF e a2 fun a3 => subF (natF 8 28) a3 fun a4 => mulF e a4 fun a5 => subF oneF (shF a5 4) fun p => slkF p (remH E e.q p.q) k)
def isqH (th : ℕ) (x : FR) (k : FR → Option A) : Option A :=
  lamS x fun l => mulF l l fun l2 => mulF l2 x fun g => subF g oneF fun e => pisqH th e fun u => mulF l u k
def letH (th : ℕ) (a : FR) (K : FR → Option A) : Option A := isqH th a fun r => K40S.CutP11L.mulN r r fun q => K40S.CutP11L.mulN q r K

/-- all constants of a box from the exact letters -/
def massQ (x y w w3 A2 A3 a1 i2 i3 z2 z3 : FR) (K : MR2 → Option A) : Option A :=
  invF x fun ix => invF y fun iy => invF w fun j2 => invF w3 fun j3 => K40S.CutP11L.mulN z2 i2 fun u2 => K40S.CutP11L.mulN z3 i3 fun u3 =>
    subF A3 oneF fun a2 => subF oneF A2 fun a3 => HGM40.letN a1 fun l1 => HGM40.letN a2 fun l2 => HGM40.letN a3 fun l3 =>
      K40S.CutP11L.mulN iF l1 fun v1 => K40S.CutP11L.mulN iF l2 fun v2 => K40S.CutP11L.mulN iF l3 fun v3 => K40S.CutP11L.mulN x A2 fun n2 => K40S.CutP11L.mulN y A3 fun n3 =>
        K40S.CutP11L.mulN l1 A2 fun q12 => K40S.CutP11L.mulN l1 A3 fun q13 => K40S.CutP11L.mulN l2 A2 fun q21 => K40S.CutP11L.mulN q21 A3 fun q23 => K40S.CutP11L.mulN l3 A3 fun q31 => K40S.CutP11L.mulN q31 A2 fun q32 =>
          K40S.CutP11L.mulN x a3 fun c12 => K40S.CutP11L.mulN y a2 fun c13 => K40S.CutP11L.mulN a3 i2 fun c21 => K40S.CutP11L.mulN y a1 fun e1 => K40S.CutP11L.mulN e1 i2 fun c23 => K40S.CutP11L.mulN a2 i3 fun c31 => K40S.CutP11L.mulN x a1 fun e2 => K40S.CutP11L.mulN e2 i3 fun c32 =>
            K40S.CutP11L.mulN A2 A3 fun A23 => K40S.CutP11L.mulN ix i2 fun g2 => K40S.CutP11L.mulN iy i3 fun g3 => K40S.CutP11L.mulN u2 g3 fun f23 => K40S.CutP11L.mulN u3 g2 fun f32 =>
              K ⟨w, w3, j2, j3, A2, A3, i2, i3, z2, z3, u2, u3, a1, a2, a3, l1, l2, l3, v1, v2, v3, n2, n3, q12, q13, q21, q23, q31, q32, c12, c13, c21, c23, c31, c32, A23, g2, g3, f23, f32⟩

/-- the same with the letters `letH th` -/
def massH (th : ℕ) (x y w w3 A2 A3 a1 i2 i3 z2 z3 : FR) (K : MR2 → Option A) : Option A :=
  invF x fun ix => invF y fun iy => invF w fun j2 => invF w3 fun j3 => K40S.CutP11L.mulN z2 i2 fun u2 => K40S.CutP11L.mulN z3 i3 fun u3 =>
    subF A3 oneF fun a2 => subF oneF A2 fun a3 => letH th a1 fun l1 => letH th a2 fun l2 => letH th a3 fun l3 =>
      K40S.CutP11L.mulN iF l1 fun v1 => K40S.CutP11L.mulN iF l2 fun v2 => K40S.CutP11L.mulN iF l3 fun v3 => K40S.CutP11L.mulN x A2 fun n2 => K40S.CutP11L.mulN y A3 fun n3 =>
        K40S.CutP11L.mulN l1 A2 fun q12 => K40S.CutP11L.mulN l1 A3 fun q13 => K40S.CutP11L.mulN l2 A2 fun q21 => K40S.CutP11L.mulN q21 A3 fun q23 => K40S.CutP11L.mulN l3 A3 fun q31 => K40S.CutP11L.mulN q31 A2 fun q32 =>
          K40S.CutP11L.mulN x a3 fun c12 => K40S.CutP11L.mulN y a2 fun c13 => K40S.CutP11L.mulN a3 i2 fun c21 => K40S.CutP11L.mulN y a1 fun e1 => K40S.CutP11L.mulN e1 i2 fun c23 => K40S.CutP11L.mulN a2 i3 fun c31 => K40S.CutP11L.mulN x a1 fun e2 => K40S.CutP11L.mulN e2 i3 fun c32 =>
            K40S.CutP11L.mulN A2 A3 fun A23 => K40S.CutP11L.mulN ix i2 fun g2 => K40S.CutP11L.mulN iy i3 fun g3 => K40S.CutP11L.mulN u2 g3 fun f23 => K40S.CutP11L.mulN u3 g2 fun f32 =>
              K ⟨w, w3, j2, j3, A2, A3, i2, i3, z2, z3, u2, u3, a1, a2, a3, l1, l2, l3, v1, v2, v3, n2, n3, q12, q13, q21, q23, q31, q32, c12, c13, c21, c23, c31, c32, A23, g2, g3, f23, f32⟩

/-- the run's constants with exact letters -/
def masQ (th : ℕ) (b2 b3 : Bool) (S : Sh) (B : MBox) (al be x y w w3 : FR) (K : MR2 → Option A) : Option A :=
  exQ b2 b3 S B al be x y w w3 fun A2 A3 a1 i2 i3 z2 z3 => if th == 0 then massQ x y w w3 A2 A3 a1 i2 i3 z2 z3 K else massH th x y w w3 A2 A3 a1 i2 i3 z2 z3 K

/-- the number `A3` of a box of (-,+) is within `2 ^ -e` of `1` -/
def c13N (e : ℕ) (B : MBox) : Bool := isT (dF B fun d => subF d oneF fun a => some (K40S.CutP11L.smlN e a oneF))

end HGMP40
