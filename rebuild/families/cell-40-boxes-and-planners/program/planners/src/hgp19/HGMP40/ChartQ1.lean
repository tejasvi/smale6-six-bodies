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
    (invF y fun iy => isqF al fun ga => sgF ga S.a1 S.a2 fun a => mulF r a fun ra => mulF iF ra fun z2 => invF d fun i2 => mulF be iy fun e => mulF w3 iy fun z3 => mulF z3 z3 fun i3 => addF d e fun a1 => K d (ngF e) a1 i2 i3 z2 z3)
    (bsel b3
      (invF x fun ix => isqF be fun gb => sgF gb S.b1 S.b2 fun b => mulF r b fun rb => mulF iF rb fun z3 => invF d fun i3 => mulF al ix fun e => mulF w ix fun z2 => mulF z2 z2 fun i2 => subF (ngF e) d fun a1 => K (ngF e) d a1 i2 i3 z2 z3)
      (invF x fun ix => mulF al ix fun e => mulF w ix fun z2 => mulF z2 z2 fun i2 => mulF d (ngF e) fun A3 => subF oneF d fun od => mulF (ngF e) od fun a1 => invF d fun id => mulF id i2 fun i3 =>
        isqF al fun ga => sgF ga S.a1 S.a2 fun a => isqF be fun gb => sgF gb S.b1 S.b2 fun b => mulF r b fun rb => invF a fun ia => mulF rb ia fun u => mulF z2 u fun z3 => K (ngF e) A3 a1 i2 i3 z2 z3))

/-- all constants of a box from the exact letters -/
def massQ (x y w w3 A2 A3 a1 i2 i3 z2 z3 : FR) (K : MR2 → Option A) : Option A :=
  invF x fun ix => invF y fun iy => invF w fun j2 => invF w3 fun j3 => mulF z2 i2 fun u2 => mulF z3 i3 fun u3 =>
    subF A3 oneF fun a2 => subF oneF A2 fun a3 => letF a1 fun l1 => letF a2 fun l2 => letF a3 fun l3 =>
      mulF iF l1 fun v1 => mulF iF l2 fun v2 => mulF iF l3 fun v3 => mulF x A2 fun n2 => mulF y A3 fun n3 =>
        mulF l1 A2 fun q12 => mulF l1 A3 fun q13 => mulF l2 A2 fun q21 => mulF q21 A3 fun q23 => mulF l3 A3 fun q31 => mulF q31 A2 fun q32 =>
          mulF x a3 fun c12 => mulF y a2 fun c13 => mulF a3 i2 fun c21 => mulF y a1 fun e1 => mulF e1 i2 fun c23 => mulF a2 i3 fun c31 => mulF x a1 fun e2 => mulF e2 i3 fun c32 =>
            mulF A2 A3 fun A23 => mulF ix i2 fun g2 => mulF iy i3 fun g3 => mulF u2 g3 fun f23 => mulF u3 g2 fun f32 =>
              K ⟨w, w3, j2, j3, A2, A3, i2, i3, z2, z3, u2, u3, a1, a2, a3, l1, l2, l3, v1, v2, v3, n2, n3, q12, q13, q21, q23, q31, q32, c12, c13, c21, c23, c31, c32, A23, g2, g3, f23, f32⟩

/-- the run's constants with exact letters -/
def masQ (b2 b3 : Bool) (S : Sh) (B : MBox) (al be x y w w3 : FR) (K : MR2 → Option A) : Option A :=
  exQ b2 b3 S B al be x y w w3 fun A2 A3 a1 i2 i3 z2 z3 => massQ x y w w3 A2 A3 a1 i2 i3 z2 z3 K

end HGMP40
