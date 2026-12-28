import K40SY.DblX2

set_option autoImplicit false
set_option maxRecDepth 100000

/-! # programs of `K40SY.DblY1`, `K40SY.DblY2` without the theorems, for the planner -/

namespace K40SY

open K40F K40COV PT PT.L35 K40W K40W.Flt K40G K40FE K40SX RGC.K40B.Curve

/-- which statements hold on the box: the pair `1, 2` with `|w3| >= 1/4`; the pair `1, 3` with `|w2| >= 1/4`, `3/4`, `19/20` -/
structure GY where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  e : Option (ℕ × ℕ)

/-- `n / d` with `d = 4 ^ k`: at least `8 eta^2` on the box and at least `1/8` (`1/4` if the box reaches below `xi^2 = 1/2`) -/
def thY (B : MBox) : Option (ℕ × ℕ) :=
  bsel (upR 16 1 B.k2 B.i2 && upR 50 47 B.k1 B.i1) (some (Nat.max (bsel (Nat.ble (Nat.pow 4 B.k1) (Nat.mul 2 (Nat.mul B.i1 B.i1))) (Nat.pow 4 B.k2) (Nat.mul 2 (Nat.pow 4 B.k2))) (Nat.mul 64 (Nat.mul (Nat.succ B.i2) (Nat.succ B.i2))), Nat.mul 8 (Nat.pow 4 B.k2))) none

/-- what the three theorems give on a box -/
def rgY (B : MBox) : GY :=
  ⟨rg1 B, rg2 B, upR 16 1 B.k2 B.i2 && upR 5 4 B.k1 B.i1, (upR 16 1 B.k2 B.i2 && upR 25 22 B.k1 B.i1) || (upR 32 1 B.k2 B.i2 && upR 50 47 B.k1 B.i1), thY B⟩

/-- the weights: for the pair `1, 2`, for the pair `1, 3` -/
def wY2 (g : GY) (R : MR2) : Bool := (g.a && gfr 1 4 R.w3) || (match g.e with | some t => Nat.ble 1 t.2 && gfr t.1 t.2 R.w3 | none => false)

def wY3 (g : GY) (R : MR2) : Bool := (g.b && gfr 1 4 R.w2) || ((g.c && gfr 3 4 R.w2) || (g.d && gfr 19 20 R.w2))

/-- **the leaf** -/
def dbY (g : GY) (ko lo : Option FR) (c : Fin 6) (R : MR2) (n : Nk) : Bool := match ko, lo with
  | some ka, some Lr => bsel (wY2 g R || wY3 g R) (isT (unkN n fun U => nodM ka Lr U fun _ u2 v2 dp dq dj =>
      some ((wY2 g R && nrX (ltX c u2 v2 dp dq dj).1 (ltX c u2 v2 dp dq dj).2.1 (ltX c u2 v2 dp dq dj).2.2) || (wY3 g R && nrX (ltX c u2 v2 dp dq dj).2.1 (ltX c u2 v2 dp dq dj).1 (ltX c u2 v2 dp dq dj).2.2)))) false
  | _, _ => false

end K40SY
