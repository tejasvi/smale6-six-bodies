import MM49ZN.DblYP
import K40SX.MissV1
import K40W.CubCstV3
import K40W.FltV2

set_option autoImplicit false
set_option maxRecDepth 100000

/-! # programs of `SCLU.CtrA1`, `SCLU.CtrA2` without the theorems, for the planners -/

namespace SCLU.CT

open K40F K40COV PT PT.L35 K40W K40W.Flt K40G K40FE K40SX K40SY RGC.K40B.Curve
open K40J.Sh (posRe)

/-- the switches and the switch of the centre -/
structure GN where
  y : GY
  c : Bool
  t : Bool := false
  k1 : ℕ := 0
  k3 : ℕ := 0

/-- `n / d <= t` and `t <= n / d` on the interval `[i, i + 1] / 2 ^ k` -/
def loB (n d k i : ℕ) : Bool := Nat.ble (Nat.mul n (Nat.pow 2 k)) (Nat.mul d i)

def hiB (n d k i : ℕ) : Bool := Nat.ble (Nat.mul d (Nat.succ i)) (Nat.mul n (Nat.pow 2 k))

/-- `eta <= (4/5) xi^2` on the box -/
def cvB (B : MBox) : Bool := Nat.ble (Nat.mul (Nat.mul 5 (Nat.succ B.i2)) (Nat.pow 4 B.k1)) (Nat.mul (Nat.mul 4 (Nat.mul B.i1 B.i1)) (Nat.pow 2 B.k2))

/-- the box lies in the first region, in the whole region -/
def inB1 (B : MBox) : Bool := (loB 3 8 B.k1 B.i1 && hiB 3 5 B.k1 B.i1) && (loB 1 9 B.k2 B.i2 && cvB B)

def inB2 (B : MBox) : Bool := (loB 3 8 B.k1 B.i1 && hiB 21 32 B.k1 B.i1) && (loB 1 9 B.k2 B.i2 && hiB 13 32 B.k2 B.i2)

/-- what the theorems give on a box: the centre for the pattern `(+,-)` only, `tb` = the test for the region -/
def inB3 (B : MBox) : Bool := loB 1 8 B.k2 B.i2
def cdv (a b : ℕ) : ℕ := (a + b - 1) / b
def rgN (tb : MBox → Bool) (b2 b3 : Bool) (B : MBox) : GN := ⟨rgY B, (b2 && !b3) && tb B, inB3 B, cdv (4 ^ B.k2) (4 * (B.i2 * B.i2)), cdv (8 ^ B.k2) (3 * (B.i2 * B.i2 * B.i2))⟩

/-- `k |a| <= |b|` -/
def cmL (k : ℕ) (a b : FR) : Bool := Nat.ble (Nat.shiftLeft (Nat.mul k (tm a.m)) b.q) (Nat.shiftLeft (Miss.lo b.a b.b b.m) a.q)

/-- `8 |Im z| < Re z` -/
def conT (x : FR) (K : Bool → Option Bool) : Option Bool := cstF 1 0 8 0 0 fun p => cstF 1 0 0 8 0 fun m => mulF p x fun a => mulF m x fun b => K (posRe a && posRe b)

/-- the number 9 -/
def nineF : FR := natF 9 28

/-- the region, `a = X1^2`, `b = X2^2`, `X3 = 1` -/
def ctU (R : MR2) (a b : FR) : Option Bool :=
  mulF R.A2 b fun P => mulF nineF a fun n => subG n P fun D => mulF R.w2 R.w2 fun w => subG oneF w fun E => conT R.A2 fun q1 => conT (ngF b) fun q2 =>
    some (cmL 2 D P && (cmL 7 E w && (cmL 6 b oneF && (q1 && q2))))

/-- **the leaf of the centre** -/
def ctL (gc : Bool) (ko lo : Option FR) (c : Fin 6) (R : MR2) (n : Nk) : Bool := match ko, lo with
  | some ka, some Lr => bsel gc (isT (unkN n fun U => nodM ka Lr U fun _ u2 v2 _ _ _ => match c with
      | 5 => ctU R u2 v2
      | 4 => ctU R v2 u2
      | _ => none)) false
  | _, _ => false

/-- the ring: `X1^2`, `X2^2` at most `4 eta^2`, `|w3| <= 3 eta^3` -/
def stU (k1 k3 : ℕ) (R : MR2) (a b : FR) : Option Bool := some ((cmL k1 a oneF && cmL k1 b oneF) && cmL k3 R.w3 oneF)
def stL (g : GN) (ko lo : Option FR) (c : Fin 6) (R : MR2) (n : Nk) : Bool := match ko, lo with
  | some ka, some Lr => bsel g.t (isT (unkN n fun U => nodM ka Lr U fun _ u2 v2 _ _ _ => match c with
      | 5 => stU g.k1 g.k3 R u2 v2
      | 4 => stU g.k1 g.k3 R v2 u2
      | _ => none)) false
  | _, _ => false

end SCLU.CT
