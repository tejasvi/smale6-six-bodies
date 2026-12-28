import K40SX.MissV1
import K40SX.LeafV1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-! # `MM49ZN.ZonL2`, programs only: for the planner; theorems in the module of the same name -/

namespace MM49ZN

open K40F K40COV PT PT.L35 K40W K40W.Flt K40G K40FE K40SX RGC.K40B.Curve
def upR (x : FR) : ℕ := Nat.succ (Nat.shiftRight (Nat.shiftLeft (tm x.m) (nat_lit 40)) x.q)
def loR (x : FR) : ℕ := Nat.shiftRight (Nat.shiftLeft (Miss.lo x.a x.b x.m) (nat_lit 40)) x.q
def mU (a b : ℕ) : ℕ := Nat.succ (Nat.shiftRight (Nat.mul a b) (nat_lit 40))
def mL (a b : ℕ) : ℕ := Nat.shiftRight (Nat.mul a b) (nat_lit 40)
def cuU (x : ℕ) : ℕ := mU (mU x x) x
def cuL (x : ℕ) : ℕ := mL (mL x x) x
/-- one step for a root -/
def nw {A : Type} (n x : ℕ) (K : ℕ → A) : A := fnat (Nat.div (Nat.add x (Nat.div n x)) (nat_lit 2)) K
/-- about the root of `n` -/
def sqN {A : Type} (n : ℕ) (K : ℕ → A) : A := fnat n fun n => fnat (Nat.pow (nat_lit 2) (Nat.succ (Nat.div (Nat.log2 n) (nat_lit 2)))) fun x =>
  nw n x fun x => nw n x fun x => nw n x fun x => nw n x fun x => nw n x fun x => nw n x K
/-- the bounds of one body: mass, `m A` (down, up), `A`, `1 / A`, `z = w / m`, `z / A`, letter `X` (up, down) -/
structure BN where
  M : ℕ
  Nl : ℕ
  N : ℕ
  B : ℕ
  I : ℕ
  Z : ℕ
  U : ℕ
  x : ℕ
  l : ℕ
/-- the bounds of one pair: difference of the positions (up, down), of the squares of the letters (up, down) -/
structure PN where
  E : ℕ
  e : ℕ
  D : ℕ
  d : ℕ
/-- **the inequality for the pair 2, 3** -/
def zonT (b1 b2 b3 : BN) (q1 q2 q3 : PN) : Bool :=
  fnat (cuL (mL b2.l b3.l)) fun h => fnat (mU q1.E (cuU q1.D)) fun r1 => fnat (mL q2.e (cuL q2.d)) fun r2 => fnat (mL q3.e (cuL q3.d)) fun r3 =>
  (Nat.ble (nat_lit 1) h && (Nat.ble (nat_lit 1) r2 && Nat.ble (nat_lit 1) r3)) &&
  (fnat (cuU b1.x) fun x1 => fnat (cuU b2.x) fun x2 => fnat (cuU b3.x) fun x3 =>
  sqN (Nat.div (Nat.shiftLeft (Nat.mul h h) (nat_lit 40)) r1) fun p1 => sqN (Nat.div (Nat.shiftLeft (Nat.mul x3 x3) (nat_lit 40)) r2) fun p2 => sqN (Nat.div (Nat.shiftLeft (Nat.mul x2 x2) (nat_lit 40)) r3) fun p3 =>
  fnat (Nat.pred p1) fun P1 => fnat (Nat.succ p2) fun P2 => fnat (Nat.succ p3) fun P3 =>
  fnat (mU (mU b1.M x1) (Nat.add (mU b2.B P2) (mU b3.B P3))) fun s => fnat (Nat.sub (mL b1.Nl P1) s) fun N =>
  (Nat.ble (nat_lit 1) N && (Nat.ble (Nat.mul (Nat.mul P1 P1) r1) (Nat.shiftLeft (Nat.mul h h) (nat_lit 40)) && (Nat.ble (Nat.shiftLeft (Nat.mul x3 x3) (nat_lit 40)) (Nat.mul (Nat.mul P2 P2) r2) && Nat.ble (Nat.shiftLeft (Nat.mul x2 x2) (nat_lit 40)) (Nat.mul (Nat.mul P3 P3) r3)))) &&
  (fnat (Nat.add (mU (mU b3.B b2.Z) x2) (mU (mU b2.B b3.Z) x3)) fun D => fnat (mU b1.I (Nat.add (mU b2.M P3) (mU b3.M P2))) fun a =>
  fnat (Nat.succ (Nat.div (Nat.pow (nat_lit 2) (nat_lit 120)) (Nat.mul b2.l b2.l))) fun s2 => fnat (Nat.succ (Nat.div (Nat.pow (nat_lit 2) (nat_lit 120)) (Nat.mul b3.l b3.l))) fun s3 =>
  fnat (Nat.add b1.N (mU (mU b1.x b1.x) (Nat.add (mU b2.N s2) (mU b3.N s3)))) fun q =>
  (Nat.ble (Nat.pow (nat_lit 2) (nat_lit 120)) (Nat.mul s2 (Nat.mul b2.l b2.l)) && Nat.ble (Nat.pow (nat_lit 2) (nat_lit 120)) (Nat.mul s3 (Nat.mul b3.l b3.l))) &&
  (fnat (Nat.add (Nat.mul a D) (Nat.mul b1.U N)) fun u => fnat (Nat.add (Nat.mul (nat_lit 3) D) (Nat.mul (nat_lit 8) N)) fun w =>
  Nat.ble (Nat.succ (Nat.mul (Nat.mul u u) (Nat.pow (Nat.mul q D) (nat_lit 3)))) (Nat.shiftLeft (Nat.mul (nat_lit 24) (Nat.mul (Nat.pow N (nat_lit 3)) (Nat.mul w w))) (nat_lit 200)))))
def o40 : ℕ := nat_lit 1099511627776
/-- the letters are at most 1 -/
def cap (n : ℕ) : ℕ := bsel (Nat.ble n o40) n o40
def bod (n i A z u : FR) (xu xl : ℕ) (K : BN → Bool) : Bool :=
  fnat (upR n) fun N => fnat (loR n) fun Nl => fnat (upR i) fun I => fnat (mU N I) fun M => fnat (upR A) fun B => fnat (upR z) fun Z => fnat (upR u) fun U => fnat xu fun xu => fnat xl fun xl => K ⟨M, Nl, N, B, I, Z, U, xu, xl⟩
def par (a d : FR) (K : PN → Bool) : Bool := fnat (upR a) fun E => fnat (loR a) fun e => fnat (upR d) fun D => fnat (loR d) fun d => K ⟨E, e, D, d⟩
/-- the three pairs, from the registers of a square -/
def zonC (c : Fin 6) (R : MR2) (U v dp dq dj : FR) : Bool :=
  fnat (cap (upR U)) fun uu => fnat (loR U) fun ul => fnat (cap (upR v)) fun vu => fnat (loR v) fun vl =>
  par R.a1 (e1O c dp dq dj) fun q1 => par R.a2 (e2O c dp dq dj) fun q2 => par R.a3 (e3O c dp dq dj) fun q3 =>
  bod R.n2 R.i2 R.A2 R.z2 R.u2 (x2O c o40 uu vu) (x2O c o40 ul vl) fun b2 => bod R.n3 R.i3 R.A3 R.z3 R.u3 (x3O c o40 uu vu) (x3O c o40 ul vl) fun b3 =>
  fnat (x1O c o40 uu vu) fun xu => fnat (x1O c o40 ul vl) fun xl =>
  zonT ⟨o40, o40, o40, o40, o40, o40, o40, xu, xl⟩ b2 b3 q1 q2 q3 || (zonT b2 b3 ⟨o40, o40, o40, o40, o40, o40, o40, xu, xl⟩ q2 q3 q1 || zonT b3 ⟨o40, o40, o40, o40, o40, o40, o40, xu, xl⟩ b2 q3 q1 q2)
/-- **the leaf** -/
def zonL (ko lo : Option FR) (c : Fin 6) (R : MR2) (n : Nk) : Bool := match ko, lo with
  | some ka, some Lr => isT (unkN n fun U => nodM ka Lr U fun v _ _ dp dq dj => some (zonC c R U v dp dq dj))
  | _, _ => false

end MM49ZN
