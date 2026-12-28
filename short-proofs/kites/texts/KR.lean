import Mathlib
import KF
import KT

set_option autoImplicit false

/-!
# KR.lean: the program over the real numbers and what it means for a kite

`numR`: the operations of the program over `ℝ`. `IsKit k q`, `IsKitE k l`: the numbers `q`, `l` that a chart hands to the program are those of the kite `k`.
`Tyr k`: the branch of the kite (result of the types). `RelP rel k`: the T1 relation, `EndR rel k`, `EndR6 rel k`: what the boxes prove on the curve.
Then the numbers of the charts of a kite and the statements that link them (`ChartDom`, `Chart1Link`, `ChartCLink`, `RestLink`).
Definitions only; the statements are proved in other files.
-/

namespace KS

/-- `v` with `v^k f = 1` (`v > 0` for `k > 1`) -/
noncomputable def rroot (k : ℕ) (f : ℝ) : ℝ :=
  if k = 1 then f⁻¹ else if k = 2 then (Real.sqrt f)⁻¹ else (f ^ (1 / 3 : ℝ))⁻¹

noncomputable def numR : Num ℝ Prop where
  num n k := (n : ℝ) / 2 ^ k
  add a b := a + b
  sub a b := a - b
  neg a := -a
  smul n a := (n : ℝ) * a
  mul a b := a * b
  nrm a := a
  root k f := rroot k f
  sqrt f := Real.sqrt f
  pos a := 0 < a
  ng a := a < 0
  bor p q := p ∨ q
  band p q := p ∧ q

/-- the branch of a kite with `x3 < x2`: principal roots, body 2 of type A, body 3 of type B, `K = 4 pi^2 < 4` -/
structure Tyr (k : KD) : Prop where
  hx : k.x3 < k.x2
  a2 : 0 < k.a2
  a3 : 0 < k.a3
  u : k.u < 0
  v : 0 < k.v
  b2 : k.T * k.b2 < 0
  b3 : 0 < k.T * k.b3
  t3 : 3 * (k.T * k.b3) < k.T ^ 2 * k.a3
  hK : k.K < 4

/-- the numbers of the chart are those of the kite -/
structure IsKit (k : KD) (q : SKit ℝ) : Prop where
  T : q.T = k.T
  s : q.s = k.T ^ 2
  E : q.E = k.E
  u : q.u = k.u
  v : q.v = k.v
  ka : q.ka = 1 / k.K
  B2 : q.B2 = k.B2
  B3 : q.B3 = k.B3
  d : q.d = k.B2 - k.B3
  S22 : q.S22 = k.S22
  S2 : q.S2 = Real.sqrt k.S22
  Sq : q.Sq = k.S22
  a2 : q.a2 = k.a2
  a3 : q.a3 = k.a3

structure IsKitE (k : KD) (l : SKitE ℝ) : Prop where
  R2 : l.R2 = KD.k5r k.a2 k.b2
  L2 : k.T * l.L2 = KD.k5i k.a2 k.b2
  R3 : l.R3 = KD.k5r k.a3 k.b3
  L3 : k.T * l.L3 = KD.k5i k.a3 k.b3
  et2 : k.T ^ 2 * l.et2 = k.u * KD.k5r k.a2 k.b2 + 3 / 2 * (k.B2 - 2 / k.K)
  et3 : k.T ^ 2 * l.et3 = k.v * KD.k5r k.a3 k.b3 + 3 / 2 * (k.B3 - 2 / k.K)

/-- the T1 relations of the seven trees (kites with `x3 < x2`, `pi > 0`); 2 and 8 also take the pattern (-,+), which the test `n y3 > 0` excludes;
5 is the relation OO with the bodies 2 and 3 exchanged -/
def RelP (rel : ℕ) (k : KT) : Prop :=
  (rel = 1 ∧ k.EE 1 (-1)) ∨ (rel = 2 ∧ (k.EE (-1) (-1) ∨ k.EE (-1) 1)) ∨ (rel = 3 ∧ k.Mx) ∨ (rel = 4 ∧ k.OO) ∨
  (rel = 5 ∧ (k.n * k.y3) ^ 2 - (k.m * k.y2) ^ 2 + 4 * k.q ^ 2 = 0) ∨
  (rel = 7 ∧ k.Anti 1 (-1)) ∨ (rel = 8 ∧ (k.Anti (-1) (-1) ∨ k.Anti (-1) 1))

/-- what mode 6 proves at the end of the curve -/
def EndR6 (rel : ℕ) (k : KT) : Prop :=
  k.toKD.D3 ≠ 0 ∧ (rel = 1 → 0 < k.Abr 1 (-1)) ∧ (rel = 2 → k.EE (-1) (-1) ∧ 0 < k.Abr (-1) (-1)) ∧ (rel = 8 → k.Anti (-1) (-1)) ∧ rel ≠ 5

/-- what mode 5 proves at the end of the curve -/
def EndR (rel : ℕ) (k : KT) : Prop :=
  EndR6 rel k ∧ (rel = 1 → k.HH (k.bEE 1 (-1)) (k.bEE 1 (-1)) ≠ 0) ∧ (rel = 2 → k.HH (k.bEE (-1) (-1)) (k.bEE (-1) (-1)) ≠ 0) ∧
  (rel = 7 → k.HH (k.bAnti 1 (-1)) (k.bAnti 1 (-1)) ≠ 0) ∧ (rel = 8 → k.HH (k.bAnti (-1) (-1)) (k.bAnti (-1) (-1)) ≠ 0) ∧
  (rel = 3 → ∀ s2 s3 : ℝ, (s2 = 1 ∨ s2 = -1) → (s3 = 1 ∨ s3 = -1) →
    k.HH (k.BMx s2 s3) (k.BMx s2 s3) ≠ k.HH (k.CMx s2 s3) (k.CMx s2 s3) ∨ k.HH (k.BMx s2 s3) (k.CMx s2 s3) ≠ 0) ∧
  (rel = 4 → ∀ s2 s3 : ℝ, (s2 = 1 ∨ s2 = -1) → (s3 = 1 ∨ s3 = -1) →
    k.HH (k.BOO s2 s3) (k.BOO s2 s3) ≠ k.HH (k.COO s2 s3) (k.COO s2 s3) ∨ k.HH (k.BOO s2 s3) (k.COO s2 s3) ≠ 0)

/-- **the link after the charts**: a passed test says that the kite is at the end of its curve with the last signs -/
def RestLink : Prop :=
  ∀ (k : KT) (rel md : ℕ) (ng : Bool) (q : SKit ℝ) (l : SKitE ℝ), Tyr k.toKD → 0 < k.pi → IsKit k.toKD q → IsKitE k.toKD l →
    rel ∈ ({1, 2, 3, 4, 5, 7, 8} : Set ℕ) → RelP rel k → rest numR rel md ng q l → (md = 5 → EndR rel k) ∧ (md ≠ 5 → EndR6 rel k)

/-- no T1 relation for `pi < 0`: `n y3 > m y2 + 2 |y0|`, that is `n y3 > m y2 + 2 p - 2 q` -/
def RestLink9 : Prop :=
  ∀ (k : KT) (md : ℕ) (ng : Bool) (q : SKit ℝ) (l : SKitE ℝ), Tyr k.toKD → k.pi < 0 → IsKit k.toKD q →
    rest numR 9 md ng q l → k.m * k.y2 + 2 * k.p - 2 * k.q < k.n * k.y3

/-! ## The numbers of the charts -/

namespace KD

variable (k : KD)

/-- `tau_j = b_j / (T a_j)` -/
noncomputable def ta : ℝ := k.b2 / (k.T * k.a2)
noncomputable def tb : ℝ := k.b3 / (k.T * k.a3)
/-- `p = |Ph02|` -/
noncomputable def pp : ℝ := Real.sqrt (k.a2 ^ 2 + k.b2 ^ 2)
/-- `r^2`, `r^3 = 1 - 3 tau_3` -/
noncomputable def rs2 : ℝ := (1 - 3 * k.tb) ^ (2 / 3 : ℝ)
/-- `dk = Re Ph02^-2 - r^2` -/
noncomputable def dk : ℝ := (k.a2 ^ 2 - k.b2 ^ 2) / (k.a2 ^ 2 + k.b2 ^ 2) ^ 2 - k.rs2

end KD

/-- the kites lie in the root boxes: chart 1 for `p ≥ 9/16`, chart 3 for `p < 9/16`, `dk ≤ 13/4 p`, chart 4 else -/
def ChartDom : Prop :=
  ∀ k : KD, k.x3 < k.x2 → Tyr k ∧ k.T ^ 2 < 3 ∧ k.ta < 0 ∧ 0 < k.tb ∧ k.tb < 5 / 16 ∧ (9 / 16 ≤ k.pp → -6 < k.ta) ∧
    (k.pp < 9 / 16 → -(k.pp / 4) ≤ k.dk ∧ k.dk ≤ 9 / 4)

/-- the root free tests of chart 1 fail at a kite with `p ≥ 9/16`, the others get the numbers of the kite -/
def Chart1Link : Prop :=
  ∀ k : KD, Tyr k → 9 / 16 ≤ k.pp →
    ¬ test0 numR (k.T * k.T) k.ta k.tb ∧
    ∀ (x y : SBody ℝ) (c : SChA ℝ), x = body numR (k.T * k.T) k.ta → y = body numR (k.T * k.T) k.tb → c = chA numR (k.T * k.T) k.ta k.tb x y →
      0 < c.c2 → IsKit k (kit1 numR k.T (k.T * k.T) x y c) ∧ IsKitE k (kitE1 numR x y k.ta k.tb)

/-- charts 3 and 4: from `p`, `dk`, `tau_3` to the numbers of the kite -/
def ChartCLink : Prop :=
  ∀ k : KD, Tyr k → k.pp < 9 / 16 → ∀ (z : SChZ ℝ) (s2 : ℝ) (c : SChC ℝ) (u : SBody ℝ) (d : SChD ℝ),
    z = chZ numR k.pp k.dk k.tb → s2 = (if k.T < 0 then Real.sqrt z.d2 else -Real.sqrt z.d2) → c = chC numR z k.pp s2 → u = body numR c.s k.tb →
      d = chD numR z c k.dk k.tb u → 0 ≤ z.d2 ∧ IsKit k (kitC numR k.pp c u d) ∧ IsKitE k (kitEC numR z c u k.tb)

end KS
