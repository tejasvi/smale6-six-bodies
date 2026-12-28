import RspBox
import RealDefs
import NearReal
noncomputable section

set_option autoImplicit false

/-!
# Goal: what the boxes give for a real configuration `q` (the three hypotheses of `Final.lean`)

`q : TL ℝ` with `Act q`, signs `s2c s3c t2c t3c`, `T` in `[-1, 1]`, `v > 0`.  `vS = 27263/2^19` (about .052) is the border between the class boxes and the
boxes of the cut by HoldR.
-/

namespace P32F
open P32T P32L

def Sg (x : ℝ) : Prop := x = 1 ∨ x = -1
/-- the configurations the boxes speak about -/
structure InC (q : TL ℝ) : Prop where
  act : Act q
  s2 : Sg q.s2c
  s3 : Sg q.s3c
  t2 : Sg q.t2c
  t3 : Sg q.t3c
  T0 : -1 ≤ q.T
  T1 : q.T ≤ 1
  v0 : 0 < q.v
  u0 : 0 < q.u
  S0 : q.S ≠ 0
/-- the linear layer has at most one solution -/
def Uq (q : TL ℝ) : Prop := ∀ z : Un ℂ, Lin (qC q).toPt ⟨0, 0, 0, 0, 0⟩ z → z = ⟨0, 0, 0, 0, 0⟩
/-- `z` solves the linear layer -/
def Ls (q : TL ℝ) (z : Un ℂ) : Prop := Lin (qC q).toPt (rhsH (PH2 (qC q) (m3C q)) (PH3 (qC q) (m2C q)) (PH0 (qC q))) z
/-- the value `H` -/
noncomputable def H0 (q : TL ℝ) (z : Un ℂ) : ℂ :=
  HH (qC q).toPt z ((qC q).toPt.om * PH0 (qC q)) (PH2 (qC q) (m3C q)) (PH3 (qC q) (m2C q))

/-- 12 complex classes, 140 boxes -/
def GoalC : Prop := ∀ q : TL ℝ, InC q → ¬(q.s2c = q.t2c ∧ q.s3c = q.t3c) → q.v ≤ 27263/524288 → Uq q ∧ ∀ z : Un ℂ, Ls q z → H0 q z ≠ 0
/-- the cut by HoldR, 8 boxes -/
def GoalX : Prop := ∀ q : TL ℝ, InC q → 27263/524288 ≤ q.v → q.v ≤ 93009/1048576 → 0 < P32T.nhv q.toPt
/-- 4 real classes. `mu = 1`, `M = R + 1 + l2 + l3`, `Geo`, `RCls` come from the strip and from T1 -/
def GoalR : Prop := ∀ q : TL ℝ, InC q → q.s2c = q.t2c → q.s3c = q.t3c → q.v ≤ 27263/524288 →
  Uq q ∧ (q.mu = 1 → q.Mp = q.toPt.Mp → P32N.Geo q.toPt → P32N.RCls q.toPt q.y0 q.y1 q.y2 q.y3 q.s2c q.s3c →
    ∀ (k : ℝ) (al be al2 be2 : Fin 4 → ℝ), 0 < k → ¬ RealOrd q.toPt q.y0 q.y1 q.y2 q.y3 q.s2c q.s3c k al be al2 be2)

end P32F
