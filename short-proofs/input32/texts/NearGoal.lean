import Goal
import NearHom
noncomputable section

set_option autoImplicit false

/-!
# NearGoal: what a box in the parameters `(x, r)` gives for a configuration of a real class

`dC q y`: the data of `NearDefs` over the complex numbers, `y` = the solution of the linear layer with the complex forcing (letters `F0 .. F3`).
`NearFact q`: for the solution `s` of the second order equations over these data: `Re q8 < -1/64`, `rb1` and `e1` in balls. (Letters and forcing carry the
factor `1 + i`, the second order its square, `q8` the number `(1+i)^4 = -4`.)
-/

namespace P32F
open P32T P32L Complex

noncomputable def dC (q : TL ℝ) (y : Un ℂ) : P32N.Nd ℂ where
  toPt := (qC q).toPt
  y0 := (qC q).y0
  y1 := (qC q).y1
  y2 := (qC q).y2
  y3 := (qC q).y3
  M := (qC q).Mp
  g0 := F0 (qC q)
  g1 := F1 (qC q)
  g2 := F2 (qC q)
  g3 := F3 (qC q)
  Uh := y.U / (qC q).S
  Lh := y.La / (qC q).S
  W := y.W
  G := y.G
  Q := y.Q
  wo := (qC q).v / (qC q).S^2

def NearFact (q : TL ℝ) : Prop := ∀ (y : Un ℂ) (s : P32N.N2 ℂ), Ls q y → (∀ i < 5, P32N.nearF (dC q y) s i = 0) →
  (64 * P32N.q8 (dC q y) s + 1).re < 0 ∧ ‖P32N.rb1 (dC q y)‖ ≤ 16 ∧ ‖P32N.e1a (dC q y) + (1 + I) * P32N.e1b (dC q y)‖ ≤ 80

end P32F
