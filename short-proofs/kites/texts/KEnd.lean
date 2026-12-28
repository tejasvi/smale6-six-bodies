import KR
import KT2

set_option autoImplicit false

/-!
# KEnd.lean: what the boxes give for every kite with a T1 relation

`End rel K`: all last signs (`EndR`), or, next to an isolated kite with `H = 0` (relations 1, 2, 7, 8), the signs of mode 6 and the last test `spot` of KT2.lean over the real numbers.
Definitions only.
-/

namespace KS

/-- the last test at a kite with `H = 0`, at the point `(T, tau2, tau3)` of chart 1 -/
def SpotT (rel : ℕ) (T a b : ℝ) : Prop :=
  ∃ sc : ℝ, 0 < sc ∧ ∀ (x y : SBody ℝ) (c : SChA ℝ), x = body numR (T * T) a → y = body numR (T * T) b →
    c = chA numR (T * T) a b x y → 0 < c.c2 ∧ spot numR rel sc (kit1 numR T (T * T) x y c) (kitE1 numR x y a b) a b

/-- the result of the boxes at a kite `x3 < x2`, `pi > 0` with the relation `rel` -/
def End (rel : ℕ) (K : KT) : Prop :=
  EndR rel K ∨ (rel ∈ ({1, 2, 7, 8} : Set ℕ) ∧ 9 / 16 ≤ K.toKD.pp ∧ EndR6 rel K ∧ SpotT rel K.T K.toKD.ta K.toKD.tb)

/-- **what the boxes prove** (KMain.lean, KProved.lean) -/
def AllEnds : Prop :=
  ∀ K : KT, K.x3 < K.x2 → (K.pi < 0 → K.m * K.y2 + 2 * K.p - 2 * K.q < K.n * K.y3) ∧
    (0 < K.pi → ∀ rel ∈ ({1, 2, 3, 4, 5, 7, 8} : Set ℕ), RelP rel K → Tyr K.toKD ∧ End rel K)

end KS
