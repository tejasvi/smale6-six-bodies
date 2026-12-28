import STATEMENT6
import C133N6.StatementV1

/-! A test that must fail: with masses that may be zero the sentence is another one, and Lean refuses `rfl`.
Run it with `lake env lean must_fail/ZeroMasses.lean`; the answer has to be an error. -/

theorem wrong : (∀ m : Fin 6 → ℝ, (∀ i : Fin 6, 0 ≤ m i) → C133N6.FinitelyManyCC m) = STATEMENT6.Main6 := rfl
