import STATEMENT6
import C133N6.StatementV1

/-! # SameText: the sentence of the main theorem, `C133N6.MainTheorem6`, is the sentence `STATEMENT6.Main6`, which is written over Mathlib alone.
Lean itself says so (`rfl`). -/

theorem same_text : C133N6.MainTheorem6 = STATEMENT6.Main6 := rfl

/-- so the main theorem says exactly: for all positive masses the set of central configurations with body 0 at 0 and body 1 at 1 is finite -/
theorem mainTheorem6_iff_normed : C133N6.MainTheorem6 ↔
    ∀ m : Fin 6 → ℝ, (∀ i, 0 < m i) → {q : Fin 6 → ℂ | STATEMENT6.IsCC m q ∧ q 0 = 0 ∧ q 1 = 1}.Finite := STATEMENT6.norm_form

/-- and exactly Smale's sentence for six bodies: the number of classes of relative equilibria is finite -/
theorem mainTheorem6_iff_smale : C133N6.MainTheorem6 ↔
    ∀ m : Fin 6 → ℝ, (∀ i, 0 < m i) →
      (Quotient.mk STATEMENT6.simSetoid ''
        {q | ∃ om : ℝ, om ≠ 0 ∧ STATEMENT6.Newton m (STATEMENT6.turn q (STATEMENT6.com m q) om)}).Finite := STATEMENT6.smale

#print axioms same_text
#print axioms mainTheorem6_iff_normed
#print axioms mainTheorem6_iff_smale
