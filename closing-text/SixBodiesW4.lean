import N6Final.MainAllMassesW4
import STATEMENT6

/-! # N6Final.SixBodiesW4: the theorem in the words of a textbook

`N6Final.MainAllMassesW4` proves `C133N6.MainTheorem6`. `STATEMENT6.lean` (folder `statement`) is written over Mathlib alone and proves that this sentence is
the textbook one. Here the two are put together: four short theorems, no hypothesis. -/

namespace N6Final.SixBodiesW4

/-- the sentence of the main theorem is the sentence of `STATEMENT6.lean` (`rfl`) -/
theorem same_text : C133N6.MainTheorem6 = STATEMENT6.Main6 := rfl

/-- **Six bodies in the plane, all positive masses.** Only finitely many central configurations have body 0 at 0 and body 1 at 1. -/
theorem six_bodies (m : Fin 6 → ℝ) (hm : ∀ i, 0 < m i) :
    {q : Fin 6 → ℂ | STATEMENT6.IsCC m q ∧ q 0 = 0 ∧ q 1 = 1}.Finite :=
  STATEMENT6.norm_form.mp (Eq.mp same_text N6Final.AllMassesW4.mainTheorem6_all_masses) m hm

/-- The classes of central configurations modulo translation, rotation and scaling (a figure and its mirror image count as two) are finitely many. -/
theorem six_bodies_classes (m : Fin 6 → ℝ) (hm : ∀ i, 0 < m i) : (STATEMENT6.Classes m).Finite :=
  STATEMENT6.classes.mp (Eq.mp same_text N6Final.AllMassesW4.mainTheorem6_all_masses) m hm

/-- **Smale's sixth problem for six bodies**, in Smale's words: the number of relative equilibria is finite. A relative equilibrium is a figure that
solves Newton's equations when it turns with a constant speed, not 0, about its centre of mass. -/
theorem six_bodies_smale (m : Fin 6 → ℝ) (hm : ∀ i, 0 < m i) :
    (Quotient.mk STATEMENT6.simSetoid ''
      {q | ∃ om : ℝ, om ≠ 0 ∧ STATEMENT6.Newton m (STATEMENT6.turn q (STATEMENT6.com m q) om)}).Finite :=
  STATEMENT6.smale.mp (Eq.mp same_text N6Final.AllMassesW4.mainTheorem6_all_masses) m hm

end N6Final.SixBodiesW4

#print axioms N6Final.SixBodiesW4.same_text
#print axioms N6Final.SixBodiesW4.six_bodies
#print axioms N6Final.SixBodiesW4.six_bodies_classes
#print axioms N6Final.SixBodiesW4.six_bodies_smale
