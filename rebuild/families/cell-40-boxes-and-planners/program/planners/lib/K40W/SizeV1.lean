import K40W.ShapeGoodV1
import K40W.PairV1

set_option autoImplicit false

/-!
# `K40W.SizeV1` (k40Leaf1, 2026-12-23): the size test (a root letter can not be made)

* **`size_dead`**: three terms `κ i * r i` with `r i ^ 2 * X i ^ 3 = 1` can not add up to 0 if one is larger than the two others together: numbers `a, b, c` with
  `a ^ 2 ‖X1‖ ^ 3 <= ‖κ1‖ ^ 2`, `‖κ2‖ ^ 2 <= b ^ 2 ‖X2‖ ^ 3`, `‖κ3‖ ^ 2 <= c ^ 2 ‖X3‖ ^ 3`, `b + c < a`;
* `Big`: "the first is larger than the two others" as one statement; `Sized`: one of the three is the larger one; `sized_dead`;
* **`GoodS.not_sized`** (shape chart), **`Good.not_sized`** (cubic chart): no letters of a datum at such a point.
-/

namespace K40W

open K40F K40COV

/-- one term is larger than the two others together -/
def Big (κ1 κ2 κ3 X1 X2 X3 : ℂ) : Prop :=
  ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a ^ 2 * ‖X1‖ ^ 3 ≤ ‖κ1‖ ^ 2 ∧ ‖κ2‖ ^ 2 ≤ b ^ 2 * ‖X2‖ ^ 3 ∧ ‖κ3‖ ^ 2 ≤ c ^ 2 * ‖X3‖ ^ 3 ∧ b + c < a

/-- one of the three terms is larger than the two others together -/
def Sized (κ1 κ2 κ3 X1 X2 X3 : ℂ) : Prop := Big κ1 κ2 κ3 X1 X2 X3 ∨ Big κ2 κ3 κ1 X2 X3 X1 ∨ Big κ3 κ1 κ2 X3 X1 X2

theorem size_dead {κ1 κ2 κ3 X1 X2 X3 r1 r2 r3 : ℂ} (h : Big κ1 κ2 κ3 X1 X2 X3) (e1 : r1 ^ 2 * X1 ^ 3 = 1) (e2 : r2 ^ 2 * X2 ^ 3 = 1) (e3 : r3 ^ 2 * X3 ^ 3 = 1) :
    κ1 * r1 + κ2 * r2 + κ3 * r3 ≠ 0 := by
  obtain ⟨a, b, c, ha, hb, hc, h1, h2, h3, hlt⟩ := h
  have n {r X : ℂ} (e : r ^ 2 * X ^ 3 = 1) : ‖r‖ ^ 2 * ‖X‖ ^ 3 = 1 := by
    have := congrArg norm e
    rwa [norm_mul, norm_pow, norm_pow, norm_one] at this
  have p1 : a ≤ ‖κ1 * r1‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    calc a ^ 2 = a ^ 2 * ‖X1‖ ^ 3 * ‖r1‖ ^ 2 := by linear_combination (-(a ^ 2)) * n e1
      _ ≤ ‖κ1‖ ^ 2 * ‖r1‖ ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = ‖κ1 * r1‖ ^ 2 := by rw [norm_mul, mul_pow]
  have p2 {κ r X : ℂ} {b : ℝ} (hb : 0 ≤ b) (h2 : ‖κ‖ ^ 2 ≤ b ^ 2 * ‖X‖ ^ 3) (e : r ^ 2 * X ^ 3 = 1) : ‖κ * r‖ ≤ b := by
    refine le_of_sq_le_sq ?_ hb
    calc ‖κ * r‖ ^ 2 = ‖κ‖ ^ 2 * ‖r‖ ^ 2 := by rw [norm_mul, mul_pow]
      _ ≤ b ^ 2 * ‖X‖ ^ 3 * ‖r‖ ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ = b ^ 2 := by linear_combination (b ^ 2) * n e
  intro h0
  have e0 : κ1 * r1 = -(κ2 * r2 + κ3 * r3) := by linear_combination h0
  have : ‖κ1 * r1‖ ≤ b + c := by
    rw [e0, norm_neg]
    exact (norm_add_le _ _).trans (add_le_add (p2 hb h2 e2) (p2 hc h3 e3))
  linarith

theorem sized_dead {κ1 κ2 κ3 X1 X2 X3 r1 r2 r3 : ℂ} (h : Sized κ1 κ2 κ3 X1 X2 X3) (e1 : r1 ^ 2 * X1 ^ 3 = 1) (e2 : r2 ^ 2 * X2 ^ 3 = 1) (e3 : r3 ^ 2 * X3 ^ 3 = 1) :
    κ1 * r1 + κ2 * r2 + κ3 * r3 ≠ 0 := by
  rcases h with h | h | h
  · exact size_dead h e1 e2 e3
  · intro h0; exact size_dead h e2 e3 e1 (by linear_combination h0)
  · intro h0; exact size_dead h e3 e1 e2 (by linear_combination h0)

theorem cube_letter {σ X : ℂ} (h : σ ^ 2 * X = 1) : (σ ^ 3) ^ 2 * X ^ 3 = 1 := by
  calc (σ ^ 3) ^ 2 * X ^ 3 = (σ ^ 2 * X) ^ 3 := by ring
    _ = 1 := by rw [h, one_pow]

/-- **size test, shape chart** -/
theorem GoodS.not_sized {j : Fin 3} {sg : Bool} {x y : ℝ} {A2 A3 α1 α2 α3 i2 i3 iM k W σp σq σj : ℂ} {q E : ℝ} (g : GoodS j sg x y A2 A3 α1 α2 α3 i2 i3 iM k W σp σq σj q E) :
    ¬ Sized (kp j x y i2 i3) (kq j x y i2 i3) (kj j x y i2 i3 k) (kXp j sg A2 A3 α1 α2 α3 k W) (kXq j sg A2 A3 α1 α2 α3 k W) (kXj j sg A2 A3 α1 α2 α3 k W) :=
  fun h => sized_dead h (cube_letter g.dp) (cube_letter g.dq) (cube_letter g.dj) g.T

/-- **size test, cubic chart** -/
theorem Good.not_sized {c : Fin 6} {x y : ℝ} {A2 A3 w2 w3 u v α1 α2 α3 σ1 σ2 σ3 : ℂ} {f V : ℝ} (g : Good c x y A2 A3 w2 w3 u v α1 α2 α3 σ1 σ2 σ3 f V) :
    ¬ Sized ((A3 * cX3 c u v ^ 2 - A2 * cX2 c u v ^ 2) * (cX2 c u v * cX3 c u v) * α1) (A2 * (cX1 c u v ^ 2 - A3 * cX3 c u v ^ 2) * (cX3 c u v * cX1 c u v) * α2)
      (A3 * (A2 * cX2 c u v ^ 2 - cX1 c u v ^ 2) * (cX1 c u v * cX2 c u v) * α3) (cX3 c u v ^ 2 - cX2 c u v ^ 2) (cX1 c u v ^ 2 - cX3 c u v ^ 2) (cX2 c u v ^ 2 - cX1 c u v ^ 2) :=
  fun h => sized_dead h (cube_letter g.d1) (cube_letter g.d2) (cube_letter g.d3) (by
    have k := g.row
    unfold RRr at k
    linear_combination k)

end K40W
