import Mathlib

set_option autoImplicit false
set_option linter.unusedVariables false

/-! # PartA1 (INPUT 32, part A): the definitions of the full proof, copied into the namespace `P32A`, and the facts of step 0

`MinkChainData`, `mBarA`, `T1Poly`, `epsMT_pmmppp`: same text as in C127AsmMinkBase_race31a_v1, C127AsmMinkT1_race31a_v1,
C127AsmMinkSgn_race31a_v2.  `Del k = (-1)^k det (1, A_j, B_j)_{j ≠ k}`, written out (`Del 0 + Del 1 + Del 2 + Del 3 = 0`).
`al k = -Del k / Del 1`: barycentric weights of body 1 (`bary`), the mass ratios (`mass_ratio`), all in the original
variables. -/

namespace P32A

/-- `det (i, j, k)` of the points `(A, B)`. -/
def det3 (A B : Fin 4 → ℝ) (i j k : Fin 4) : ℝ := (A j - A i) * (B k - B i) - (A k - A i) * (B j - B i)

/-- `Del k = (-1)^k det (1, A_j, B_j)_{j ≠ k}`. -/
def Del (A B : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![det3 A B 1 2 3, -det3 A B 0 2 3, det3 A B 0 1 3, -det3 A B 0 1 2]

/-- The real Minkowski K4 core in chain labels. -/
def MinkChainData (eps : Fin 4 → Fin 4 → ℝ) (A B m : Fin 4 → ℝ) (P : Fin 4 → Fin 4 → ℝ) (lam c0 : ℝ) : Prop :=
  A 0 < A 1 ∧ A 1 < A 2 ∧ A 2 < A 3 ∧ (∀ k, 0 < m k) ∧ 0 < c0 ∧ (∀ k l, P k l = P l k) ∧
    (∀ k l, k ≠ l → P k l ^ 2 * ((A k - A l) * (B k - B l)) = c0) ∧ (∀ k l, k ≠ l → 0 < eps k l * P k l) ∧
    (∀ k, m 0 * (P k 0 ^ 3 - lam) * (A k - A 0) + m 1 * (P k 1 ^ 3 - lam) * (A k - A 1) +
      m 2 * (P k 2 ^ 3 - lam) * (A k - A 2) + m 3 * (P k 3 ^ 3 - lam) * (A k - A 3) = 0) ∧
    (∀ k, m 0 * (P k 0 ^ 3 - lam) * (B k - B 0) + m 1 * (P k 1 ^ 3 - lam) * (B k - B 1) +
      m 2 * (P k 2 ^ 3 - lam) * (B k - B 2) + m 3 * (P k 3 ^ 3 - lam) * (B k - B 3) = 0) ∧
    (∃ k, Del A B k ≠ 0)

/-- Centre of mass of the `A` coordinates. -/
noncomputable def mBarA (m A : Fin 4 → ℝ) : ℝ :=
  (m 0 * A 0 + m 1 * A 1 + m 2 * A 2 + m 3 * A 3) / (m 0 + m 1 + m 2 + m 3)

/-- (G1): the T1 polygon inequalities in the Z-coordinates. -/
def T1Poly (m A : Fin 4 → ℝ) : Prop :=
  m 0 / Real.sqrt |A 0 - mBarA m A| ≤ m 1 / Real.sqrt |A 1 - mBarA m A| + m 2 / Real.sqrt |A 2 - mBarA m A| +
      m 3 / Real.sqrt |A 3 - mBarA m A| ∧
    m 1 / Real.sqrt |A 1 - mBarA m A| ≤ m 0 / Real.sqrt |A 0 - mBarA m A| + m 2 / Real.sqrt |A 2 - mBarA m A| +
      m 3 / Real.sqrt |A 3 - mBarA m A| ∧
    m 2 / Real.sqrt |A 2 - mBarA m A| ≤ m 0 / Real.sqrt |A 0 - mBarA m A| + m 1 / Real.sqrt |A 1 - mBarA m A| +
      m 3 / Real.sqrt |A 3 - mBarA m A| ∧
    m 3 / Real.sqrt |A 3 - mBarA m A| ≤ m 0 / Real.sqrt |A 0 - mBarA m A| + m 1 / Real.sqrt |A 1 - mBarA m A| +
      m 2 / Real.sqrt |A 2 - mBarA m A|

/-- Chain pattern `+--+++` (pairs 12, 34, 13, 24, 14, 23). -/
def epsMT_pmmppp : Fin 4 → Fin 4 → ℝ := ![![0, 1, -1, 1], ![1, 0, 1, 1], ![-1, 1, 0, -1], ![1, 1, -1, 0]]

theorem Del0 (A B : Fin 4 → ℝ) : Del A B 0 = (A 2 - A 1) * (B 3 - B 1) - (A 3 - A 1) * (B 2 - B 1) := rfl
theorem Del1 (A B : Fin 4 → ℝ) : Del A B 1 = -((A 2 - A 0) * (B 3 - B 0) - (A 3 - A 0) * (B 2 - B 0)) := rfl
theorem Del2 (A B : Fin 4 → ℝ) : Del A B 2 = (A 1 - A 0) * (B 3 - B 0) - (A 3 - A 0) * (B 1 - B 0) := rfl
theorem Del3 (A B : Fin 4 → ℝ) : Del A B 3 = -((A 1 - A 0) * (B 2 - B 0) - (A 2 - A 0) * (B 1 - B 0)) := rfl

theorem Del_sum (A B : Fin 4 → ℝ) : Del A B 0 + Del A B 1 + Del A B 2 + Del A B 3 = 0 := by
  rw [Del0, Del1, Del2, Del3]; ring

/-- barycentric weights of body 1 in the triangle 0, 2, 3 -/
noncomputable def al (A B : Fin 4 → ℝ) (k : Fin 4) : ℝ := -(Del A B k) / Del A B 1

/-- The area type `(+, -, +, +)` up to a common sign. -/
def AreaType (A B : Fin 4 → ℝ) : Prop :=
  ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ 0 < e * Del A B 0 ∧ 0 < -(e * Del A B 1) ∧ 0 < e * Del A B 2 ∧ 0 < e * Del A B 3

theorem Del1_ne {A B : Fin 4 → ℝ} (h : AreaType A B) : Del A B 1 ≠ 0 := by
  obtain ⟨e, -, -, h1, -⟩ := h
  intro h0
  rw [h0] at h1
  simp at h1

/-- a common sign: `Del k` and `Del 1` have opposite signs for `k = 0, 2, 3`. -/
theorem al_pos {A B : Fin 4 → ℝ} (h : AreaType A B) : 0 < al A B 0 ∧ 0 < al A B 2 ∧ 0 < al A B 3 := by
  obtain ⟨e, he, h0, h1, h2, h3⟩ := h
  have key : ∀ x y : ℝ, 0 < e * x → 0 < -(e * y) → 0 < -x / y := by
    intro x y hx hy
    rcases he with rfl | rfl
    · have hy' : y < 0 := by linarith
      exact div_pos_of_neg_of_neg (by linarith) hy'
    · exact div_pos (by linarith) (by linarith)
  exact ⟨key _ _ h0 h1, key _ _ h2 h1, key _ _ h3 h1⟩

/-- **Step 0, barycentric weights**: positive, sum 1, and body 1 is their mean, in `A` and in `B`. -/
theorem bary {A B : Fin 4 → ℝ} (h : AreaType A B) :
    0 < al A B 0 ∧ 0 < al A B 2 ∧ 0 < al A B 3 ∧ al A B 0 + al A B 2 + al A B 3 = 1 ∧
      al A B 0 * (A 1 - A 0) = al A B 2 * (A 2 - A 1) + al A B 3 * (A 3 - A 1) ∧
      al A B 0 * (B 1 - B 0) = al A B 2 * (B 2 - B 1) + al A B 3 * (B 3 - B 1) := by
  obtain ⟨h0, h2, h3⟩ := al_pos h
  have hD := Del1_ne h
  refine ⟨h0, h2, h3, ?_, ?_, ?_⟩
  · unfold al
    have := Del_sum A B
    field_simp
    linarith
  · unfold al
    field_simp
    rw [Del0, Del2, Del3]; ring
  · unfold al
    field_simp
    rw [Del0, Del2, Del3]; ring

/-- the six signs of the pattern `+--+++` -/
theorem eps_signs {P : Fin 4 → Fin 4 → ℝ} (h : ∀ k l, k ≠ l → 0 < epsMT_pmmppp k l * P k l) :
    0 < P 0 1 ∧ P 0 2 < 0 ∧ 0 < P 0 3 ∧ 0 < P 1 2 ∧ 0 < P 1 3 ∧ P 2 3 < 0 := by
  have h01 := h 0 1 (by decide)
  have h02 := h 0 2 (by decide)
  have h03 := h 0 3 (by decide)
  have h12 := h 1 2 (by decide)
  have h13 := h 1 3 (by decide)
  have h23 := h 2 3 (by decide)
  simp only [epsMT_pmmppp, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one] at h01 h02 h03 h12 h13 h23
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- **Step 0, mass ratios** from Dziobek's relation, division-free: with `S k l = P k l ^ 3 - lam`,
`m1 al0 S12 = -m0 S02`, `m1 al0 S13 = -m0 S03`, `m2 al0 S12 = m0 al2 S01`, `m3 al0 S13 = m0 al3 S01`,
`m2 al0 S23 = m0 al2 S03`, `m3 al0 S23 = m0 al3 S02`. -/
theorem mass_ratio {A B m : Fin 4 → ℝ} {P : Fin 4 → Fin 4 → ℝ} {lam sig : ℝ} (hm : ∀ k, 0 < m k) (h : AreaType A B)
    (hDz : ∀ k l, k ≠ l → m k * m l * (P k l ^ 3 - lam) = sig * Del A B k * Del A B l) :
    m 1 * al A B 0 * (P 1 2 ^ 3 - lam) = m 0 * (lam - P 0 2 ^ 3) ∧
      m 1 * al A B 0 * (P 1 3 ^ 3 - lam) = m 0 * (lam - P 0 3 ^ 3) ∧
      m 2 * al A B 0 * (P 1 2 ^ 3 - lam) = m 0 * al A B 2 * (P 0 1 ^ 3 - lam) ∧
      m 3 * al A B 0 * (P 1 3 ^ 3 - lam) = m 0 * al A B 3 * (P 0 1 ^ 3 - lam) ∧
      m 2 * al A B 0 * (lam - P 2 3 ^ 3) = m 0 * al A B 2 * (lam - P 0 3 ^ 3) ∧
      m 3 * al A B 0 * (lam - P 2 3 ^ 3) = m 0 * al A B 3 * (lam - P 0 2 ^ 3) := by
  have hD := Del1_ne h
  have h01 := hDz 0 1 (by decide)
  have h02 := hDz 0 2 (by decide)
  have h03 := hDz 0 3 (by decide)
  have h12 := hDz 1 2 (by decide)
  have h13 := hDz 1 3 (by decide)
  have h23 := hDz 2 3 (by decide)
  have m0 := (hm 0).ne'
  have m1 := (hm 1).ne'
  have m2 := (hm 2).ne'
  have m3 := (hm 3).ne'
  have ha : ∀ k, al A B k * Del A B 1 = -Del A B k := fun k => div_mul_cancel₀ _ hD
  have ha0 := ha 0
  have ha2 := ha 2
  have ha3 := ha 3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply mul_left_cancel₀ (mul_ne_zero m2 hD)
    linear_combination (al A B 0 * Del A B 1) * h12 + Del A B 1 * h02 + sig * Del A B 1 * Del A B 2 * ha0
  · apply mul_left_cancel₀ (mul_ne_zero m3 hD)
    linear_combination (al A B 0 * Del A B 1) * h13 + Del A B 1 * h03 + sig * Del A B 1 * Del A B 3 * ha0
  · apply mul_left_cancel₀ (mul_ne_zero m1 hD)
    linear_combination (al A B 0 * Del A B 1) * h12 - (al A B 2 * Del A B 1) * h01 +
      sig * Del A B 1 * Del A B 2 * ha0 - sig * Del A B 0 * Del A B 1 * ha2
  · apply mul_left_cancel₀ (mul_ne_zero m1 hD)
    linear_combination (al A B 0 * Del A B 1) * h13 - (al A B 3 * Del A B 1) * h01 +
      sig * Del A B 1 * Del A B 3 * ha0 - sig * Del A B 0 * Del A B 1 * ha3
  · apply mul_left_cancel₀ (mul_ne_zero m3 hD)
    linear_combination (-(al A B 0 * Del A B 1)) * h23 + (al A B 2 * Del A B 1) * h03 -
      sig * Del A B 2 * Del A B 3 * ha0 + sig * Del A B 0 * Del A B 3 * ha2
  · apply mul_left_cancel₀ (mul_ne_zero m2 hD)
    linear_combination (-(al A B 0 * Del A B 1)) * h23 + (al A B 3 * Del A B 1) * h02 -
      sig * Del A B 2 * Del A B 3 * ha0 + sig * Del A B 0 * Del A B 2 * ha3

end P32A

#print axioms P32A.bary
#print axioms P32A.mass_ratio
