import PT.Ring

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.deprecated false
set_option maxHeartbeats 1000000

/-! # PT.Val (k40Tm4, 2026-12-23): packed Taylor evaluator, part 2: a set of monomials with places and classes; value of an array of coefficients; product up to dropped terms

`Ly`: a layout = digit width `W`, `L` places, kept places `K`, class `cl` of a place (weighted degree), top class `D`. `Mo y μ`: `μ s` is the value of the monomial at place `s`; the product of
two kept monomials is a kept monomial at the sum of the places, with the sum of the classes, or the sum of the classes exceeds `D`. Everything here is general in the layout. -/

namespace PT

open Finset

/-- a layout -/
structure Ly where
  /-- bits per place -/
  W : ℕ
  /-- number of places -/
  L : ℕ
  /-- top class -/
  D : ℕ
  /-- window: the bounds of a factor stay below `2^k` -/
  k : ℕ
  /-- a fresh bound stays below `2^u` -/
  u : ℕ
  /-- kept places -/
  K : ℕ → Bool
  /-- class of a place -/
  cl : ℕ → ℕ

/-- the values of the monomials at the places -/
structure Mo (y : Ly) (μ : ℕ → ℂ) : Prop where
  h0 : 0 < y.L ∧ y.K 0 = true ∧ y.cl 0 = 0 ∧ μ 0 = 1
  le : ∀ s, ‖μ s‖ ≤ 1
  cD : ∀ s < y.L, y.K s = true → y.cl s ≤ y.D
  mul : ∀ a < y.L, ∀ b < y.L, y.K a = true → y.K b = true → a + b < y.L → y.K (a + b) = true → y.cl (a + b) = y.cl a + y.cl b ∧ μ (a + b) = μ a * μ b
  drp : ∀ a < y.L, ∀ b < y.L, y.K a = true → y.K b = true → ¬(a + b < y.L ∧ y.K (a + b) = true) → y.D < y.cl a + y.cl b

/-- nothing outside the kept places -/
def Sup (y : Ly) (F : ℕ → ℂ) : Prop := ∀ s < y.L, y.K s = false → F s = 0
/-- the value of an array at the monomials -/
noncomputable def val (y : Ly) (μ F : ℕ → ℂ) : ℂ := ∑ s ∈ range y.L, F s * (if y.K s then μ s else 0)
/-- sum of the moduli of the coefficients of class `d` -/
noncomputable def cn (y : Ly) (F : ℕ → ℂ) (d : ℕ) : ℝ := ∑ s ∈ range y.L, if y.K s = true ∧ y.cl s = d then ‖F s‖ else 0
/-- the dropped terms of a product, by classes -/
noncomputable def dr (y : Ly) (u v : ℕ → ℝ) : ℝ := ∑ i ∈ range (y.D + 1), ∑ j ∈ range (y.D + 1), if y.D < i + j then u i * v j else 0

theorem cn_nonneg (y : Ly) (F : ℕ → ℂ) (d : ℕ) : 0 ≤ cn y F d := sum_nonneg fun _ _ => by split_ifs <;> positivity

/-- sums over pairs of kept places, collected by classes -/
theorem cls_sum {y : Ly} {μ : ℕ → ℂ} (h : Mo y μ) (F G : ℕ → ℂ) (ψ : ℕ → ℕ → ℝ) :
    ∑ a ∈ range y.L, ∑ b ∈ range y.L, (if y.K a = true ∧ y.K b = true then ψ (y.cl a) (y.cl b) * (‖F a‖ * ‖G b‖) else 0) =
      ∑ i ∈ range (y.D + 1), ∑ j ∈ range (y.D + 1), ψ i j * (cn y F i * cn y G j) := by
  have key : ∀ i j, ψ i j * (cn y F i * cn y G j) = ∑ a ∈ range y.L, ∑ b ∈ range y.L, ψ i j * ((if y.K a = true ∧ y.cl a = i then ‖F a‖ else 0) * (if y.K b = true ∧ y.cl b = j then ‖G b‖ else 0)) := fun i j => by
    unfold cn; rw [sum_mul_sum, mul_sum]; exact sum_congr rfl fun a _ => by rw [mul_sum]
  simp_rw [key]
  have c1 : ∀ i, ∑ j ∈ range (y.D + 1), ∑ a ∈ range y.L, ∑ b ∈ range y.L, ψ i j * ((if y.K a = true ∧ y.cl a = i then ‖F a‖ else 0) * (if y.K b = true ∧ y.cl b = j then ‖G b‖ else 0)) =
      ∑ a ∈ range y.L, ∑ b ∈ range y.L, ∑ j ∈ range (y.D + 1), ψ i j * ((if y.K a = true ∧ y.cl a = i then ‖F a‖ else 0) * (if y.K b = true ∧ y.cl b = j then ‖G b‖ else 0)) := fun i => by
    rw [sum_comm]; exact sum_congr rfl fun a _ => sum_comm
  simp_rw [c1]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  have ha' := mem_range.mp ha
  have hb' := mem_range.mp hb
  by_cases hK : y.K a = true ∧ y.K b = true
  · rw [if_pos hK, sum_eq_single_of_mem (y.cl a) (mem_range.mpr (Nat.lt_succ_of_le (h.cD a ha' hK.1))), sum_eq_single_of_mem (y.cl b) (mem_range.mpr (Nat.lt_succ_of_le (h.cD b hb' hK.2)))]
    · rw [if_pos ⟨hK.1, rfl⟩, if_pos ⟨hK.2, rfl⟩]
    · intro j _ hj; rw [if_neg (c := y.K b = true ∧ y.cl b = j) (fun e => hj e.2.symm)]; ring
    · intro i _ hi; exact sum_eq_zero fun j _ => by rw [if_neg (c := y.K a = true ∧ y.cl a = i) (fun e => hi e.2.symm)]; ring
  · rw [if_neg hK]
    refine (sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_).symm
    by_cases h1 : y.K a = true
    · have h2 : ¬y.K b = true := fun e => hK ⟨h1, e⟩
      rw [if_neg (c := y.K b = true ∧ y.cl b = j) (fun e => h2 e.1)]; ring
    · rw [if_neg (c := y.K a = true ∧ y.cl a = i) (fun e => h1 e.1)]; ring

/-- moduli of a product array, weighted sums -/
theorem conv_abs (n : ℕ) (F G : ℕ → ℂ) (φ : ℕ → ℝ) (hφ : ∀ s, 0 ≤ φ s) : ∑ s ∈ range n, ‖conv n F G s‖ * φ s ≤ ∑ i ∈ range n, ∑ j ∈ range n, if i + j < n then ‖F i‖ * ‖G j‖ * φ (i + j) else 0 := by
  rw [← conv_sum n (fun s => ‖F s‖) (fun s => ‖G s‖) φ]
  refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_right ?_ (hφ s)
  unfold conv
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  unfold sh
  split_ifs <;> simp

/-- a term with a factor outside the kept places vanishes -/
theorem sup_mul {y : Ly} {F G : ℕ → ℂ} (hF : Sup y F) (hG : Sup y G) {a b : ℕ} (ha : a < y.L) (hb : b < y.L) (h : ¬(y.K a = true ∧ y.K b = true)) : ‖F a‖ * ‖G b‖ = 0 := by
  by_cases h1 : y.K a = true
  · have h2 : y.K b = false := by cases hb' : y.K b with
      | false => rfl
      | true => exact absurd ⟨h1, hb'⟩ h
    rw [hG b hb h2]; simp
  · rw [hF a ha (by simpa using h1)]; simp

/-- the dropped terms -/
theorem drop_sum {y : Ly} {μ : ℕ → ℂ} (h : Mo y μ) (F G : ℕ → ℂ) :
    ∑ a ∈ range y.L, ∑ b ∈ range y.L, (if y.K a = true ∧ y.K b = true then (if y.D < y.cl a + y.cl b then 1 else 0) * (‖F a‖ * ‖G b‖) else 0) = dr y (cn y F) (cn y G) := by
  rw [cls_sum h F G (fun i j => if y.D < i + j then 1 else 0)]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split_ifs <;> ring

/-- **the value of a product**: the product array has the product of the values up to the dropped terms -/
theorem val_mul {y : Ly} {μ : ℕ → ℂ} (h : Mo y μ) {F G : ℕ → ℂ} (hF : Sup y F) (hG : Sup y G) : ‖val y μ F * val y μ G - val y μ (conv y.L F G)‖ ≤ dr y (cn y F) (cn y G) := by
  rw [← drop_sum h F G]
  have e1 : val y μ (conv y.L F G) = ∑ a ∈ range y.L, ∑ b ∈ range y.L, if a + b < y.L then F a * G b * (if y.K (a + b) then μ (a + b) else 0) else 0 := conv_sum y.L F G _
  have e2 : val y μ F * val y μ G = ∑ a ∈ range y.L, ∑ b ∈ range y.L, F a * (if y.K a then μ a else 0) * (G b * (if y.K b then μ b else 0)) := by unfold val; rw [sum_mul_sum]
  rw [e1, e2, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a ha => (norm_sum_le _ _).trans (sum_le_sum fun b hb => ?_))
  have ha' := mem_range.mp ha
  have hb' := mem_range.mp hb
  by_cases hK : y.K a = true ∧ y.K b = true
  · rw [if_pos hK, if_pos hK.1, if_pos hK.2]
    by_cases hk : a + b < y.L ∧ y.K (a + b) = true
    · obtain ⟨-, m⟩ := h.mul a ha' b hb' hK.1 hK.2 hk.1 hk.2
      rw [if_pos hk.1, if_pos hk.2, m, show F a * μ a * (G b * μ b) - F a * G b * (μ a * μ b) = 0 by ring, norm_zero]
      split_ifs <;> positivity
    · rw [if_pos (h.drp a ha' b hb' hK.1 hK.2 hk), one_mul]
      have z : (if a + b < y.L then F a * G b * (if y.K (a + b) then μ (a + b) else 0) else 0) = 0 := by
        by_cases h1 : a + b < y.L
        · rw [if_pos h1, if_neg (fun e => hk ⟨h1, e⟩), mul_zero]
        · rw [if_neg h1]
      rw [z, sub_zero, norm_mul, norm_mul, norm_mul]
      exact mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) (h.le a)) (mul_le_of_le_one_right (norm_nonneg _) (h.le b)) (by positivity) (norm_nonneg _)
  · rw [if_neg hK]
    have z := sup_mul hF hG ha' hb' hK
    have z' : F a * G b = 0 := by rw [← norm_eq_zero, norm_mul]; exact z
    rw [show F a * (if y.K a then μ a else 0) * (G b * (if y.K b then μ b else 0)) = F a * G b * ((if y.K a then μ a else 0) * (if y.K b then μ b else 0)) by ring, z']
    simp

/-- the class sums of a product -/
theorem cn_conv {y : Ly} {μ : ℕ → ℂ} (h : Mo y μ) {F G : ℕ → ℂ} (hF : Sup y F) (hG : Sup y G) (d : ℕ) :
    cn y (conv y.L F G) d ≤ ∑ i ∈ range (y.D + 1), ∑ j ∈ range (y.D + 1), if i + j = d then cn y F i * cn y G j else 0 := by
  have e0 : cn y (conv y.L F G) d = ∑ s ∈ range y.L, ‖conv y.L F G s‖ * (if y.K s = true ∧ y.cl s = d then 1 else 0) := sum_congr rfl fun s _ => by split_ifs <;> ring
  rw [e0]
  refine (conv_abs y.L F G _ (fun s => by split_ifs <;> norm_num)).trans ?_
  have e1 : ∑ i ∈ range (y.D + 1), ∑ j ∈ range (y.D + 1), (if i + j = d then cn y F i * cn y G j else 0) = ∑ i ∈ range (y.D + 1), ∑ j ∈ range (y.D + 1), (if i + j = d then 1 else 0) * (cn y F i * cn y G j) :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split_ifs <;> ring
  rw [e1, ← cls_sum h F G (fun i j => if i + j = d then 1 else 0)]
  refine sum_le_sum fun a ha => sum_le_sum fun b hb => ?_
  have ha' := mem_range.mp ha
  have hb' := mem_range.mp hb
  by_cases hK : y.K a = true ∧ y.K b = true
  · rw [if_pos hK]
    by_cases h1 : a + b < y.L
    · rw [if_pos h1]
      by_cases h2 : y.K (a + b) = true ∧ y.cl (a + b) = d
      · have m := (h.mul a ha' b hb' hK.1 hK.2 h1 h2.1).1
        rw [if_pos h2, if_pos (by rw [← m]; exact h2.2)]; linarith
      · rw [if_neg h2, mul_zero]; split_ifs <;> positivity
    · rw [if_neg h1]; split_ifs <;> positivity
  · rw [if_neg hK, sup_mul hF hG ha' hb' hK]; split_ifs <;> simp

/-- the digits of a product outside the kept places -/
theorem gar_conv {y : Ly} {μ : ℕ → ℂ} (h : Mo y μ) {F G : ℕ → ℂ} (hF : Sup y F) (hG : Sup y G) {s : ℕ} (hs : s < y.L) (hk : y.K s = false) : ‖conv y.L F G s‖ ≤ dr y (cn y F) (cn y G) := by
  rw [← drop_sum h F G]
  have e0 : ‖conv y.L F G s‖ = ∑ t ∈ range y.L, ‖conv y.L F G t‖ * (if t = s then 1 else 0) := by
    rw [sum_eq_single_of_mem s (mem_range.mpr hs) (fun t _ ht => by rw [if_neg ht, mul_zero]), if_pos rfl, mul_one]
  rw [e0]
  refine (conv_abs y.L F G _ (fun s => by split_ifs <;> norm_num)).trans ?_
  refine sum_le_sum fun a ha => sum_le_sum fun b hb => ?_
  have ha' := mem_range.mp ha
  have hb' := mem_range.mp hb
  by_cases hK : y.K a = true ∧ y.K b = true
  · rw [if_pos hK]
    by_cases h1 : a + b < y.L
    · rw [if_pos h1]
      by_cases h2 : a + b = s
      · rw [if_pos h2, if_pos (h.drp a ha' b hb' hK.1 hK.2 (fun e => by rw [h2, hk] at e; exact Bool.false_ne_true e.2))]; linarith
      · rw [if_neg h2, mul_zero]; split_ifs <;> positivity
    · rw [if_neg h1]; split_ifs <;> positivity
  · rw [if_neg hK, sup_mul hF hG ha' hb' hK]; split_ifs <;> simp

/-- the value is at most the sum of all moduli -/
theorem val_le {y : Ly} {μ : ℕ → ℂ} (h : Mo y μ) (F : ℕ → ℂ) : ‖val y μ F‖ ≤ ∑ i ∈ range (y.D + 1), cn y F i := by
  have e : ∑ i ∈ range (y.D + 1), cn y F i = ∑ s ∈ range y.L, if y.K s = true then ‖F s‖ else 0 := by
    unfold cn
    rw [sum_comm]
    refine sum_congr rfl fun s hs => ?_
    by_cases hK : y.K s = true
    · rw [if_pos hK, sum_eq_single_of_mem (y.cl s) (mem_range.mpr (Nat.lt_succ_of_le (h.cD s (mem_range.mp hs) hK))) (fun i _ hi => by rw [if_neg (fun e => hi e.2.symm)]), if_pos ⟨hK, rfl⟩]
    · rw [if_neg hK]; exact sum_eq_zero fun i _ => by rw [if_neg (fun e => hK e.1)]
  rw [e]
  unfold val
  refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_)
  split_ifs
  · rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (h.le s)
  · simp

/-- a kept digit is at most its class sum -/
theorem le_cn {y : Ly} (F : ℕ → ℂ) {s : ℕ} (hs : s < y.L) (hK : y.K s = true) : ‖F s‖ ≤ cn y F (y.cl s) := by
  have : ‖F s‖ = if y.K s = true ∧ y.cl s = y.cl s then ‖F s‖ else 0 := by rw [if_pos ⟨hK, rfl⟩]
  rw [this]
  exact single_le_sum (f := fun t => if y.K t = true ∧ y.cl t = y.cl s then ‖F t‖ else 0) (fun t _ => by split_ifs <;> positivity) (mem_range.mpr hs)

/-! ## complex arrays out of two integer arrays -/

/-- the complex array `f + i g` -/
noncomputable def cx (f g : ℕ → ℤ) (s : ℕ) : ℂ := (f s : ℂ) + (g s : ℂ) * Complex.I

theorem cx_conv (n : ℕ) (f g f' g' : ℕ → ℤ) (s : ℕ) : conv n (cx f g) (cx f' g') s = cx (fun s => conv n f f' s - conv n g g' s) (fun s => conv n f g' s + conv n g f' s) s := by
  unfold conv cx
  push_cast
  rw [← sum_sub_distrib, ← sum_add_distrib, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold sh
  split_ifs with h
  · push_cast
    linear_combination ((g i : ℂ) * (g' (s - i) : ℂ)) * Complex.I_sq
  · simp

theorem cx_re (f g : ℕ → ℤ) (s : ℕ) : (cx f g s).re = f s := by simp [cx]
theorem cx_im (f g : ℕ → ℤ) (s : ℕ) : (cx f g s).im = g s := by simp [cx]
theorem abs_re_cx (f g : ℕ → ℤ) (s : ℕ) : |(f s : ℝ)| ≤ ‖cx f g s‖ := by rw [← cx_re f g s]; exact Complex.abs_re_le_norm _
theorem abs_im_cx (f g : ℕ → ℤ) (s : ℕ) : |(g s : ℝ)| ≤ ‖cx f g s‖ := by rw [← cx_im f g s]; exact Complex.abs_im_le_norm _

end PT
#print axioms PT.val_mul
#print axioms PT.cn_conv
#print axioms PT.gar_conv
#print axioms PT.cx_conv
