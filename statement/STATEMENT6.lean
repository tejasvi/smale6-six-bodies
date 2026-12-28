import Mathlib

/-!
# What the sentence of the main theorem says

`Main6` is the sentence `C133N6.MainTheorem6` of the main theorem with every definition written out
(`SameText.lean`: Lean says so by `rfl`). This file does NOT prove `Main6`. It proves that `Main6` is the textbook sentence:

| theorem | in words |
|---|---|
| `forced` | in the sentence `lam` can only be positive and `c` can only be the centre of mass |
| `inner` | for positive masses the condition inside the sentence is `IsCC`, the textbook definition of a central configuration |
| `norm_form` | `Main6` says: for all positive masses only finitely many central configurations have body 0 at 0 and body 1 at 1 |
| `classes` | `Main6` says: for all positive masses there are only finitely many classes of central configurations modulo translation, rotation and scaling |
| `classes_mirror` | the same modulo translation, rotation, scaling and reflection |
| `rot`, `rot_any` | central configurations are the figures that solve Newton's equations when they turn with constant speed: the relative equilibria |
| `smale` | `Main6` says: for all positive masses the number of classes of relative equilibria is finite (Smale's words) |
| `hexagon`, `not_empty` | the premise is not empty: six equal masses in a regular hexagon |

Mathlib only, no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

open Finset
open scoped ComplexConjugate

namespace STATEMENT6

/-- The sentence of the main theorem, written out over Mathlib alone. -/
def Main6 : Prop :=
  ∀ m : Fin 6 → ℝ, (∀ i : Fin 6, 0 < m i) →
    ∃ F : Finset (Fin 6 → ℂ), ∀ q : Fin 6 → ℂ,
      ((∀ i j : Fin 6, i ≠ j → q i ≠ q j) ∧
        ∃ (lam : ℝ) (c : ℂ), ∀ i : Fin 6,
          ((lam * m i : ℝ) : ℂ) * (q i - c) =
            ∑ j ∈ Finset.univ.erase i, ((m i * m j / ‖q i - q j‖ ^ 3 : ℝ) : ℂ) * (q i - q j)) →
      ∃ q' ∈ F, ∃ a b : ℂ, a ≠ 0 ∧
        ((∀ i : Fin 6, q i = a * q' i + b) ∨
         (∀ i : Fin 6, q i = a * (starRingEnd ℂ) (q' i) + b))

/-! ## The textbook words -/

/-- Centre of mass. -/
noncomputable def com (m : Fin 6 → ℝ) (q : Fin 6 → ℂ) : ℂ :=
  (∑ i, (m i : ℂ) * q i) / ∑ i, (m i : ℂ)

/-- Newton's acceleration of body `i` by the five others (gravitational constant 1). -/
noncomputable def acc (m : Fin 6 → ℝ) (q : Fin 6 → ℂ) (i : Fin 6) : ℂ :=
  ∑ j ∈ univ.erase i, ((m j / ‖q j - q i‖ ^ 3 : ℝ) : ℂ) * (q j - q i)

/-- Central configuration: six different points, every acceleration points to the centre of mass
and is the same positive multiple of the distance from it. -/
def IsCC (m : Fin 6 → ℝ) (q : Fin 6 → ℂ) : Prop :=
  (∀ i j : Fin 6, i ≠ j → q i ≠ q j) ∧
    ∃ la : ℝ, 0 < la ∧ ∀ i, acc m q i = -(la : ℂ) * (q i - com m q)

variable {m : Fin 6 → ℝ} {q p r : Fin 6 → ℂ}

/-! ## 1. The inner condition of the sentence is the textbook condition -/

/-- One term of the sum of the sentence. -/
noncomputable def G (m : Fin 6 → ℝ) (q : Fin 6 → ℂ) (i j : Fin 6) : ℂ :=
  ((m i * m j / ‖q i - q j‖ ^ 3 : ℝ) : ℂ) * (q i - q j)

lemma G_self (i : Fin 6) : G m q i i = 0 := by simp [G]

lemma G_anti (i j : Fin 6) : G m q j i = -G m q i j := by
  unfold G
  rw [norm_sub_rev (q j) (q i), mul_comm (m j) (m i)]
  ring

lemma sum_erase_G (i : Fin 6) : ∑ j ∈ univ.erase i, G m q i j = ∑ j, G m q i j :=
  Finset.sum_erase _ (G_self i)

/-- Action and reaction: all forces add up to 0. -/
lemma sum_G : ∑ i, ∑ j, G m q i j = 0 := by
  have h : ∑ i, ∑ j, G m q i j = -∑ i, ∑ j, G m q i j := calc
    ∑ i, ∑ j, G m q i j = ∑ i, ∑ j, G m q j i := Finset.sum_comm
    _ = ∑ i, ∑ j, -G m q i j := sum_congr rfl fun i _ => sum_congr rfl fun j _ => G_anti i j
    _ = -∑ i, ∑ j, G m q i j := by simp only [Finset.sum_neg_distrib]
  linear_combination (1 / 2 : ℂ) * h

/-- The moment of the forces about any point `c` is the potential energy. -/
lemma virial (c : ℂ) : 2 * ∑ i, (∑ j, G m q i j) * conj (q i - c) =
    ((∑ i, ∑ j, m i * m j / ‖q i - q j‖ ^ 3 * ‖q i - q j‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : ∑ i, (∑ j, G m q i j) * conj (q i - c) = ∑ i, ∑ j, G m q i j * conj (q i - c) :=
    sum_congr rfl fun i _ => Finset.sum_mul _ _ _
  have h2 : ∑ i, ∑ j, G m q i j * conj (q i - c) = ∑ i, ∑ j, -(G m q i j * conj (q j - c)) := calc
    ∑ i, ∑ j, G m q i j * conj (q i - c) = ∑ i, ∑ j, G m q j i * conj (q j - c) := Finset.sum_comm
    _ = _ := sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [G_anti i j]; ring
  have h3 : ∑ i, ∑ j, (G m q i j * conj (q i - c) + -(G m q i j * conj (q j - c))) =
      ((∑ i, ∑ j, m i * m j / ‖q i - q j‖ ^ 3 * ‖q i - q j‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have e : (q i - q j) * conj (q i - q j) = ((‖q i - q j‖ : ℝ) : ℂ) ^ 2 := Complex.mul_conj' _
    unfold G
    push_cast
    rw [← e]
    simp only [map_sub]
    ring
  simp only [Finset.sum_add_distrib] at h3
  rw [h1]
  linear_combination h3 + h2

lemma U_pos (hm : ∀ i, 0 < m i) (hd : ∀ i j : Fin 6, i ≠ j → q i ≠ q j) :
    0 < ∑ i, ∑ j, m i * m j / ‖q i - q j‖ ^ 3 * ‖q i - q j‖ ^ 2 := by
  have t : ∀ i j, 0 ≤ m i * m j / ‖q i - q j‖ ^ 3 * ‖q i - q j‖ ^ 2 := fun i j => by
    have := hm i
    have := hm j
    positivity
  have n : 0 < ‖q 0 - q 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hd 0 1 (by decide)))
  have h0 := hm 0
  have h1 := hm 1
  refine Finset.sum_pos' (fun i _ => sum_nonneg fun j _ => t i j) ⟨0, mem_univ _, ?_⟩
  exact Finset.sum_pos' (fun j _ => t 0 j) ⟨1, mem_univ _, by positivity⟩

lemma mass_ne (hm : ∀ i, 0 < m i) : (∑ i, (m i : ℂ)) ≠ 0 := by
  have h : 0 < ∑ i, m i := Finset.sum_pos (fun i _ => hm i) ⟨0, mem_univ _⟩
  exact_mod_cast h.ne'

/-- **In the sentence nothing is free:** `lam` is positive and `c` is the centre of mass. -/
theorem forced (hm : ∀ i, 0 < m i) (hd : ∀ i j : Fin 6, i ≠ j → q i ≠ q j) {lam : ℝ} {c : ℂ}
    (h : ∀ i : Fin 6, ((lam * m i : ℝ) : ℂ) * (q i - c) =
      ∑ j ∈ Finset.univ.erase i, ((m i * m j / ‖q i - q j‖ ^ 3 : ℝ) : ℂ) * (q i - q j)) :
    0 < lam ∧ c = com m q := by
  have h' : ∀ i, ((lam * m i : ℝ) : ℂ) * (q i - c) = ∑ j, G m q i j :=
    fun i => (h i).trans (sum_erase_G i)
  have v : 2 * lam * ∑ i, m i * ‖q i - c‖ ^ 2 =
      ∑ i, ∑ j, m i * m j / ‖q i - q j‖ ^ 3 * ‖q i - q j‖ ^ 2 := by
    have e := virial (m := m) (q := q) c
    simp only [← h'] at e
    have e2 : ((2 * lam * ∑ i, m i * ‖q i - c‖ ^ 2 : ℝ) : ℂ) =
        2 * ∑ i, ((lam * m i : ℝ) : ℂ) * (q i - c) * conj (q i - c) := by
      push_cast
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← Complex.mul_conj']
      ring
    exact Complex.ofReal_injective (e2.trans e)
  have u := U_pos hm hd
  have I0 : 0 ≤ ∑ i, m i * ‖q i - c‖ ^ 2 := sum_nonneg fun i _ => by
    have := hm i
    positivity
  have l0 : 0 < lam := by
    by_contra hl
    nlinarith [mul_nonneg (neg_nonneg.mpr (not_lt.mp hl)) I0]
  refine ⟨l0, ?_⟩
  have s0 : (lam : ℂ) * ∑ i, (m i : ℂ) * (q i - c) = 0 := by
    rw [← sum_G (m := m) (q := q), mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← h' i]
    push_cast
    ring
  have s1 : ∑ i, (m i : ℂ) * (q i - c) = 0 :=
    (mul_eq_zero.mp s0).resolve_left (by exact_mod_cast l0.ne')
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at s1
  unfold com
  rw [eq_div_iff (mass_ne hm)]
  linear_combination -s1

lemma mass_acc (i : Fin 6) : (m i : ℂ) * acc m q i = -∑ j, G m q i j := by
  rw [← sum_erase_G, acc, mul_sum, ← Finset.sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold G
  rw [norm_sub_rev (q j) (q i)]
  push_cast
  ring

/-- **1.** For positive masses the condition inside the sentence is the textbook condition. -/
theorem inner (hm : ∀ i, 0 < m i) (q : Fin 6 → ℂ) :
    ((∀ i j : Fin 6, i ≠ j → q i ≠ q j) ∧
        ∃ (lam : ℝ) (c : ℂ), ∀ i : Fin 6,
          ((lam * m i : ℝ) : ℂ) * (q i - c) =
            ∑ j ∈ Finset.univ.erase i, ((m i * m j / ‖q i - q j‖ ^ 3 : ℝ) : ℂ) * (q i - q j)) ↔
      IsCC m q := by
  constructor
  · rintro ⟨hd, lam, c, h⟩
    obtain ⟨l0, hc⟩ := forced hm hd h
    refine ⟨hd, lam, l0, fun i => ?_⟩
    have mi : (m i : ℂ) ≠ 0 := by exact_mod_cast (hm i).ne'
    have a := mass_acc (m := m) (q := q) i
    have hi : ((lam * m i : ℝ) : ℂ) * (q i - c) = ∑ j, G m q i j := (h i).trans (sum_erase_G i)
    apply mul_left_cancel₀ mi
    rw [a, ← hi, ← hc]
    push_cast
    ring
  · rintro ⟨hd, la, _, h⟩
    refine ⟨hd, la, com m q, fun i => ?_⟩
    have a := mass_acc (m := m) (q := q) i
    refine Eq.trans ?_ (sum_erase_G i).symm
    rw [h i] at a
    push_cast
    linear_combination (-1 : ℂ) * a

/-! ## 2. One representative for every class -/

lemma com_simil (hm : ∀ i, 0 < m i) (a b : ℂ) :
    com m (fun i => a * q i + b) = a * com m q + b := by
  have M0 := mass_ne hm
  have e : ∑ i, (m i : ℂ) * (a * q i + b) = a * ∑ i, (m i : ℂ) * q i + b * ∑ i, (m i : ℂ) := by
    rw [mul_sum, mul_sum, ← Finset.sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  unfold com
  rw [e]
  field_simp

lemma acc_simil (a b : ℂ) (i : Fin 6) :
    acc m (fun i => a * q i + b) i = (((‖a‖ ^ 3)⁻¹ : ℝ) : ℂ) * a * acc m q i := by
  unfold acc
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have e : a * q j + b - (a * q i + b) = a * (q j - q i) := by ring
  have f : m j / (‖a‖ * ‖q j - q i‖) ^ 3 = (‖a‖ ^ 3)⁻¹ * (m j / ‖q j - q i‖ ^ 3) := by
    rw [mul_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  simp only [e, norm_mul]
  rw [f]
  push_cast
  ring

/-- Translation, rotation and scaling keep central configurations. -/
theorem IsCC.simil (hm : ∀ i, 0 < m i) (h : IsCC m q) {a : ℂ} (b : ℂ) (ha : a ≠ 0) :
    IsCC m (fun i => a * q i + b) := by
  obtain ⟨hd, la, l0, e⟩ := h
  refine ⟨fun i j hij he => hd i j hij ?_, la * (‖a‖ ^ 3)⁻¹, ?_, fun i => ?_⟩
  · have he' : a * q i + b = a * q j + b := he
    have z : a * (q i - q j) = 0 := by linear_combination he'
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left ha)
  · have := norm_pos_iff.mpr ha
    positivity
  · rw [acc_simil a b, com_simil hm, e i]
    push_cast
    ring

/-- The figure moved so that body 0 lies at 0 and body 1 at 1. -/
noncomputable def nrm (q : Fin 6 → ℂ) : Fin 6 → ℂ := fun i => (q i - q 0) / (q 1 - q 0)

theorem IsCC.nrm (hm : ∀ i, 0 < m i) (h : IsCC m q) : IsCC m (nrm q) := by
  have e : STATEMENT6.nrm q = fun i => (q 1 - q 0)⁻¹ * q i + -(q 0 * (q 1 - q 0)⁻¹) := by
    funext i
    unfold STATEMENT6.nrm
    rw [div_eq_mul_inv]
    ring
  rw [e]
  exact h.simil hm _ (inv_ne_zero (sub_ne_zero.mpr (h.1 1 0 (by decide))))

/-- `q` and `p` are the same figure up to translation, rotation and scaling, NO mirror image. -/
def Sim (q p : Fin 6 → ℂ) : Prop := ∃ a b : ℂ, a ≠ 0 ∧ ∀ i, q i = a * p i + b

lemma nrm_sim (hq : q 1 ≠ q 0) : Sim q (nrm q) := by
  have d : q 1 - q 0 ≠ 0 := sub_ne_zero.mpr hq
  refine ⟨q 1 - q 0, q 0, d, fun i => ?_⟩
  unfold nrm
  field_simp
  ring

lemma nrm_of (h : Sim q p) (h0 : q 0 = 0) (h1 : q 1 = 1) : q = nrm p := by
  obtain ⟨a, b, -, h⟩ := h
  have e0 := h 0
  have e1 := h 1
  rw [h0] at e0
  rw [h1] at e1
  have e : a * (p 1 - p 0) = 1 := by linear_combination e0 - e1
  have n : p 1 - p 0 ≠ 0 := fun z => by simp [z] at e
  funext i
  unfold nrm
  rw [eq_div_iff n, h i]
  linear_combination (p i - p 0) * e - (p 1 - p 0) * e0

/-- The central configurations with body 0 at 0 and body 1 at 1. -/
def Normed (m : Fin 6 → ℝ) : Set (Fin 6 → ℂ) := {q | IsCC m q ∧ q 0 = 0 ∧ q 1 = 1}

lemma nrm_mem (hm : ∀ i, 0 < m i) (h : IsCC m q) : nrm q ∈ Normed m := by
  have d : q 1 - q 0 ≠ 0 := sub_ne_zero.mpr (h.1 1 0 (by decide))
  exact ⟨h.nrm hm, by simp [nrm], by simp [nrm, d]⟩

/-- **2.** The sentence says: for all positive masses there are only finitely many central
configurations with body 0 at 0 and body 1 at 1. -/
theorem norm_form : Main6 ↔ ∀ m : Fin 6 → ℝ, (∀ i, 0 < m i) → (Normed m).Finite := by
  classical
  constructor
  · intro H m hm
    obtain ⟨F, hF⟩ := H m hm
    refine ((F.image nrm ∪ F.image fun p => nrm fun i => conj (p i)).finite_toSet).subset ?_
    rintro q ⟨hq, h0, h1⟩
    obtain ⟨q', hq', a, b, ha, h | h⟩ := hF q ((inner hm q).mpr hq)
    · have e : q = nrm q' := nrm_of ⟨a, b, ha, h⟩ h0 h1
      rw [e]
      exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq'))
    · have e : q = nrm fun i => conj (q' i) := nrm_of ⟨a, b, ha, h⟩ h0 h1
      rw [e]
      exact Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun p : Fin 6 → ℂ => nrm fun i => conj (p i)) hq'))
  · intro H m hm
    refine ⟨(H m hm).toFinset, fun q hq => ?_⟩
    have cc := (inner hm q).mp hq
    obtain ⟨a, b, ha, h⟩ := nrm_sim (cc.1 1 0 (by decide))
    exact ⟨nrm q, (Set.Finite.mem_toFinset _).mpr (nrm_mem hm cc), a, b, ha, Or.inl h⟩

/-! ## 3. The classes -/

lemma Sim.refl (q : Fin 6 → ℂ) : Sim q q := ⟨1, 0, one_ne_zero, fun i => by ring⟩

lemma Sim.symm (h : Sim q p) : Sim p q := by
  obtain ⟨a, b, ha, h⟩ := h
  refine ⟨a⁻¹, -(b * a⁻¹), inv_ne_zero ha, fun i => ?_⟩
  rw [h i]
  field_simp
  ring

lemma Sim.trans (h : Sim q p) (k : Sim p r) : Sim q r := by
  obtain ⟨a, b, ha, h⟩ := h
  obtain ⟨c, d, hc, k⟩ := k
  exact ⟨a * c, a * d + b, mul_ne_zero ha hc, fun i => by rw [h i, k i]; ring⟩

/-- Figures modulo translation, rotation and scaling. -/
def simSetoid : Setoid (Fin 6 → ℂ) := ⟨Sim, ⟨Sim.refl, Sim.symm, Sim.trans⟩⟩

/-- The classes of central configurations modulo translation, rotation and scaling.
A figure and its mirror image count as two. -/
def Classes (m : Fin 6 → ℝ) : Set (Quotient simSetoid) :=
  Quotient.mk simSetoid '' {q | IsCC m q}

/-- **3.** The sentence says: for all positive masses there are only finitely many classes of
central configurations modulo translation, rotation and scaling. -/
theorem classes : Main6 ↔ ∀ m : Fin 6 → ℝ, (∀ i, 0 < m i) → (Classes m).Finite := by
  rw [norm_form]
  refine forall_congr' fun m => forall_congr' fun hm => ⟨fun h => ?_, fun h => ?_⟩
  · refine (h.image (Quotient.mk simSetoid)).subset ?_
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨nrm q, nrm_mem hm hq,
      Quotient.sound (s := simSetoid) (nrm_sim (hq.1 1 0 (by decide))).symm⟩
  · refine Set.Finite.of_finite_image (f := Quotient.mk simSetoid) (h.subset ?_) ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨q, hq.1, rfl⟩
    · intro q hq p hp e
      have s : Sim q p := Quotient.exact e
      exact (nrm_of s hq.2.1 hq.2.2).trans (nrm_of (Sim.refl p) hp.2.1 hp.2.2).symm

/-- The same with the mirror image: `q` is `p` or the mirror image of `p` up to translation,
rotation and scaling. -/
def SimM (q p : Fin 6 → ℂ) : Prop := Sim q p ∨ Sim q fun i => conj (p i)

lemma Sim.mirror (h : Sim q p) : Sim (fun i => conj (q i)) fun i => conj (p i) := by
  obtain ⟨a, b, ha, h⟩ := h
  exact ⟨conj a, conj b, (map_ne_zero _).mpr ha, fun i => by simp [h i]⟩

lemma SimM.symm (h : SimM q p) : SimM p q := by
  rcases h with h | h
  · exact Or.inl h.symm
  · have k := h.mirror
    simp only [Complex.conj_conj] at k
    exact Or.inr k.symm

lemma SimM.trans (h : SimM q p) (k : SimM p r) : SimM q r := by
  rcases h with h | h <;> rcases k with k | k
  · exact Or.inl (h.trans k)
  · exact Or.inr (h.trans k)
  · exact Or.inr (h.trans k.mirror)
  · have k' := k.mirror
    simp only [Complex.conj_conj] at k'
    exact Or.inl (h.trans k')

/-- Figures modulo translation, rotation, scaling and reflection. -/
def simMSetoid : Setoid (Fin 6 → ℂ) :=
  ⟨SimM, ⟨fun q => Or.inl (Sim.refl q), SimM.symm, SimM.trans⟩⟩

/-- The classes of central configurations modulo translation, rotation, scaling and reflection. -/
def ClassesM (m : Fin 6 → ℝ) : Set (Quotient simMSetoid) :=
  Quotient.mk simMSetoid '' {q | IsCC m q}

/-- **3, second form.** The same with a figure and its mirror image counted as one: the two
counts are finite together. -/
theorem classes_mirror :
    Main6 ↔ ∀ m : Fin 6 → ℝ, (∀ i, 0 < m i) → (ClassesM m).Finite := by
  classical
  constructor
  · intro H m hm
    obtain ⟨F, hF⟩ := H m hm
    refine ((F.image (Quotient.mk simMSetoid)).finite_toSet).subset ?_
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨q', hq', a, b, ha, h⟩ := hF q ((inner hm q).mpr hq)
    have s : SimM q q' := h.imp (fun h => ⟨a, b, ha, h⟩) fun h => ⟨a, b, ha, h⟩
    have e : Quotient.mk simMSetoid q = Quotient.mk simMSetoid q' :=
      Quotient.sound (s := simMSetoid) s
    rw [e]
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hq')
  · intro H m hm
    refine ⟨(H m hm).toFinset.image Quotient.out, fun q hq => ?_⟩
    have cc := (inner hm q).mp hq
    have s : SimM q (Quotient.mk simMSetoid q).out :=
      SimM.symm (Quotient.mk_out (s := simMSetoid) q)
    have M : (Quotient.mk simMSetoid q).out ∈ (H m hm).toFinset.image Quotient.out :=
      Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).mpr ⟨q, cc, rfl⟩)
    rcases s with ⟨a, b, ha, h⟩ | ⟨a, b, ha, h⟩
    · exact ⟨_, M, a, b, ha, Or.inl h⟩
    · exact ⟨_, M, a, b, ha, Or.inr h⟩

/-! ## 4. The motion: relative equilibria -/

/-- Newton's law for six moving points (gravitational constant 1): for all times the points are
different, and mass times second derivative is the sum of the five forces. -/
def Newton (m : Fin 6 → ℝ) (x : Fin 6 → ℝ → ℂ) : Prop :=
  (∀ (t : ℝ) (i j : Fin 6), i ≠ j → x i t ≠ x j t) ∧
    ∃ v w : Fin 6 → ℝ → ℂ, ∀ (i : Fin 6) (t : ℝ),
      HasDerivAt (x i) (v i t) t ∧ HasDerivAt (v i) (w i t) t ∧
        (m i : ℂ) * w i t =
          ∑ j ∈ univ.erase i, ((m i * m j / ‖x j t - x i t‖ ^ 3 : ℝ) : ℂ) * (x j t - x i t)

/-- The figure `q` turned about the point `c` with the constant angular speed `om`, at time `t`. -/
noncomputable def turn (q : Fin 6 → ℂ) (c : ℂ) (om : ℝ) (i : Fin 6) (t : ℝ) : ℂ :=
  c + Complex.exp (((om * t : ℝ) : ℂ) * Complex.I) * (q i - c)

/-- The turning factor. -/
noncomputable def E (om t : ℝ) : ℂ := Complex.exp (((om * t : ℝ) : ℂ) * Complex.I)

lemma E_norm (om t : ℝ) : ‖E om t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma E_zero (om : ℝ) : E om 0 = 1 := by simp [E]

lemma E_ne (om t : ℝ) : E om t ≠ 0 := Complex.exp_ne_zero _

lemma E_deriv (om t : ℝ) : HasDerivAt (E om) ((om : ℂ) * Complex.I * E om t) t := by
  have h0 : HasDerivAt (fun t : ℝ => om * t) om t := by
    simpa using (hasDerivAt_id t).const_mul om
  have h := (h0.ofReal_comp.mul_const Complex.I).cexp
  refine HasDerivAt.congr_deriv (f := E om) h ?_
  unfold E
  ring

lemma turn_d1 (c : ℂ) (om : ℝ) (i : Fin 6) (t : ℝ) :
    HasDerivAt (turn q c om i) ((om : ℂ) * Complex.I * E om t * (q i - c)) t :=
  ((E_deriv om t).mul_const (q i - c)).const_add c

lemma turn_d2 (c : ℂ) (om : ℝ) (i : Fin 6) (t : ℝ) :
    HasDerivAt (fun t => (om : ℂ) * Complex.I * E om t * (q i - c))
      (-(om : ℂ) ^ 2 * E om t * (q i - c)) t := by
  refine (((E_deriv om t).const_mul ((om : ℂ) * Complex.I)).mul_const (q i - c)).congr_deriv ?_
  linear_combination ((om : ℂ) ^ 2 * E om t * (q i - c)) * Complex.I_sq

lemma turn_sub (c : ℂ) (om : ℝ) (i j : Fin 6) (t : ℝ) :
    turn q c om j t - turn q c om i t = E om t * (q j - q i) := by
  unfold turn E
  ring

/-- The forces turn with the figure. -/
lemma turn_force (c : ℂ) (om : ℝ) (i : Fin 6) (t : ℝ) :
    ∑ j ∈ univ.erase i, ((m i * m j / ‖turn q c om j t - turn q c om i t‖ ^ 3 : ℝ) : ℂ) *
      (turn q c om j t - turn q c om i t) = E om t * ((m i : ℂ) * acc m q i) := by
  unfold acc
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [turn_sub, norm_mul, E_norm, one_mul]
  push_cast
  ring

/-- A figure that moves by Newton's law when it turns about some point is a central
configuration. -/
theorem of_rot (hm : ∀ i, 0 < m i) {c : ℂ} {om : ℝ} (h : Newton m (turn q c om)) :
    IsCC m q := by
  obtain ⟨hd, v, w, h⟩ := h
  refine (inner hm q).mp ⟨fun i j hij he => hd 0 i j hij (by simp [turn, he]), om ^ 2, c,
    fun i => ?_⟩
  have v1 : v i = fun t => (om : ℂ) * Complex.I * E om t * (q i - c) :=
    funext fun t => (h i t).1.unique (turn_d1 c om i t)
  have w1 : w i 0 = -(om : ℂ) ^ 2 * E om 0 * (q i - c) := by
    have k := (h i 0).2.1
    rw [v1] at k
    exact k.unique (turn_d2 c om i 0)
  have k := (h i 0).2.2
  rw [w1, turn_force, E_zero, mass_acc, ← sum_erase_G] at k
  change _ = ∑ j ∈ univ.erase i, G m q i j
  push_cast
  linear_combination (-1 : ℂ) * k

/-- **4.** Central configurations are the figures that move by Newton's law when they turn with
some constant speed, not 0, about their centre of mass: the relative equilibria. -/
theorem rot (hm : ∀ i, 0 < m i) (q : Fin 6 → ℂ) :
    IsCC m q ↔ ∃ om : ℝ, om ≠ 0 ∧ Newton m (turn q (com m q) om) := by
  refine ⟨fun h => ?_, fun ⟨_, _, h⟩ => of_rot hm h⟩
  obtain ⟨hd, la, l0, e⟩ := h
  have s : ((√la : ℝ) : ℂ) ^ 2 = (la : ℂ) := by exact_mod_cast Real.sq_sqrt l0.le
  refine ⟨√la, (Real.sqrt_pos.mpr l0).ne', fun t i j hij he => hd j i hij.symm ?_,
    fun i t => ((√la : ℝ) : ℂ) * Complex.I * E (√la) t * (q i - com m q),
    fun i t => -((√la : ℝ) : ℂ) ^ 2 * E (√la) t * (q i - com m q),
    fun i t => ⟨turn_d1 _ _ i t, turn_d2 _ _ i t, ?_⟩⟩
  · have z : E (√la) t * (q j - q i) = 0 := by rw [← turn_sub (com m q), he, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (E_ne _ _))
  · rw [turn_force, e i]
    linear_combination (-(m i : ℂ) * E (√la) t * (q i - com m q)) * s

/-- The same with the centre left free: a point about which the figure can turn is always the
centre of mass, so nothing is gained. -/
theorem rot_any (hm : ∀ i, 0 < m i) (q : Fin 6 → ℂ) :
    IsCC m q ↔ ∃ (om : ℝ) (c : ℂ), Newton m (turn q c om) :=
  ⟨fun h => let ⟨om, _, k⟩ := (rot hm q).mp h; ⟨om, _, k⟩, fun ⟨_, _, h⟩ => of_rot hm h⟩

/-- **4, Smale's words.** The sentence says: for all positive masses the number of classes of
relative equilibria is finite. -/
theorem smale : Main6 ↔ ∀ m : Fin 6 → ℝ, (∀ i, 0 < m i) →
    (Quotient.mk simSetoid ''
      {q | ∃ om : ℝ, om ≠ 0 ∧ Newton m (turn q (com m q) om)}).Finite := by
  rw [classes]
  refine forall_congr' fun m => forall_congr' fun hm => ?_
  have e : {q | ∃ om : ℝ, om ≠ 0 ∧ Newton m (turn q (com m q) om)} = {q | IsCC m q} :=
    Set.ext fun q => (rot hm q).symm
  rw [e]
  rfl

/-! ## 5. The premise is not empty: the regular hexagon -/

/-- The corners of the regular hexagon. -/
noncomputable def hex (k : Fin 6) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((k : ℕ) : ℂ) / 6)

/-- The first corner, `exp(pi i/3)`. -/
noncomputable def z6 : ℂ := ⟨1 / 2, √3 / 2⟩

lemma z6_exp : Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) = z6 := by
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three]
    rfl
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_three]
    rfl

lemma hex_pow (k : Fin 6) : hex k = z6 ^ (k : ℕ) := by
  rw [← z6_exp, ← Complex.exp_nat_mul]
  unfold hex
  congr 1
  push_cast
  ring

lemma s3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)

lemma z6_sq : z6 ^ 2 = z6 - 1 := by
  have h := s3
  apply Complex.ext
  · simp only [pow_two, Complex.mul_re, Complex.sub_re, Complex.one_re, z6]
    nlinarith
  · simp only [pow_two, Complex.mul_im, Complex.sub_im, Complex.one_im, z6]
    ring

lemma z6_3 : z6 ^ 3 = -1 := by linear_combination (z6 + 1) * z6_sq

lemma z6_6 : z6 ^ 6 = 1 := by linear_combination (z6 ^ 3 - 1) * z6_3

lemma z6_norm : ‖z6‖ = 1 := by
  have h : z6.re * z6.re + z6.im * z6.im = 1 := by
    have h := s3
    simp only [z6]
    nlinarith
  rw [Complex.norm_def, Complex.normSq_apply, h, Real.sqrt_one]

lemma hex_norm (k : Fin 6) : ‖hex k‖ = 1 := by rw [hex_pow, norm_pow, z6_norm, one_pow]

lemma hex_add (i k : Fin 6) : hex (i + k) = hex i * hex k := by
  rw [hex_pow, hex_pow, hex_pow, ← pow_add, Fin.val_add]
  exact (pow_eq_pow_mod _ z6_6).symm

lemma hex0 : hex 0 = 1 := by rw [hex_pow]; exact pow_zero _
lemma hex1 : hex 1 = z6 := by rw [hex_pow]; exact pow_one _
lemma hex2 : hex 2 = z6 - 1 := by rw [hex_pow]; exact z6_sq
lemma hex3 : hex 3 = -1 := by rw [hex_pow]; exact z6_3
lemma hex4 : hex 4 = -z6 := by
  rw [hex_pow]
  change z6 ^ 4 = _
  linear_combination z6 * z6_3
lemma hex5 : hex 5 = 1 - z6 := by
  rw [hex_pow]
  change z6 ^ 5 = _
  linear_combination z6 ^ 2 * z6_3 - z6_sq

lemma n1 : ‖hex 1 - 1‖ = 1 := by rw [hex1, ← z6_sq, norm_pow, z6_norm, one_pow]
lemma n5 : ‖hex 5 - 1‖ = 1 := by
  rw [hex5, show 1 - z6 - 1 = -z6 by ring, norm_neg, z6_norm]
lemma n3 : ‖hex 3 - 1‖ = 2 := by
  rw [hex3, show (-1 - 1 : ℂ) = -2 by norm_num, norm_neg]
  norm_num

lemma norm_s3 {z : ℂ} (h : z.re * z.re + z.im * z.im = 3) : ‖z‖ = √3 := by
  rw [Complex.norm_def, Complex.normSq_apply, h]

lemma n2 : ‖hex 2 - 1‖ = √3 := by
  have h := s3
  refine norm_s3 ?_
  rw [hex2]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, z6]
  nlinarith
lemma n4 : ‖hex 4 - 1‖ = √3 := by
  have h := s3
  refine norm_s3 ?_
  rw [hex4]
  simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.one_re,
    Complex.one_im, z6]
  nlinarith

lemma hex_one (k : Fin 6) (h : hex k = 1) : k = 0 := by
  have z : ‖hex k - 1‖ = 0 := by rw [h, sub_self, norm_zero]
  have p3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  fin_cases k
  · rfl
  · exact absurd (n1.symm.trans z) (by norm_num)
  · exact absurd (n2.symm.trans z) p3.ne'
  · exact absurd (n3.symm.trans z) (by norm_num)
  · exact absurd (n4.symm.trans z) p3.ne'
  · exact absurd (n5.symm.trans z) (by norm_num)

lemma hex_inj {i j : Fin 6} (h : hex i = hex j) : i = j := by
  have e := hex_add i (j - i)
  rw [add_sub_cancel, ← h] at e
  have n : hex i ≠ 0 := norm_ne_zero_iff.mp (by rw [hex_norm]; norm_num)
  have k : hex (j - i) = 1 := mul_left_cancel₀ n (by rw [← e, mul_one])
  exact (sub_eq_zero.mp (hex_one _ k)).symm

lemma acc_hex (M : ℝ) (i : Fin 6) : acc (fun _ => M) hex i =
    hex i * ∑ k, ((M / ‖hex k - 1‖ ^ 3 : ℝ) : ℂ) * (hex k - 1) := by
  have e : acc (fun _ => M) hex i =
      ∑ j, ((M / ‖hex j - hex i‖ ^ 3 : ℝ) : ℂ) * (hex j - hex i) := by
    unfold acc
    exact Finset.sum_erase _ (by simp)
  rw [e, ← Equiv.sum_comp (Equiv.addLeft i), mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have d : hex (i + k) - hex i = hex i * (hex k - 1) := by rw [hex_add]; ring
  simp only [Equiv.coe_addLeft]
  rw [d, norm_mul, hex_norm, one_mul]
  ring

lemma sum_hex (M : ℝ) : ∑ k, ((M / ‖hex k - 1‖ ^ 3 : ℝ) : ℂ) * (hex k - 1) =
    -((M * (5 / 4 + 1 / √3) : ℝ) : ℂ) := by
  have p3 : (√3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have c : (√3 : ℝ) ^ 3 = 3 * √3 := by rw [pow_succ, pow_two, s3]
  rw [Fin.sum_univ_six, n1, n2, n3, n4, n5, c, hex0, hex1, hex2, hex3, hex4, hex5]
  have p : ((√3 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast p3
  push_cast
  field_simp
  ring

lemma com_hex (M : ℝ) : com (fun _ => M) hex = 0 := by
  unfold com
  have e : ∑ i, ((M : ℝ) : ℂ) * hex i = 0 := by
    rw [Fin.sum_univ_six, hex0, hex1, hex2, hex3, hex4, hex5]
    ring
  rw [e, zero_div]

/-- **5.** Six equal masses in the corners of a regular hexagon are a central configuration. -/
theorem hexagon {M : ℝ} (hM : 0 < M) : IsCC (fun _ => M) hex := by
  refine ⟨fun i j h e => h (hex_inj e), M * (5 / 4 + 1 / √3), by positivity, fun i => ?_⟩
  rw [acc_hex, sum_hex, com_hex]
  ring

/-- So the sentence speaks about something: for equal masses there is at least one class. -/
theorem not_empty {M : ℝ} (hM : 0 < M) : (Classes fun _ => M).Nonempty :=
  ⟨_, hex, hexagon hM, rfl⟩

#print axioms forced
#print axioms inner
#print axioms norm_form
#print axioms classes
#print axioms classes_mirror
#print axioms rot
#print axioms rot_any
#print axioms smale
#print axioms hexagon
#print axioms not_empty

end STATEMENT6
