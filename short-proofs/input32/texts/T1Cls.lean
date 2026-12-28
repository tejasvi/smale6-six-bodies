import MainDefs
import LinRows
import StripDefs

set_option autoImplicit false
set_option linter.unusedVariables false

/-! # T1Cls (INPUT 32): the classes of the roots, STRIP.md section 4

`Cls`: the real letters `mu, y0 .. y3`, the signs and the two real equations of T1.  `t1_classes`: from `GermCore127` with `a * Z k = A k` real and
`A 0 < mean < A 1 < A 2 < A 3` there are such letters, a number `kap ≠ 0` and `ph` = identity or conjugation with `bBr k = kap * m'_k * ph (f_k)`. -/

namespace P32L
open Complex

/-- the letters of a class: same text as the hypotheses of `small_of_strip` (StripSmall) -/
structure Cls (R l2 l3 a2 a3 mu y0 y1 y2 y3 s2 s3 t2 t3 : ℝ) : Prop where
  y0p : 0 < y0
  y1p : 0 < y1
  y2p : 0 < y2
  y3p : 0 < y3
  mup : 0 < mu
  hs2 : s2 = 1 ∨ s2 = -1
  hs3 : s3 = 1 ∨ s3 = -1
  ht2 : t2 = 1 ∨ t2 = -1
  ht3 : t3 = 1 ∨ t3 = -1
  e0 : y0^2*(1 + l2*(1+a2) + l3*(1+a3)) = 1
  e1 : y1^2*(R - l2*a2 - l3*a3) = 1
  e2 : y2^2*((R - l2*a2 - l3*a3) + (R + 1 + l2 + l3)*a2) = 1
  e3 : y3^2*((R - l2*a2 - l3*a3) + (R + 1 + l2 + l3)*a3) = 1
  E1 : mu*R*y0 = y1 + s2*l2*y2 + s3*l3*y3
  E2 : R*y0 = mu*(y1 + t2*l2*y2 + t3*l3*y3)

/-- the four `f` of the first order -/
noncomputable def ff (mu y0 y1 y2 y3 s2 s3 t2 t3 : ℝ) : Fin 4 → ℂ :=
  ![f0 I (mu : ℂ) (y0 : ℂ), f1 I (mu : ℂ) (y1 : ℂ), fk I (mu : ℂ) (s2 : ℂ) (t2 : ℂ) (y2 : ℂ), fk I (mu : ℂ) (s3 : ℂ) (t3 : ℂ) (y3 : ℂ)]

/-- the identity or the conjugation of `ℂ` -/
structure Cj (ph : ℂ →+* ℂ) : Prop where
  real : ∀ r : ℝ, ph (r : ℂ) = (r : ℂ)
  invol : ∀ z, ph (ph z) = z

theorem cj_id : Cj (RingHom.id ℂ) := ⟨fun _ => rfl, fun _ => rfl⟩
theorem cj_conj : Cj (starRingEnd ℂ) := ⟨fun r => conj_ofReal r, fun z => conj_conj z⟩

/-! ## small lemmas -/

theorem sgn_of_sq {x w : ℂ} (h : x ^ 2 = w ^ 2) : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ x = (s : ℂ) * w := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · exact ⟨1, Or.inl rfl, by rw [h]; push_cast; ring⟩
  · exact ⟨-1, Or.inr rfl, by rw [h]; push_cast; ring⟩

theorem sgn_sq {s : ℝ} (h : s = 1 ∨ s = -1) : s * s = 1 := by rcases h with h | h <;> rw [h] <;> norm_num
theorem sgn_mul {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) : s * t = 1 ∨ s * t = -1 := by
  rcases hs with h | h <;> rcases ht with h' | h' <;> rw [h, h'] <;> norm_num
theorem sgn_abs {s x : ℝ} (hs : s = 1 ∨ s = -1) (hx : 0 ≤ x) : -x ≤ s * x ∧ s * x ≤ x := by
  rcases hs with h | h <;> rw [h] <;> constructor <;> linarith

theorem re_im_zero {x y : ℝ} (h : (x : ℂ) + (y : ℂ) * I = 0) : x = 0 ∧ y = 0 := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp at h1 h2
  exact ⟨h1, h2⟩

/-- `s1 x1 + s2 x2 + s3 x3 = - t X` with `x1 > x2 + x3`: `t = - s1` -/
theorem sgn_fix {s1 s2 s3 t x1 x2 x3 X : ℝ} (h1 : s1 = 1 ∨ s1 = -1) (h2 : s2 = 1 ∨ s2 = -1) (h3 : s3 = 1 ∨ s3 = -1) (ht : t = 1 ∨ t = -1)
    (hX : 0 < X) (x20 : 0 ≤ x2) (x30 : 0 ≤ x3) (hx : x2 + x3 < x1) (h : t * X + (s1 * x1 + s2 * x2 + s3 * x3) = 0) : t = -s1 := by
  obtain ⟨p1, p2⟩ := sgn_abs h2 x20
  obtain ⟨p3, p4⟩ := sgn_abs h3 x30
  rcases h1 with rfl | rfl <;> rcases ht with rfl | rfl
  · exfalso; linarith
  · rfl
  · norm_num
  · exfalso; linarith

/-- `y^2 N = 1` has a positive root -/
theorem inv_sqrt {N : ℝ} (h : 0 < N) : ∃ y : ℝ, 0 < y ∧ y ^ 2 * N = 1 := by
  refine ⟨(√N)⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr h), ?_⟩
  rw [inv_pow, Real.sq_sqrt h.le]; exact inv_mul_cancel₀ h.ne'

/-! ## the roots in units -/

/-- the numbers `N_k` with sign, `k = 0, 1, 2, 3` -/
def NN (R l2 l3 a2 a3 : ℝ) : Fin 4 → ℝ :=
  ![-(1 + l2*(1+a2) + l3*(1+a3)), R - l2*a2 - l3*a3, (R - l2*a2 - l3*a3) + (R + 1 + l2 + l3)*a2, (R - l2*a2 - l3*a3) + (R + 1 + l2 + l3)*a3]

/-- `A k = La * N_k` with `La = (A 1 - A 0) / M'` when the centre of mass is 0 -/
theorem A_units {A m : Fin 4 → ℝ} {R l2 l3 a2 a3 : ℝ} (hM : R + 1 + l2 + l3 ≠ 0) (m1 : m 1 ≠ 0) (hc : m 0 * A 0 + m 1 * A 1 + m 2 * A 2 + m 3 * A 3 = 0)
    (A2 : A 2 = A 1 + (A 1 - A 0)*a2) (A3 : A 3 = A 1 + (A 1 - A 0)*a3) (h0 : m 0 = R * m 1) (h2 : m 2 = l2 * m 1) (h3 : m 3 = l3 * m 1) :
    ∀ k, A k = (A 1 - A 0) / (R + 1 + l2 + l3) * NN R l2 l3 a2 a3 k := by
  obtain ⟨g, hg⟩ : ∃ g, g = A 1 - A 0 := ⟨_, rfl⟩
  have A0 : A 0 = A 1 - g := by rw [hg]; ring
  rw [← hg] at A2 A3
  have key : A 1 * (R + 1 + l2 + l3) = g * (R - l2*a2 - l3*a3) := by
    apply mul_left_cancel₀ m1
    rw [h0, h2, h3, A2, A3, A0] at hc
    linear_combination hc
  have k1 : A 1 = g / (R + 1 + l2 + l3) * (R - l2*a2 - l3*a3) := by field_simp; linear_combination key
  intro k
  rw [← hg]
  fin_cases k
  · show A 0 = g / (R + 1 + l2 + l3) * -(1 + l2*(1+a2) + l3*(1+a3))
    rw [A0, k1]; field_simp; ring
  · exact k1
  · show A 2 = g / (R + 1 + l2 + l3) * ((R - l2*a2 - l3*a3) + (R + 1 + l2 + l3)*a2)
    rw [A2, k1]; field_simp
  · show A 3 = g / (R + 1 + l2 + l3) * ((R - l2*a2 - l3*a3) + (R + 1 + l2 + l3)*a3)
    rw [A3, k1]; field_simp

/-- **the four roots over the two binary masses**: one complex number `c1` and eight signs -/
theorem roots_units {n0 n5 : ℝ} {Z : Fin 4 → ℂ} {W0 W5 a : ℂ} {D0 D5 : Fin 4 → ℂ} {La : ℝ} {N y : Fin 4 → ℝ}
    (hn0 : 0 < n0) (hn5 : 0 < n5) (ha : a ≠ 0) (hLa : 0 < La) (hZ : ∀ k, a * Z k = ((La * N k : ℝ) : ℂ))
    (hW : (n0 : ℂ) * W0 + (n5 : ℂ) * W5 = 0) (h0 : ∀ k, D0 k ^ 2 * (-Z k * W0) = 1) (h5 : ∀ k, D5 k ^ 2 * (-Z k * W5) = 1)
    (y0 : y 0 ^ 2 * -N 0 = 1) (y1 : y 1 ^ 2 * N 1 = 1) (y2 : y 2 ^ 2 * N 2 = 1) (y3 : y 3 ^ 2 * N 3 = 1) :
    ∃ (c1 : ℂ) (nu : ℝ) (sg ta : Fin 4 → ℝ), c1 ≠ 0 ∧ c1 ^ 2 * (La * W0) = -a ∧ 0 < nu ∧ nu ^ 2 = n5 / n0 ∧ (∀ k, sg k = 1 ∨ sg k = -1) ∧ (∀ k, ta k = 1 ∨ ta k = -1) ∧
      D0 0 = (sg 0 : ℂ) * (I * c1 * y 0) ∧ D5 0 = (ta 0 : ℂ) * (nu * c1 * y 0) ∧
      (∀ k, k ≠ 0 → D0 k = (sg k : ℂ) * (c1 * y k) ∧ D5 k = (ta k : ℂ) * (I * nu * c1 * y k)) := by
  have hn0' : (n0 : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hn5' : (n5 : ℂ) ≠ 0 := by exact_mod_cast hn5.ne'
  have hLa' : (La : ℂ) ≠ 0 := by exact_mod_cast hLa.ne'
  have W0ne : W0 ≠ 0 := by
    intro h; have := h0 1; rw [h, mul_zero, mul_zero] at this; exact zero_ne_one this
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℂ, c1 ^ 2 = -a / (La * W0) := IsAlgClosed.exists_pow_nat_eq _ (by norm_num)
  have c1sq : c1 ^ 2 * (La * W0) = -a := by rw [hc1]; field_simp
  have c1ne : c1 ≠ 0 := by
    intro h; rw [h] at c1sq; apply ha; linear_combination c1sq
  obtain ⟨nu, nup, hnu⟩ : ∃ nu : ℝ, 0 < nu ∧ nu ^ 2 = n5 / n0 := ⟨√(n5 / n0), Real.sqrt_pos.mpr (div_pos hn5 hn0), Real.sq_sqrt (div_pos hn5 hn0).le⟩
  have hnuC : (nu : ℂ) ^ 2 * (n0 : ℂ) = (n5 : ℂ) := by
    have : nu ^ 2 * n0 = n5 := by rw [hnu]; field_simp
    exact_mod_cast this
  have Zne : ∀ k, Z k ≠ 0 := fun k h => by have := h0 k; rw [h, neg_zero, zero_mul, mul_zero] at this; exact zero_ne_one this
  have hNC : ∀ k, (N k : ℂ) ≠ 0 := by
    intro k h
    have h1 := hZ k
    push_cast at h1
    rw [h, mul_zero] at h1
    exact mul_ne_zero ha (Zne k) h1
  -- squares of the roots
  have q0 : ∀ k, D0 k ^ 2 * (N k : ℂ) = c1 ^ 2 := by
    intro k
    have h1 := hZ k
    push_cast at h1
    apply mul_right_cancel₀ (mul_ne_zero hLa' W0ne)
    rw [c1sq]
    linear_combination -a * h0 k - D0 k ^ 2 * W0 * h1
  have q5 : ∀ k, D5 k ^ 2 * (N k : ℂ) = -((nu : ℂ) ^ 2 * c1 ^ 2) := by
    intro k
    have h1 := hZ k
    push_cast at h1
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hLa' W0ne) hn0')
    linear_combination (a * n5) * h5 k - (D5 k ^ 2 * W0 * n0) * h1 + (D5 k ^ 2 * Z k * a) * hW + (c1 ^ 2 * (La * W0)) * hnuC + n5 * c1sq
  have yC0 : (y 0 : ℂ) ^ 2 * -(N 0 : ℂ) = 1 := by exact_mod_cast y0
  have yC : ∀ k, k ≠ 0 → (y k : ℂ) ^ 2 * (N k : ℂ) = 1 := by
    intro k hk
    fin_cases k
    · exact absurd rfl hk
    · show (y 1 : ℂ) ^ 2 * (N 1 : ℂ) = 1; exact_mod_cast y1
    · show (y 2 : ℂ) ^ 2 * (N 2 : ℂ) = 1; exact_mod_cast y2
    · show (y 3 : ℂ) ^ 2 * (N 3 : ℂ) = 1; exact_mod_cast y3
  have r0 : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ D0 0 = (s : ℂ) * (I * c1 * y 0) := by
    apply sgn_of_sq
    apply mul_right_cancel₀ (hNC 0)
    rw [q0 0]; linear_combination (I ^ 2 * c1 ^ 2) * yC0 + c1 ^ 2 * I_sq
  have r5 : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ D5 0 = (s : ℂ) * (nu * c1 * y 0) := by
    apply sgn_of_sq
    apply mul_right_cancel₀ (hNC 0)
    rw [q5 0]; linear_combination (nu ^ 2 * c1 ^ 2 : ℂ) * yC0
  have rk0 : ∀ k, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ (k ≠ 0 → D0 k = (s : ℂ) * (c1 * y k)) := by
    intro k
    by_cases hk : k = 0
    · exact ⟨1, Or.inl rfl, fun h => absurd hk h⟩
    · obtain ⟨s, h1, h2⟩ := sgn_of_sq (x := D0 k) (w := c1 * y k) (by
        apply mul_right_cancel₀ (hNC k)
        rw [q0 k]; linear_combination (-c1 ^ 2) * yC k hk)
      exact ⟨s, h1, fun _ => h2⟩
  have rk5 : ∀ k, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ (k ≠ 0 → D5 k = (s : ℂ) * (I * nu * c1 * y k)) := by
    intro k
    by_cases hk : k = 0
    · exact ⟨1, Or.inl rfl, fun h => absurd hk h⟩
    · obtain ⟨s, h1, h2⟩ := sgn_of_sq (x := D5 k) (w := I * nu * c1 * y k) (by
        apply mul_right_cancel₀ (hNC k)
        rw [q5 k]; linear_combination (-(I ^ 2 * nu ^ 2 * c1 ^ 2 : ℂ)) * yC k hk - (nu ^ 2 * c1 ^ 2 : ℂ) * I_sq)
      exact ⟨s, h1, fun _ => h2⟩
  obtain ⟨sg0, g1, g2⟩ := r0
  obtain ⟨ta0, g3, g4⟩ := r5
  choose sg g5 g6 using rk0
  choose ta g7 g8 using rk5
  refine ⟨c1, nu, fun k => if k = 0 then sg0 else sg k, fun k => if k = 0 then ta0 else ta k, c1ne, c1sq, nup, hnu, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; by_cases hk : k = 0
    · simp only [hk, ite_true]; exact g1
    · simp only [hk, ite_false]; exact g5 k
  · intro k; by_cases hk : k = 0
    · simp only [hk, ite_true]; exact g3
    · simp only [hk, ite_false]; exact g7 k
  · simp only [ite_true]; exact g2
  · simp only [ite_true]; exact g4
  · intro k hk; simp only [hk, ite_false]; exact ⟨g6 k hk, g8 k hk⟩

/-- the eight roots after the choice of the sign of `c`: `sg_1 = 1`, `e = ta_1`, `s_k = sg_k`, `t_k = e ta_k` -/
structure RootF (D0 D5 : Fin 4 → ℂ) (c : ℂ) (nu e y0 y1 y2 y3 s2 s3 t2 t3 : ℝ) : Prop where
  D00 : D0 0 = -((e : ℂ) * (I * c * y0))
  D50 : D5 0 = -(nu * c * y0)
  D01 : D0 1 = c * y1
  D51 : D5 1 = (e : ℂ) * (I * nu * c * y1)
  D02 : D0 2 = (s2 : ℂ) * (c * y2)
  D52 : D5 2 = (e : ℂ) * (t2 : ℂ) * (I * nu * c * y2)
  D03 : D0 3 = (s3 : ℂ) * (c * y3)
  D53 : D5 3 = (e : ℂ) * (t3 : ℂ) * (I * nu * c * y3)

/-- **the classes of the roots** (STRIP.md section 4) -/
theorem t1_roots {n0 n5 : ℝ} {m A : Fin 4 → ℝ} {Z W : Fin 4 → ℂ} {Pc : Fin 4 → Fin 4 → ℂ} {W0 W5 a : ℂ} {D0 D5 : Fin 4 → ℂ} {R l2 l3 a2 a3 : ℝ}
    (hG : C127Asm.GermCore127 n0 n5 m Z W Pc W0 W5 D0 D5) (ha : a ≠ 0) (haZ : ∀ k, a * Z k = (A k : ℂ))
    (hc1 : C127Asm.mBarA m A < A 1) (h01 : A 0 < A 1)
    (A2 : A 2 = A 1 + (A 1 - A 0)*a2) (A3 : A 3 = A 1 + (A 1 - A 0)*a3) (h0 : m 0 = R * m 1) (h2 : m 2 = l2 * m 1) (h3 : m 3 = l3 * m 1)
    (R1 : R ≤ 1003/1000) (l2p : 0 < l2) (l3p : 0 < l3) (l2le : l2 ≤ R/1000) (l3le : l3 ≤ R/1000) (a2p : 0 < a2) (a3p : 0 < a3) :
    ∃ (mu y0 y1 y2 y3 s2 s3 t2 t3 nu e : ℝ) (c : ℂ), Cls R l2 l3 a2 a3 mu y0 y1 y2 y3 s2 s3 t2 t3 ∧ 0 < nu ∧ nu ^ 2 = n5 / n0 ∧ mu = nu ^ 3 ∧ (e = 1 ∨ e = -1) ∧
      c ≠ 0 ∧ c ^ 2 * ((((A 1 - A 0) / (R + 1 + l2 + l3) : ℝ) : ℂ) * W0) = -a ∧ RootF D0 D5 c nu e y0 y1 y2 y3 s2 s3 t2 t3 ∧ (∀ k, a * Z k = (((A 1 - A 0) / (R + 1 + l2 + l3) * NN R l2 l3 a2 a3 k : ℝ) : ℂ)) := by
  obtain ⟨hn0, hn5, ⟨hmp, -, -, -, -⟩, hcm, hW05, hsq0, hsq5, hT1, -⟩ := hG
  have R0 : 0 < R := by have := hmp 0; rw [h0] at this; exact (mul_pos_iff_of_pos_right (hmp 1)).mp this
  have M0 : 0 < R + 1 + l2 + l3 := by linarith
  -- the centre of mass is 0
  have hcA : m 0 * A 0 + m 1 * A 1 + m 2 * A 2 + m 3 * A 3 = 0 := by
    rw [Fin.sum_univ_four] at hcm
    have e1 : (m 0 : ℂ) * (A 0 : ℂ) + (m 1 : ℂ) * (A 1 : ℂ) + (m 2 : ℂ) * (A 2 : ℂ) + (m 3 : ℂ) * (A 3 : ℂ) = 0 := by
      rw [← haZ 0, ← haZ 1, ← haZ 2, ← haZ 3]; linear_combination a * hcm
    exact_mod_cast e1
  have hbar : C127Asm.mBarA m A = 0 := by unfold C127Asm.mBarA; rw [hcA, zero_div]
  rw [hbar] at hc1
  have hA := A_units M0.ne' (hmp 1).ne' hcA A2 A3 h0 h2 h3
  obtain ⟨La, hLa⟩ : ∃ La, La = (A 1 - A 0) / (R + 1 + l2 + l3) := ⟨_, rfl⟩
  have La0 : 0 < La := by rw [hLa]; exact div_pos (by linarith) M0
  have hZ : ∀ k, a * Z k = ((La * NN R l2 l3 a2 a3 k : ℝ) : ℂ) := fun k => by rw [haZ, hLa, ← hA k]
  -- the four positive numbers
  have n1 : 0 < R - l2*a2 - l3*a3 := by
    have h1 := hA 1
    rw [← hLa] at h1
    have h2 : 0 < La * (R - l2*a2 - l3*a3) := by rw [show La * (R - l2*a2 - l3*a3) = A 1 from h1.symm]; exact hc1
    exact (mul_pos_iff_of_pos_left La0).mp h2
  have n0p : 0 < 1 + l2*(1+a2) + l3*(1+a3) := by positivity
  have n2 : R - l2*a2 - l3*a3 < (R - l2*a2 - l3*a3) + (R + 1 + l2 + l3)*a2 := by have := mul_pos M0 a2p; linarith
  have n3 : R - l2*a2 - l3*a3 < (R - l2*a2 - l3*a3) + (R + 1 + l2 + l3)*a3 := by have := mul_pos M0 a3p; linarith
  obtain ⟨y0, y0p, e0⟩ := inv_sqrt n0p
  obtain ⟨y1, y1p, e1⟩ := inv_sqrt n1
  obtain ⟨y2, y2p, e2⟩ := inv_sqrt (n1.trans n2)
  obtain ⟨y3, y3p, e3⟩ := inv_sqrt (n1.trans n3)
  have lt_y : ∀ {y N : ℝ}, 0 < y → y ^ 2 * N = 1 → R - l2*a2 - l3*a3 < N → y ≤ y1 := by
    intro y N hy he hN
    by_contra hcon
    push Not at hcon
    have k1 : y1 ^ 2 < y ^ 2 := pow_lt_pow_left₀ hcon y1p.le two_ne_zero
    have k2 : y1 ^ 2 * (R - l2*a2 - l3*a3) < y ^ 2 * N := mul_lt_mul'' k1 hN (sq_nonneg _) n1.le
    linarith
  have y21 := lt_y y2p e2 n2
  have y31 := lt_y y3p e3 n3
  have small : l2 * y2 + l3 * y3 < y1 := by
    have k1 : l2 * y2 ≤ (R/1000) * y1 := mul_le_mul l2le y21 y2p.le (by linarith)
    have k2 : l3 * y3 ≤ (R/1000) * y1 := mul_le_mul l3le y31 y3p.le (by linarith)
    have k3 : (R/1000) * y1 ≤ (1003/1000/1000) * y1 := mul_le_mul_of_nonneg_right (by linarith) y1p.le
    linarith
  -- the roots
  obtain ⟨c1, nu, sg, ta, c1ne, c1sq, nup, hnu, hsg, hta, D00, D50, Dk⟩ := roots_units (y := ![y0, y1, y2, y3]) hn0 hn5 ha La0 hZ hW05 hsq0 hsq5
    (show y0 ^ 2 * -(-(1 + l2*(1+a2) + l3*(1+a3))) = 1 by rw [neg_neg]; exact e0) e1 e2 e3
  obtain ⟨D01, D51⟩ := Dk 1 (by decide)
  obtain ⟨D02, D52⟩ := Dk 2 (by decide)
  obtain ⟨D03, D53⟩ := Dk 3 (by decide)
  have D00' : D0 0 = (sg 0 : ℂ) * (I * c1 * y0) := D00
  have D50' : D5 0 = (ta 0 : ℂ) * (nu * c1 * y0) := D50
  have D01' : D0 1 = (sg 1 : ℂ) * (c1 * y1) := D01
  have D51' : D5 1 = (ta 1 : ℂ) * (I * nu * c1 * y1) := D51
  have D02' : D0 2 = (sg 2 : ℂ) * (c1 * y2) := D02
  have D52' : D5 2 = (ta 2 : ℂ) * (I * nu * c1 * y2) := D52
  have D03' : D0 3 = (sg 3 : ℂ) * (c1 * y3) := D03
  have D53' : D5 3 = (ta 3 : ℂ) * (I * nu * c1 * y3) := D53
  -- T1, real and imaginary part
  have hn5 : n5 = nu ^ 2 * n0 := by rw [hnu]; field_simp
  have hn0C : (n0 : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hm1C : (m 1 : ℂ) ≠ 0 := by exact_mod_cast (hmp 1).ne'
  have T : ((ta 0 * (nu ^ 3 * R * y0) + (sg 1 * y1 + sg 2 * (l2 * y2) + sg 3 * (l3 * y3)) : ℝ) : ℂ)
      + ((sg 0 * (R * y0) + nu ^ 3 * (ta 1 * y1 + ta 2 * (l2 * y2) + ta 3 * (l3 * y3)) : ℝ) : ℂ) * I = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hm1C hn0C) c1ne)
    rw [Fin.sum_univ_four, D00', D50', D01', D51', D02', D52', D03', D53', h0, h2, h3, hn5] at hT1
    push_cast at hT1 ⊢
    linear_combination hT1
  obtain ⟨T1r, T1i⟩ := re_im_zero T
  have nu3 : 0 < nu ^ 3 := by positivity
  have x2 : 0 ≤ l2 * y2 := by positivity
  have x3 : 0 ≤ l3 * y3 := by positivity
  have f1 : ta 0 = -sg 1 := sgn_fix (hsg 1) (hsg 2) (hsg 3) (hta 0) (by positivity) x2 x3 small T1r
  have f2 : sg 0 = -ta 1 := by
    refine sgn_fix (X := R * y0 / nu ^ 3) (hta 1) (hta 2) (hta 3) (hsg 0) (by positivity) x2 x3 small ?_
    apply mul_left_cancel₀ nu3.ne'
    rw [mul_zero, ← T1i]; field_simp
  have q1 := sgn_sq (hsg 1)
  have q2 := sgn_sq (hta 1)
  have q1C : (sg 1 : ℂ) * (sg 1 : ℂ) = 1 := by exact_mod_cast q1
  have q2C : (ta 1 : ℂ) * (ta 1 : ℂ) = 1 := by exact_mod_cast q2
  refine ⟨nu ^ 3, y0, y1, y2, y3, sg 1 * sg 2, sg 1 * sg 3, ta 1 * ta 2, ta 1 * ta 3, nu, sg 1 * ta 1, (sg 1 : ℂ) * c1,
    ⟨y0p, y1p, y2p, y3p, nu3, sgn_mul (hsg 1) (hsg 2), sgn_mul (hsg 1) (hsg 3), sgn_mul (hta 1) (hta 2), sgn_mul (hta 1) (hta 3), e0, e1, e2, e3, ?_, ?_⟩,
    nup, hnu, rfl, sgn_mul (hsg 1) (hta 1), ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [f1] at T1r; linear_combination (-(sg 1)) * T1r + (y1 - nu ^ 3 * R * y0) * q1
  · rw [f2] at T1i; linear_combination (-(ta 1)) * T1i + (nu ^ 3 * y1 - R * y0) * q2
  · refine mul_ne_zero ?_ c1ne
    intro h; rw [h, zero_mul] at q1C; exact zero_ne_one q1C
  · rw [← hLa, ← c1sq]; linear_combination (c1 ^ 2 * (La * W0)) * q1C
  · rw [D00', f2]; push_cast; linear_combination (ta 1 * (I * c1 * y0) : ℂ) * q1C
  · rw [D50', f1]; push_cast; ring
  · rw [D01']; ring
  · rw [D51']; push_cast; linear_combination (-(ta 1 * (I * nu * c1 * y1)) : ℂ) * q1C
  · rw [D02']; push_cast; linear_combination (-(sg 2 * (c1 * y2)) : ℂ) * q1C
  · rw [D52']; push_cast; linear_combination (-(ta 2 * (I * nu * c1 * y2)) : ℂ) * q1C - (sg 1 * sg 1 * ta 2 * (I * nu * c1 * y2) : ℂ) * q2C
  · rw [D03']; push_cast; linear_combination (-(sg 3 * (c1 * y3)) : ℂ) * q1C
  · rw [D53']; push_cast; linear_combination (-(ta 3 * (I * nu * c1 * y3)) : ℂ) * q1C - (sg 1 * sg 1 * ta 3 * (I * nu * c1 * y3) : ℂ) * q2C
  · intro k; rw [hZ k, hLa]

/-- **the right side of the first order**: `bBr k = kap * m'_k * ph (f_k)`, `ph` = identity or conjugation -/
theorem bBr_eq {n0 n5 : ℝ} {m : Fin 4 → ℝ} {Z : Fin 4 → ℂ} {a : ℂ} {D0 D5 : Fin 4 → ℂ} {R l2 l3 a2 a3 mu y0 y1 y2 y3 s2 s3 t2 t3 nu e La : ℝ} {c : ℂ}
    (hn0 : 0 < n0) (hm1 : 0 < m 1) (h0 : m 0 = R * m 1) (h2 : m 2 = l2 * m 1) (h3 : m 3 = l3 * m 1) (ha : a ≠ 0) (hLa : 0 < La)
    (hC : Cls R l2 l3 a2 a3 mu y0 y1 y2 y3 s2 s3 t2 t3) (hnu : nu ^ 2 = n5 / n0) (hmu : mu = nu ^ 3) (he : e = 1 ∨ e = -1) (hc : c ≠ 0)
    (hD : RootF D0 D5 c nu e y0 y1 y2 y3 s2 s3 t2 t3) (hZ : ∀ k, a * Z k = ((La * NN R l2 l3 a2 a3 k : ℝ) : ℂ)) :
    ∃ (ph : ℂ →+* ℂ) (kap : ℂ), Cj ph ∧ ph I = (e : ℂ) * I ∧ kap ≠ 0 ∧ kap = (m 1 : ℂ) * n0 * c * a / La ∧
      ∀ k, C127Asm.bBr n0 n5 m Z D0 D5 k = kap * (((![R, 1, l2, l3] : Fin 4 → ℝ) k : ℝ) : ℂ) * ph (ff mu y0 y1 y2 y3 s2 s3 t2 t3 k) := by
  have hLaC : (La : ℂ) ≠ 0 := by exact_mod_cast hLa.ne'
  have hn0C : (n0 : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hm1C : (m 1 : ℂ) ≠ 0 := by exact_mod_cast hm1.ne'
  have hn5 : n5 = nu ^ 2 * n0 := by rw [hnu]; field_simp
  obtain ⟨ph, hph, hI⟩ : ∃ ph : ℂ →+* ℂ, Cj ph ∧ ph I = (e : ℂ) * I := by
    rcases he with h | h
    · exact ⟨RingHom.id ℂ, cj_id, by rw [h]; simp⟩
    · exact ⟨starRingEnd ℂ, cj_conj, by rw [h, conj_I]; push_cast; ring⟩
  obtain ⟨kap, hk⟩ : ∃ kap : ℂ, kap = (m 1 : ℂ) * n0 * c * a / La := ⟨_, rfl⟩
  have hkL : kap * La = (m 1 : ℂ) * n0 * c * a := by rw [hk]; field_simp
  -- `x / Z k` for `x = m1 n0 c * N_k * w` is `kap * w`
  have key : ∀ (k : Fin 4) (x w : ℂ), ((NN R l2 l3 a2 a3 k : ℝ) : ℂ) ≠ 0 → x = (m 1 : ℂ) * n0 * c * ((NN R l2 l3 a2 a3 k : ℝ) : ℂ) * w → x / Z k = kap * w := by
    intro k x w hN hx
    have h1 := hZ k
    push_cast at h1
    have Z0 : Z k ≠ 0 := by
      intro h; rw [h, mul_zero] at h1; exact mul_ne_zero hLaC hN h1.symm
    rw [div_eq_iff Z0, hx]
    apply mul_left_cancel₀ (mul_ne_zero ha hLaC)
    linear_combination (-(kap * w * La)) * h1 - (La * ((NN R l2 l3 a2 a3 k : ℝ) : ℂ) * w) * hkL
  have ne_of : ∀ {y N : ℝ}, y ^ 2 * N = 1 → ((N : ℝ) : ℂ) ≠ 0 := by
    intro y N h h1
    have : N = 0 := by exact_mod_cast h1
    rw [this, mul_zero] at h; exact zero_ne_one h
  have e0 : y0 ^ 2 * NN R l2 l3 a2 a3 0 = -1 := by
    show y0 ^ 2 * -(1 + l2*(1+a2) + l3*(1+a3)) = -1; linear_combination -hC.e0
  have e1 : y1 ^ 2 * NN R l2 l3 a2 a3 1 = 1 := hC.e1
  have e2 : y2 ^ 2 * NN R l2 l3 a2 a3 2 = 1 := hC.e2
  have e3 : y3 ^ 2 * NN R l2 l3 a2 a3 3 = 1 := hC.e3
  have c0 : (y0 : ℂ) ^ 2 * ((NN R l2 l3 a2 a3 0 : ℝ) : ℂ) = -1 := by exact_mod_cast e0
  have c1 : (y1 : ℂ) ^ 2 * ((NN R l2 l3 a2 a3 1 : ℝ) : ℂ) = 1 := by exact_mod_cast e1
  have c2 : (y2 : ℂ) ^ 2 * ((NN R l2 l3 a2 a3 2 : ℝ) : ℂ) = 1 := by exact_mod_cast e2
  have c3 : (y3 : ℂ) ^ 2 * ((NN R l2 l3 a2 a3 3 : ℝ) : ℂ) = 1 := by exact_mod_cast e3
  refine ⟨ph, kap, hph, hI, ?_, hk, ?_⟩
  · rw [hk]; exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hm1C hn0C) hc) ha) hLaC
  · have F0 : ph (ff mu y0 y1 y2 y3 s2 s3 t2 t3 0) = ((mu : ℂ) + e * I) * (y0 : ℂ) ^ 3 := by
      show ph (((mu : ℂ) + I) * (y0 : ℂ) ^ 3) = _; rw [map_mul, map_add, map_pow, hph.real, hph.real, hI]
    have F1 : ph (ff mu y0 y1 y2 y3 s2 s3 t2 t3 1) = (1 + e * I * mu) * (y1 : ℂ) ^ 3 := by
      show ph ((1 + I * (mu : ℂ)) * (y1 : ℂ) ^ 3) = _; rw [map_mul, map_add, map_mul, map_pow, map_one, hph.real, hph.real, hI]
    have F2 : ph (ff mu y0 y1 y2 y3 s2 s3 t2 t3 2) = ((s2 : ℂ) + e * I * mu * t2) * (y2 : ℂ) ^ 3 := by
      show ph (((s2 : ℂ) + I * (mu : ℂ) * (t2 : ℂ)) * (y2 : ℂ) ^ 3) = _
      rw [map_mul, map_add, map_mul, map_mul, map_pow, hph.real, hph.real, hph.real, hph.real, hI]
    have F3 : ph (ff mu y0 y1 y2 y3 s2 s3 t2 t3 3) = ((s3 : ℂ) + e * I * mu * t3) * (y3 : ℂ) ^ 3 := by
      show ph (((s3 : ℂ) + I * (mu : ℂ) * (t3 : ℂ)) * (y3 : ℂ) ^ 3) = _
      rw [map_mul, map_add, map_mul, map_mul, map_pow, hph.real, hph.real, hph.real, hph.real, hI]
    have hmuC : (mu : ℂ) = (nu : ℂ) ^ 3 := by rw [hmu]; push_cast; ring
    have hn5C : (n5 : ℂ) = (nu : ℂ) ^ 2 * n0 := by rw [hn5]; push_cast; ring
    have m0C : (m 0 : ℂ) = R * m 1 := by exact_mod_cast h0
    have m2C : (m 2 : ℂ) = l2 * m 1 := by exact_mod_cast h2
    have m3C : (m 3 : ℂ) = l3 * m 1 := by exact_mod_cast h3
    intro k
    unfold C127Asm.bBr
    fin_cases k
    · show (m 0 : ℂ) * ((n0 : ℂ) * D0 0 + (n5 : ℂ) * D5 0) / Z 0 = kap * (R : ℂ) * ph (ff mu y0 y1 y2 y3 s2 s3 t2 t3 0)
      rw [F0, mul_assoc]
      refine key 0 _ _ (by intro h; rw [h, mul_zero] at c0; norm_num at c0) ?_
      rw [hD.D00, hD.D50, m0C, hn5C, hmuC]
      linear_combination (-(R * m 1 * n0 * c * y0 * ((nu : ℂ) ^ 3 + e * I))) * c0
    · show (m 1 : ℂ) * ((n0 : ℂ) * D0 1 + (n5 : ℂ) * D5 1) / Z 1 = kap * ((1 : ℝ) : ℂ) * ph (ff mu y0 y1 y2 y3 s2 s3 t2 t3 1)
      rw [F1, mul_assoc, ofReal_one, one_mul]
      refine key 1 _ _ (ne_of e1) ?_
      rw [hD.D01, hD.D51, hn5C, hmuC]
      linear_combination (-(m 1 * n0 * c * y1 * (1 + e * I * (nu : ℂ) ^ 3))) * c1
    · show (m 2 : ℂ) * ((n0 : ℂ) * D0 2 + (n5 : ℂ) * D5 2) / Z 2 = kap * (l2 : ℂ) * ph (ff mu y0 y1 y2 y3 s2 s3 t2 t3 2)
      rw [F2, mul_assoc]
      refine key 2 _ _ (ne_of e2) ?_
      rw [hD.D02, hD.D52, m2C, hn5C, hmuC]
      linear_combination (-(l2 * m 1 * n0 * c * y2 * (s2 + e * I * (nu : ℂ) ^ 3 * t2))) * c2
    · show (m 3 : ℂ) * ((n0 : ℂ) * D0 3 + (n5 : ℂ) * D5 3) / Z 3 = kap * (l3 : ℂ) * ph (ff mu y0 y1 y2 y3 s2 s3 t2 t3 3)
      rw [F3, mul_assoc]
      refine key 3 _ _ (ne_of e3) ?_
      rw [hD.D03, hD.D53, m3C, hn5C, hmuC]
      linear_combination (-(l3 * m 1 * n0 * c * y3 * (s3 + e * I * (nu : ℂ) ^ 3 * t3))) * c3

end P32L

#print axioms P32L.t1_roots
#print axioms P32L.bBr_eq
