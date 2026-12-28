import PT.Prog

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option linter.deprecated false
set_option maxHeartbeats 1000000

/-! # PT.T1L (k40Tm4, 2026-12-23): packed Taylor evaluator, part 14: scalars and letters of the T1 program, independent of the layout -/

namespace PT

open Finset

/-- `c - x` in one step -/
theorem Rg.csub1 {y : Ly} {μ : ℕ → ℂ} (h : Mo y μ) {j q a b M : ℕ} {z : ℂ} (r : Rg y μ j q a b M z) {c J CJ i : ℕ} (hc : c < 2 ^ y.u) (hN : c < 2 * y.N) (hJ : J = i * (2 * y.N)) (hi : j ≤ i) (hCJ : CJ = c + J) :
    Rg y μ (1 + i) q (Nat.sub CJ a) (Nat.sub J b) (Nat.add c M) ((c : ℂ) / 2 ^ q - z) := by
  have := (Rg.cn h q hc hN).sub r hJ hi
  rw [hCJ]
  have e : Nat.sub (Nat.add 0 J) b = Nat.sub J b := by show 0 + J - _ = J - _; rw [zero_add]
  rw [e] at this
  exact this

/-! ## offset coded scalars -/

/-- the square of `lam = (x + i y) / 2^p` -/
theorem sq_sc {l1 l2 H Hm H2 cA : ℕ} (h1 : l1 ≤ 2 * H) (h2 : l2 ≤ 2 * H) (hH : H ≤ 2 ^ 20) (hHm : Hm + H = 2 ^ 64) (h3 : 2 * H ^ 2 ≤ H2) (h4 : H2 ≤ 2 ^ 62) (hcA : cA = H2 + 2 ^ 130) {c1 c2 : ℕ}
    (hc1 : c1 = s2r cA (Nat.add l1 Hm) (Nat.add l2 Hm)) (hc2 : c2 = s2i H2 (Nat.add l1 Hm) (Nat.add l2 Hm)) :
    ∃ x y : ℤ, (c1 : ℤ) = H2 + x ∧ (c2 : ℤ) = H2 + y ∧ c1 ≤ 2 ^ 64 ∧ c2 ≤ 2 ^ 64 ∧ Nat.add (adf c1 H2) (adf c2 H2) ≤ 4 * H ^ 2 ∧ x ^ 2 + y ^ 2 ≤ ((Nat.add (adf c1 H2) (adf c2 H2) : ℕ) : ℤ) ^ 2 ∧
      ((x : ℂ) + (y : ℂ) * Complex.I) = ((((l1 : ℤ) - H : ℤ) : ℂ) + (((l2 : ℤ) - H : ℤ) : ℂ) * Complex.I) ^ 2 := by
  have b1 := off_bd h1
  have b2 := off_bd h2
  have r1 := res_eq (l := l1) (H := H) (Hm := Hm) (x := (l1 : ℤ) - H) (by ring) hHm
  have r2 := res_eq (l := l2) (H := H) (Hm := Hm) (x := (l2 : ℤ) - H) (by ring) hHm
  generalize (l1 : ℤ) - H = x at b1 r1 ⊢
  generalize (l2 : ℤ) - H = y at b2 r2 ⊢
  have e1 := s2r_eq r1 r2 b1 b2 hH h3 h4 hcA
  have e2 := s2i_eq r1 r2 b1 b2 h3 h4
  rw [← hc1] at e1
  rw [← hc2] at e2
  have e2' : (c2 : ℤ) = H2 + 2 * x * y := e2
  have sx : x ^ 2 ≤ (H : ℤ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) b1 2
  have sy : y ^ 2 ≤ (H : ℤ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) b2 2
  have sxy : |x * y| ≤ (H : ℤ) ^ 2 := by rw [abs_mul, sq]; exact mul_le_mul b1 b2 (abs_nonneg _) (by positivity)
  have b3 : |x ^ 2 - y ^ 2| ≤ (H : ℤ) ^ 2 := abs_le.mpr ⟨by nlinarith [sq_nonneg x], by nlinarith [sq_nonneg y]⟩
  have b4 : |2 * x * y| ≤ 2 * (H : ℤ) ^ 2 := by rw [show 2 * x * y = 2 * (x * y) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]; linarith
  have h3' : 2 * (H : ℤ) ^ 2 ≤ H2 := by exact_mod_cast h3
  have h4' : (H2 : ℤ) ≤ 2 ^ 62 := by exact_mod_cast h4
  refine ⟨x ^ 2 - y ^ 2, 2 * x * y, e1, e2', ?_, ?_, ?_, adf2 e1 e2', ?_⟩
  · have := (abs_le.mp b3).2; have : (c1 : ℤ) ≤ ((2 ^ 64 : ℕ) : ℤ) := by push_cast; nlinarith [sq_nonneg (H : ℤ)]
    exact_mod_cast this
  · have := (abs_le.mp b4).2; have : (c2 : ℤ) ≤ ((2 ^ 64 : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  · show adf c1 H2 + adf c2 H2 ≤ _
    rw [adf_eq e1, adf_eq e2']
    have : ((x ^ 2 - y ^ 2).natAbs + (2 * x * y).natAbs : ℤ) ≤ 4 * (H : ℤ) ^ 2 := by rw [← Int.abs_eq_natAbs, ← Int.abs_eq_natAbs]; nlinarith [sq_nonneg (H : ℤ)]
    exact_mod_cast this
  · push_cast; linear_combination (-(y : ℂ) ^ 2) * Complex.I_sq

/-- the cube -/
theorem cb_sc {l1 l2 H Hm H3 : ℕ} (h1 : l1 ≤ 2 * H) (h2 : l2 ≤ 2 * H) (hH : H ≤ 2 ^ 20) (hHm : Hm + H = 2 ^ 64) (h3 : 3 * H ^ 3 ≤ H3) (h4 : H3 ≤ 2 ^ 62) {c1 c2 : ℕ}
    (hc1 : c1 = s3r H3 (Nat.add l1 Hm) (Nat.mul (Nat.add l1 Hm) (Nat.add l1 Hm)) (Nat.mul (Nat.add l2 Hm) (Nat.add l2 Hm))) (hc2 : c2 = s3i H3 (Nat.add l2 Hm) (Nat.mul (Nat.add l1 Hm) (Nat.add l1 Hm)) (Nat.mul (Nat.add l2 Hm) (Nat.add l2 Hm))) :
    ∃ x y : ℤ, (c1 : ℤ) = H3 + x ∧ (c2 : ℤ) = H3 + y ∧ c1 ≤ 2 ^ 64 ∧ c2 ≤ 2 ^ 64 ∧ Nat.add (adf c1 H3) (adf c2 H3) ≤ 6 * H ^ 3 ∧ x ^ 2 + y ^ 2 ≤ ((Nat.add (adf c1 H3) (adf c2 H3) : ℕ) : ℤ) ^ 2 ∧
      ((x : ℂ) + (y : ℂ) * Complex.I) = ((((l1 : ℤ) - H : ℤ) : ℂ) + (((l2 : ℤ) - H : ℤ) : ℂ) * Complex.I) ^ 3 := by
  have b1 := off_bd h1
  have b2 := off_bd h2
  have r1 := res_eq (l := l1) (H := H) (Hm := Hm) (x := (l1 : ℤ) - H) (by ring) hHm
  have r2 := res_eq (l := l2) (H := H) (Hm := Hm) (x := (l2 : ℤ) - H) (by ring) hHm
  generalize (l1 : ℤ) - H = x at b1 r1 ⊢
  generalize (l2 : ℤ) - H = y at b2 r2 ⊢
  have e1 := s3r_eq r1 r2 b1 b2 hH h3 h4
  have e2 := s3i_eq r1 r2 b1 b2 hH h3 h4
  rw [← hc1] at e1
  rw [← hc2] at e2
  have b3 := cube_bd b1 b2
  have b4 : |y * (3 * x ^ 2 - y ^ 2)| ≤ 3 * (H : ℤ) ^ 3 := by
    have := cube_bd b2 b1
    rwa [show y * (3 * x ^ 2 - y ^ 2) = -(y * (y ^ 2 - 3 * x ^ 2)) by ring, abs_neg]
  have h3' : 3 * (H : ℤ) ^ 3 ≤ H3 := by exact_mod_cast h3
  have h4' : (H3 : ℤ) ≤ 2 ^ 62 := by exact_mod_cast h4
  refine ⟨x * (x ^ 2 - 3 * y ^ 2), y * (3 * x ^ 2 - y ^ 2), e1, e2, ?_, ?_, ?_, adf2 e1 e2, ?_⟩
  · have := (abs_le.mp b3).2; have : (c1 : ℤ) ≤ ((2 ^ 64 : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  · have := (abs_le.mp b4).2; have : (c2 : ℤ) ≤ ((2 ^ 64 : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  · show adf c1 H3 + adf c2 H3 ≤ _
    rw [adf_eq e1, adf_eq e2]
    have : ((x * (x ^ 2 - 3 * y ^ 2)).natAbs + (y * (3 * x ^ 2 - y ^ 2)).natAbs : ℤ) ≤ 6 * (H : ℤ) ^ 3 := by rw [← Int.abs_eq_natAbs, ← Int.abs_eq_natAbs]; linarith
    exact_mod_cast this
  · push_cast; linear_combination (-3 * (x : ℂ) * y ^ 2 - (y : ℂ) ^ 3 * Complex.I) * Complex.I_sq

/-! ## the letters with their remainders -/

theorem cb_le {η : ℂ} (h : ‖η‖ ≤ 3 / 4) : ‖cb η‖ ≤ 5 / 4 := by
  have h1 : ‖cb η‖ ^ 3 ≤ 7 / 4 := by
    rw [← norm_pow, cb_cb]; refine (norm_add_le _ _).trans ?_; rw [norm_one]; linarith
  by_contra h2
  rw [not_le] at h2
  have := pow_lt_pow_left₀ h2 (by norm_num) (n := 3) (by norm_num)
  norm_num at this; linarith

/-- the third letter: `v = c0 V` with `V` near `81 + 27 η - η^2 (9 - 5 η)` -/
theorem vslack {η lam c0 v : ℂ} {E : ℕ} (hE : E ≤ 50331648) (hη : ‖η‖ * 2 ^ 26 ≤ E) (hv : lam * v = cb η) (hc : ‖81 * (c0 * lam) - 1‖ ≤ 1 / 2 ^ 24) :
    ∃ V : ℂ, v = c0 * V ∧ ‖V - (81 + 27 * η - η * η * (9 - 5 * η))‖ * 2 ^ 26 ≤ tv E := by
  have hE' : (E : ℝ) ≤ 50331648 := by exact_mod_cast hE
  have he : ‖η‖ ≤ (E : ℝ) / 2 ^ 26 := by rw [le_div_iff₀ (by positivity)]; exact hη
  have he4 : (E : ℝ) / 2 ^ 26 ≤ 3 / 4 := by rw [div_le_iff₀ (by positivity)]; norm_num; linarith
  have n1 : (99 / 100 : ℝ) ≤ ‖81 * (c0 * lam)‖ := by
    have k := norm_sub_norm_le (1 : ℂ) (1 - 81 * (c0 * lam))
    rw [sub_sub_cancel, norm_one, norm_sub_rev] at k
    have : (1 : ℝ) / 2 ^ 24 ≤ 1 / 100 := by norm_num
    linarith
  have hcl : c0 * lam ≠ 0 := fun h => by rw [h] at n1; norm_num at n1
  have hc0 : c0 ≠ 0 := left_ne_zero_of_mul hcl
  have hl : lam ≠ 0 := right_ne_zero_of_mul hcl
  refine ⟨v / c0, by field_simp, ?_⟩
  have s1 := cb_ser he he4
  have s2 := cb_le (he.trans he4)
  have s3 := tv_ge hE
  have e1 : v / c0 - (81 + 27 * η - η * η * (9 - 5 * η)) = 81 * (cb η - (81 + η * (27 - η * (9 - 5 * η))) / 81) - cb η * ((81 * (c0 * lam) - 1) / (c0 * lam)) := by
    have : v = cb η / lam := by rw [← hv]; field_simp
    rw [this]; field_simp; ring
  have e2 : ‖(81 * (c0 * lam) - 1) / (c0 * lam)‖ ≤ 82 / 2 ^ 24 := by
    have : (81 * (c0 * lam) - 1) / (c0 * lam) = 81 * ((81 * (c0 * lam) - 1) / (81 * (c0 * lam))) := by field_simp
    rw [this, norm_mul, norm_div]
    have k : ‖81 * (c0 * lam) - 1‖ / ‖81 * (c0 * lam)‖ ≤ (1 / 2 ^ 24) / (99 / 100) := div_le_div₀ (by positivity) hc (by norm_num) n1
    have : ‖(81 : ℂ)‖ = 81 := by norm_num
    rw [this]; norm_num at k ⊢; linarith
  rw [e1]
  have k1 : ‖81 * (cb η - (81 + η * (27 - η * (9 - 5 * η))) / 81)‖ ≤ 10 / 3 * ((E : ℝ) / 2 ^ 26) ^ 4 / (1 - (E : ℝ) / 2 ^ 26) := by
    rw [norm_mul, show ‖(81 : ℂ)‖ = 81 by norm_num]
    calc (81 : ℝ) * _ ≤ 81 * (10 / 243 * ((E : ℝ) / 2 ^ 26) ^ 4 / (1 - (E : ℝ) / 2 ^ 26)) := mul_le_mul_of_nonneg_left s1 (by norm_num)
      _ = _ := by ring
  have k2 : ‖cb η * ((81 * (c0 * lam) - 1) / (c0 * lam))‖ ≤ 5 / 4 * (82 / 2 ^ 24) := by rw [norm_mul]; exact mul_le_mul s2 e2 (norm_nonneg _) (by norm_num)
  have k3 := (norm_sub_le (81 * (cb η - (81 + η * (27 - η * (9 - 5 * η))) / 81)) (cb η * ((81 * (c0 * lam) - 1) / (c0 * lam)))).trans (add_le_add k1 k2)
  have k4 := mul_le_mul_of_nonneg_right k3 (show (0 : ℝ) ≤ 2 ^ 26 by positivity)
  refine k4.trans (le_trans (le_of_eq_of_le (add_mul _ _ _) (add_le_add_right ?_ _)) s3)
  norm_num

/-- the letters of the edges: `(1 + η)^(-3/2)` near `(16 - 24 η + η^2 (30 - 35 η)) / 16` -/
theorem kslack {η : ℂ} {E : ℕ} (hE : E ≤ 201326592) (hη : ‖η‖ * 2 ^ 28 ≤ E) : ‖ih η ^ 3 - (16 - 24 * η + η * η * (30 - 35 * η)) / 16‖ * 2 ^ 32 ≤ tk E := by
  have hE' : (E : ℝ) ≤ 201326592 := by exact_mod_cast hE
  have he : ‖η‖ ≤ (E : ℝ) / 2 ^ 28 := by rw [le_div_iff₀ (by positivity)]; exact hη
  have he4 : (E : ℝ) / 2 ^ 28 ≤ 3 / 4 := by rw [div_le_iff₀ (by positivity)]; norm_num; linarith
  have s1 := ih3_ser he he4
  rw [show (16 - 24 * η + η * η * (30 - 35 * η)) / 16 = 1 - η * (24 - η * (30 - 35 * η)) / 16 by ring]
  exact (mul_le_mul_of_nonneg_right s1 (by positivity)).trans (tk_ge hE)

theorem small34 {η : ℂ} {E q : ℕ} (hη : ‖η‖ * 2 ^ q ≤ E) (hE : 4 * E ≤ 3 * 2 ^ q) : ‖η‖ ≤ 3 / 4 := by
  have : (4 : ℝ) * E ≤ 3 * 2 ^ q := by exact_mod_cast hE
  have hp : (0 : ℝ) < 2 ^ q := by positivity
  have : ‖η‖ * 2 ^ q ≤ 3 / 4 * 2 ^ q := by linarith
  exact le_of_mul_le_mul_right this hp

theorem D_pos {D : ℕ} {x y : ℤ} (hD : (D : ℤ) = 81 * (x ^ 2 + y ^ 2)) (h : ¬(x = 0 ∧ y = 0)) : 0 < D := by
  have s1 := sq_nonneg x
  have s2 := sq_nonneg y
  rcases Nat.eq_zero_or_pos D with h0 | h0
  · exfalso
    rw [h0] at hD
    push_cast at hD
    exact h ⟨(pow_eq_zero_iff two_ne_zero).mp (by linarith : x ^ 2 = 0), (pow_eq_zero_iff two_ne_zero).mp (by linarith : y ^ 2 = 0)⟩
  · exact h0

end PT
#print axioms PT.sq_sc
#print axioms PT.cb_sc
#print axioms PT.vslack
#print axioms PT.kslack
