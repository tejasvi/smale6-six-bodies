import Q2SM.CloseW1

set_option autoImplicit false
set_option exponentiation.threshold 5000
set_option linter.all false
set_option maxHeartbeats 3200000

/-!
# Q2SM.IncV2 (pmQ2cells1, 2026-12-24; INPUT 3, hD, chart sml from sigma = 0): **THE INCLUSION OF `Q2SM.IncV1` ON A GRID OF SMALLER BOXES**

The same comparison of coefficients on the boxes of a grid of the normalized parameters (every letter is again affine there, integers over the scale `N = 2^64 2^s`): the radii of the new letters come out close to the true ones.
* `Inc2.cube_near2` (sharper), `Inc2.cubB`, **`Inc2.cub_ok`**, `Inc2.ratB`, **`Inc2.rat_ok`** (scale `N`);  `SB`, `shL`, `val_shL`: a small box;  `grid1`: the boxes of a grid cover;
* `incB`, `incV2`, **`gset_subV2`**: `GSet cls L ⊆ GSetV cls (newV L ..)`;  **`inKW_ofV2`**.
Standard axioms only. -/

namespace Q2SM

open C143L1

namespace Inc2

open Inc

theorem cube_near2 {S z : ℂ} {m d e0 e : ℝ} (hm : 0 < m) (hS : m ≤ ‖S‖) (hd : ‖S ^ 3 - z‖ ≤ d) (h8 : 4 * d ≤ m ^ 3) (e00 : 0 ≤ e0) (he0 : 2 * d ≤ 5 * e0 * m ^ 2) (h5 : 5 * e0 ≤ m) (he : d + e * (3 * e0 * m + e0 ^ 2) ≤ 3 * e * m ^ 2) : ∃ t : ℂ, t ^ 3 = z ∧ ‖t - S‖ ≤ e := by
  have S0 : 0 < ‖S‖ := lt_of_lt_of_le hm hS
  have hS0 : S ≠ 0 := norm_pos_iff.mp S0
  have d0 : 0 ≤ d := (norm_nonneg _).trans hd
  have m3 : m ^ 3 ≤ ‖S‖ ^ 3 := pow_le_pow_left₀ hm.le hS 3
  have m2 : m ^ 2 ≤ ‖S‖ ^ 2 := pow_le_pow_left₀ hm.le hS 2
  have e1 : z / S ^ 3 - 1 = -(S ^ 3 - z) / S ^ 3 := by field_simp; ring
  have n1 : ‖z / S ^ 3 - 1‖ = ‖S ^ 3 - z‖ / ‖S‖ ^ 3 := by rw [e1, norm_div, norm_neg, norm_pow]
  have h1 : ‖z / S ^ 3 - 1‖ ≤ 1 / 4 := by rw [n1, div_le_iff₀ (by positivity)]; linarith
  obtain ⟨u, hu, h2⟩ := cube_one h1
  refine ⟨S * u, by rw [mul_pow, hu]; field_simp, ?_⟩
  have e2 : S * u - S = S * (u - 1) := by ring
  rw [e2, norm_mul]
  obtain ⟨v, hv⟩ : ∃ v : ℂ, v = u - 1 := ⟨_, rfl⟩
  rw [← hv] at h2 ⊢
  have hv0 := norm_nonneg v
  have r1 : ‖S‖ * ‖v‖ ≤ e0 := by
    have h3 : ‖S‖ * ‖v‖ ≤ 2 / 5 * (‖S ^ 3 - z‖ / ‖S‖ ^ 2) := by
      calc ‖S‖ * ‖v‖ ≤ ‖S‖ * (2 / 5 * ‖z / S ^ 3 - 1‖) := mul_le_mul_of_nonneg_left h2 S0.le
        _ = 2 / 5 * (‖S ^ 3 - z‖ / ‖S‖ ^ 2) := by rw [n1]; field_simp
    have h4 : ‖S ^ 3 - z‖ / ‖S‖ ^ 2 ≤ d / m ^ 2 := div_le_div₀ d0 hd (by positivity) m2
    have h6 : d / m ^ 2 ≤ 5 / 2 * e0 := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  have lo : 3 - 3 * ‖v‖ - ‖v‖ * ‖v‖ ≤ ‖3 + 3 * v + v * v‖ := by
    have k : ‖(3 : ℂ)‖ ≤ ‖3 + 3 * v + v * v‖ + ‖3 * v + v * v‖ := by
      have : (3 : ℂ) = (3 + 3 * v + v * v) - (3 * v + v * v) := by ring
      calc ‖(3 : ℂ)‖ = ‖(3 + 3 * v + v * v) - (3 * v + v * v)‖ := by rw [← this]
        _ ≤ _ := norm_sub_le _ _
    have k2 : ‖3 * v + v * v‖ ≤ 3 * ‖v‖ + ‖v‖ * ‖v‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]; norm_num
    have k3 : ‖(3 : ℂ)‖ = 3 := by norm_num
    linarith
  have key : ‖S‖ ^ 3 * (‖v‖ * ‖3 + 3 * v + v * v‖) ≤ d := by
    have e3 : S ^ 3 * (v * (3 + 3 * v + v * v)) = z - S ^ 3 := by
      have : v * (3 + 3 * v + v * v) = u ^ 3 - 1 := by rw [hv]; ring
      rw [this, hu]; field_simp
    have := congrArg norm e3
    rw [norm_mul, norm_mul, norm_pow, norm_sub_rev z] at this
    rw [this]; exact hd
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ‖S‖ * ‖v‖ := ⟨_, rfl⟩
  rw [← hX] at r1 ⊢
  have X0 : 0 ≤ X := by rw [hX]; positivity
  have a1 : X * (3 * ‖S‖ ^ 2 - 3 * ‖S‖ * X - X ^ 2) ≤ d := by
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left lo hv0) (by positivity : 0 ≤ ‖S‖ ^ 3)).trans key)
    rw [hX]; ring
  have a2 : 3 * m ^ 2 - 3 * m * e0 - e0 ^ 2 ≤ 3 * ‖S‖ ^ 2 - 3 * ‖S‖ * X - X ^ 2 := by
    have b1 : 3 * ‖S‖ * X ≤ 3 * ‖S‖ * e0 := mul_le_mul_of_nonneg_left r1 (by positivity)
    have b2 : X ^ 2 ≤ e0 ^ 2 := pow_le_pow_left₀ X0 r1 2
    have b3 : 0 ≤ (‖S‖ - m) * (‖S‖ + m - e0) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have F : 0 < 3 * m ^ 2 - 3 * m * e0 - e0 ^ 2 := by nlinarith
  have g1 : X * (3 * m ^ 2 - 3 * m * e0 - e0 ^ 2) ≤ d := (mul_le_mul_of_nonneg_left a2 X0).trans a1
  have g2 : d ≤ e * (3 * m ^ 2 - 3 * m * e0 - e0 ^ 2) := by linarith
  exact le_of_mul_le_mul_right (g1.trans g2) F

/-! ## the cube root of a letter -/

/-- numbers: lower bound of `|U0|`, upper bounds of `|U0| .. |U3|`, the four coefficients of `2 U^3 - 2^129 F` after `y^2 = 1/2 + ..`, `d`, `e` -/
def cubB (N : ℕ) (F U : Lt) (rf m0 u0 u1 u2 u3 n0 n1 n2 n3 d e0 e : ℕ) : Bool :=
  lb (Inc.c0 U) m0 && nb (Inc.c0 U) u0 && nb (Inc.c1 U) u1 && nb (Inc.c2 U) u2 && nb (Inc.c3 U) u3 &&
  nb (az (az (sz 2 (mz (mz (Inc.c0 U) (Inc.c0 U)) (Inc.c0 U))) (sz 3 (mz (Inc.c0 U) (az (az (mz (Inc.c1 U) (Inc.c1 U)) (mz (Inc.c2 U) (Inc.c2 U))) (mz (Inc.c3 U) (Inc.c3 U)))))) (sz (-(2 * (N : ℤ) ^ 2)) (Inc.c0 F))) n0 &&
  nb (az (sz 3 (mz (mz (Inc.c0 U) (Inc.c0 U)) (Inc.c1 U))) (sz (-((N : ℤ) ^ 2)) (Inc.c1 F))) n1 && nb (az (sz 3 (mz (mz (Inc.c0 U) (Inc.c0 U)) (Inc.c2 U))) (sz (-((N : ℤ) ^ 2)) (Inc.c2 F))) n2 && nb (az (sz 3 (mz (mz (Inc.c0 U) (Inc.c0 U)) (Inc.c3 U))) (sz (-((N : ℤ) ^ 2)) (Inc.c3 F))) n3 &&
  decide (n0 + 2 * (n1 + n2 + n3) + 3 * u0 * (u1 * u1 + u2 * u2 + u3 * u3) + 12 * u0 * (u1 * u2 + u1 * u3 + u2 * u3) + 2 * (u1 + u2 + u3) ^ 3 + 2 * N ^ 2 * rf ≤ 2 * d ∧ u1 + u2 + u3 < m0 ∧
    4 * d ≤ (m0 - (u1 + u2 + u3)) ^ 3 ∧ 2 * d ≤ 5 * e0 * (m0 - (u1 + u2 + u3)) ^ 2 ∧ 5 * e0 ≤ m0 - (u1 + u2 + u3) ∧ d + e * (3 * e0 * (m0 - (u1 + u2 + u3)) + e0 ^ 2) ≤ 3 * e * (m0 - (u1 + u2 + u3)) ^ 2 ∧ 0 < N)

theorem cub_ok {N : ℕ} {F U : Lt} {rf m0 u0 u1 u2 u3 n0 n1 n2 n3 d e0 e : ℕ} (hb : cubB N F U rf m0 u0 u1 u2 u3 n0 n1 n2 n3 d e0 e = true) {y : ℕ → ℝ} (hy : ∀ i, |y i| ≤ 1) {f : ℂ} (hf : ‖(N : ℂ) * f - val F y‖ ≤ (rf : ℝ)) :
    ∃ u : ℂ, u ^ 3 = f ∧ ‖(N : ℂ) * u - val U y‖ ≤ (e : ℝ) := by
  unfold cubB at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h0'⟩, h1⟩, h2⟩, h3⟩, k0⟩, k1⟩, k2⟩, k3⟩, ⟨g1, g2, g3, g4, g5, g6, g7⟩⟩ := hb
  have v := var_le hy h1 h2 h3
  have K0 := nb_ok k0; have K1 := nb_ok k1; have K2 := nb_ok k2; have K3 := nb_ok k3
  have U0 := nb_ok h0'; have U1 := nb_ok h1; have U2 := nb_ok h2; have U3 := nb_ok h3
  simp only [zC_az, zC_sz, zC_mz] at K0 K1 K2 K3
  obtain ⟨a0, ha0⟩ : ∃ a0, a0 = zC (Inc.c0 U) := ⟨_, rfl⟩
  obtain ⟨a1, ha1⟩ : ∃ a1, a1 = zC (Inc.c1 U) := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ a2, a2 = zC (Inc.c2 U) := ⟨_, rfl⟩
  obtain ⟨a3, ha3⟩ : ∃ a3, a3 = zC (Inc.c3 U) := ⟨_, rfl⟩
  rw [← ha0, ← ha1, ← ha2, ← ha3] at K0
  rw [← ha0, ← ha1] at K1
  rw [← ha0, ← ha2] at K2
  rw [← ha0, ← ha3] at K3
  rw [← ha0] at U0; rw [← ha1] at U1; rw [← ha2] at U2; rw [← ha3] at U3
  have sq (t : ℝ) (ht : |t| ≤ 1) : |2 * t ^ 2 - 1| ≤ 1 := by
    obtain ⟨p, q⟩ := abs_le.mp ht
    rw [abs_le]; constructor <;> nlinarith
  have pr (s t : ℝ) (hs : |s| ≤ 1) (ht : |t| ≤ 1) : |s * t| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ hs (abs_nonneg _) ht
  have hu0 : (0 : ℝ) ≤ u0 := Nat.cast_nonneg _
  have hu1 : (0 : ℝ) ≤ u1 := Nat.cast_nonneg _
  have hu2 : (0 : ℝ) ≤ u2 := Nat.cast_nonneg _
  have hu3 : (0 : ℝ) ≤ u3 := Nat.cast_nonneg _
  have nm (a b c : ℂ) (p q r : ℝ) (hp : ‖a‖ ≤ p) (hq : ‖b‖ ≤ q) (hr : ‖c‖ ≤ r) (p0 : 0 ≤ p) (q0 : 0 ≤ q) : ‖a * (b * c)‖ ≤ p * (q * r) := by
    rw [norm_mul, norm_mul]; exact mul_le_mul hp (mul_le_mul hq hr (norm_nonneg _) q0) (by positivity) p0
  have eU : val U y = a0 + ((y 0 : ℂ) * a1 + (y 1 : ℂ) * a2 + (y 2 : ℂ) * a3) := by rw [ha0, ha1, ha2, ha3]; unfold val; ring
  have cu : ‖(y 0 : ℂ) * a1 + (y 1 : ℂ) * a2 + (y 2 : ℂ) * a3‖ ≤ (u1 : ℝ) + u2 + u3 := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (yb (hy 0) U1) (yb (hy 1) U2))) (yb (hy 2) U3))
  have big : ‖2 * (val U y ^ 3 - (N : ℂ) ^ 2 * val F y)‖ ≤ (n0 : ℝ) + 2 * (n1 + n2 + n3) + 3 * u0 * (u1 * u1 + u2 * u2 + u3 * u3) + 12 * u0 * (u1 * u2 + u1 * u3 + u2 * u3) + 2 * (u1 + u2 + u3) ^ 3 := by
    have e : 2 * (val U y ^ 3 - (N : ℂ) ^ 2 * val F y) =
        ((((2 : ℤ) : ℂ) * (a0 * a0 * a0) + ((3 : ℤ) : ℂ) * (a0 * (a1 * a1 + a2 * a2 + a3 * a3)) + ((-(2 * (N : ℤ) ^ 2) : ℤ) : ℂ) * zC (Inc.c0 F)) + ((2 : ℕ) : ℂ) * ((y 0 : ℂ) * (((3 : ℤ) : ℂ) * (a0 * a0 * a1) + ((-((N : ℤ) ^ 2) : ℤ) : ℂ) * zC (Inc.c1 F)) + (y 1 : ℂ) * (((3 : ℤ) : ℂ) * (a0 * a0 * a2) + ((-((N : ℤ) ^ 2) : ℤ) : ℂ) * zC (Inc.c2 F)) + (y 2 : ℂ) * (((3 : ℤ) : ℂ) * (a0 * a0 * a3) + ((-((N : ℤ) ^ 2) : ℤ) : ℂ) * zC (Inc.c3 F)))) +
        ((3 : ℕ) : ℂ) * (((2 * y 0 ^ 2 - 1 : ℝ) : ℂ) * (a0 * (a1 * a1)) + ((2 * y 1 ^ 2 - 1 : ℝ) : ℂ) * (a0 * (a2 * a2)) + ((2 * y 2 ^ 2 - 1 : ℝ) : ℂ) * (a0 * (a3 * a3))) +
        ((12 : ℕ) : ℂ) * (((y 0 * y 1 : ℝ) : ℂ) * (a0 * (a1 * a2)) + ((y 0 * y 2 : ℝ) : ℂ) * (a0 * (a1 * a3)) + ((y 1 * y 2 : ℝ) : ℂ) * (a0 * (a2 * a3))) + ((2 : ℕ) : ℂ) * ((y 0 : ℂ) * a1 + (y 1 : ℂ) * a2 + (y 2 : ℂ) * a3) ^ 3 := by
      rw [eU]; unfold val; push_cast; ring
    rw [e]
    have t2 (z : ℂ) (n : ℝ) (h : ‖z‖ ≤ n) (k : ℕ) : ‖(k : ℂ) * z‖ ≤ (k : ℝ) * n := by rw [norm_mul, Complex.norm_natCast]; exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    have tri (a b c : ℂ) (p q r : ℝ) (hp : ‖a‖ ≤ p) (hq : ‖b‖ ≤ q) (hr : ‖c‖ ≤ r) : ‖a + b + c‖ ≤ p + q + r := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hp hq)) hr)
    have A := t2 _ _ (tri _ _ _ _ _ _ (yb (hy 0) K1) (yb (hy 1) K2) (yb (hy 2) K3)) 2
    have B := t2 _ _ (tri _ _ _ _ _ _ (yb (sq _ (hy 0)) (nm a0 a1 a1 _ _ _ U0 U1 U1 hu0 hu1)) (yb (sq _ (hy 1)) (nm a0 a2 a2 _ _ _ U0 U2 U2 hu0 hu2)) (yb (sq _ (hy 2)) (nm a0 a3 a3 _ _ _ U0 U3 U3 hu0 hu3))) 3
    have C := t2 _ _ (tri _ _ _ _ _ _ (yb (pr _ _ (hy 0) (hy 1)) (nm a0 a1 a2 _ _ _ U0 U1 U2 hu0 hu1)) (yb (pr _ _ (hy 0) (hy 2)) (nm a0 a1 a3 _ _ _ U0 U1 U3 hu0 hu1)) (yb (pr _ _ (hy 1) (hy 2)) (nm a0 a2 a3 _ _ _ U0 U2 U3 hu0 hu2))) 12
    have D := t2 _ _ (show ‖((y 0 : ℂ) * a1 + (y 1 : ℂ) * a2 + (y 2 : ℂ) * a3) ^ 3‖ ≤ ((u1 : ℝ) + u2 + u3) ^ 3 by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) cu 3) 2
    refine (add4 ((norm_add_le _ _).trans (add_le_add K0 A)) B C D).trans (le_of_eq ?_)
    push_cast; ring
  have G1 : (n0 : ℝ) + 2 * (n1 + n2 + n3) + 3 * u0 * (u1 * u1 + u2 * u2 + u3 * u3) + 12 * u0 * (u1 * u2 + u1 * u3 + u2 * u3) + 2 * (u1 + u2 + u3) ^ 3 + 2 * (N : ℝ) ^ 2 * rf ≤ 2 * d := by exact_mod_cast g1
  have hS3 : ‖val U y ^ 3 - (N : ℂ) ^ 2 * ((N : ℂ) * f)‖ ≤ (d : ℝ) := by
    have e : val U y ^ 3 - (N : ℂ) ^ 2 * ((N : ℂ) * f) = (val U y ^ 3 - (N : ℂ) ^ 2 * val F y) - (N : ℂ) ^ 2 * ((N : ℂ) * f - val F y) := by ring
    have n2' : ‖(2 : ℂ) * (val U y ^ 3 - (N : ℂ) ^ 2 * val F y)‖ = 2 * ‖val U y ^ 3 - (N : ℂ) ^ 2 * val F y‖ := by rw [norm_mul]; norm_num
    have n128 : ‖((N : ℂ) ^ 2) * ((N : ℂ) * f - val F y)‖ ≤ (N : ℝ) ^ 2 * rf := by rw [norm_mul, norm_pow, Complex.norm_natCast]; exact mul_le_mul_of_nonneg_left hf (by positivity)
    rw [n2'] at big
    rw [e]; refine (norm_sub_le _ _).trans ?_
    linarith
  have em : ((m0 - (u1 + u2 + u3) : ℕ) : ℝ) = (m0 : ℝ) - (u1 + u2 + u3) := by rw [Nat.cast_sub g2.le]; push_cast; ring
  have mp : (0 : ℝ) < ((m0 - (u1 + u2 + u3) : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt g2
  have hm : ((m0 - (u1 + u2 + u3) : ℕ) : ℝ) ≤ ‖val U y‖ := by
    have l := lb_ok h0
    have := norm_sub_norm_le (zC (Inc.c0 U)) (val U y)
    rw [norm_sub_rev] at this
    rw [em]; linarith
  obtain ⟨t, ht, hte⟩ := cube_near2 mp hm hS3 (by exact_mod_cast g3) (e0 := (e0 : ℝ)) (e := (e : ℝ)) (Nat.cast_nonneg _) (by exact_mod_cast g4) (by exact_mod_cast g5) (by exact_mod_cast g6)
  have N0 : (N : ℂ) ≠ 0 := by exact_mod_cast g7.ne'
  refine ⟨t / (N : ℂ), ?_, ?_⟩
  · rw [div_pow, ht]; field_simp
  · rw [mul_div_cancel₀ _ N0]; exact hte

/-! ## the quotient of two letters -/

/-- numbers: lower bound of `|F0|`, upper bounds of `|F1| .. |F3|`, `|Q0| .. |Q3|`, the four coefficients of `2^64 X - Q F`;  `R`: radius of the quotient -/
def ratB (N : ℕ) (X F Q : Lt) (rx rf R m0 f1 f2 f3 q0 q1 q2 q3 n0 n1 n2 n3 : ℕ) : Bool :=
  lb (Inc.c0 F) m0 && nb (Inc.c1 F) f1 && nb (Inc.c2 F) f2 && nb (Inc.c3 F) f3 && nb (Inc.c0 Q) q0 && nb (Inc.c1 Q) q1 && nb (Inc.c2 Q) q2 && nb (Inc.c3 Q) q3 &&
  nb (az (sz (N : ℤ) (Inc.c0 X)) (sz (-1) (mz (Inc.c0 Q) (Inc.c0 F)))) n0 && nb (az (sz (N : ℤ) (Inc.c1 X)) (sz (-1) (az (mz (Inc.c0 Q) (Inc.c1 F)) (mz (Inc.c1 Q) (Inc.c0 F))))) n1 &&
  nb (az (sz (N : ℤ) (Inc.c2 X)) (sz (-1) (az (mz (Inc.c0 Q) (Inc.c2 F)) (mz (Inc.c2 Q) (Inc.c0 F))))) n2 && nb (az (sz (N : ℤ) (Inc.c3 X)) (sz (-1) (az (mz (Inc.c0 Q) (Inc.c3 F)) (mz (Inc.c3 Q) (Inc.c0 F))))) n3 &&
  decide (f1 + f2 + f3 + rf < m0 ∧ N * rx + (n0 + n1 + n2 + n3) + (q1 + q2 + q3) * (f1 + f2 + f3) + (q0 + (q1 + q2 + q3)) * rf ≤ R * (m0 - (f1 + f2 + f3 + rf)))

theorem rat_ok {N : ℕ} {X F Q : Lt} {rx rf R m0 f1 f2 f3 q0 q1 q2 q3 n0 n1 n2 n3 : ℕ} (hb : ratB N X F Q rx rf R m0 f1 f2 f3 q0 q1 q2 q3 n0 n1 n2 n3 = true) {y : ℕ → ℝ} (hy : ∀ i, |y i| ≤ 1) {x f : ℂ} (hx : ‖(N : ℂ) * x - val X y‖ ≤ (rx : ℝ))
    (hf : ‖(N : ℂ) * f - val F y‖ ≤ (rf : ℝ)) : f ≠ 0 ∧ ‖(N : ℂ) * (x / f) - val Q y‖ ≤ (R : ℝ) := by
  unfold ratB at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, l0⟩, l1⟩, l2⟩, l3⟩, k0⟩, k1⟩, k2⟩, k3⟩, ⟨g1, g2⟩⟩ := hb
  have vF := var_le hy h1 h2 h3
  have vQ := var_le hy l1 l2 l3
  have L0 := nb_ok l0
  have K0 := nb_ok k0; have K1 := nb_ok k1; have K2 := nb_ok k2; have K3 := nb_ok k3
  simp only [zC_az, zC_sz, zC_mz] at K0 K1 K2 K3
  have em : ((m0 - (f1 + f2 + f3 + rf) : ℕ) : ℝ) = (m0 : ℝ) - (f1 + f2 + f3 + rf) := by rw [Nat.cast_sub g1.le]; push_cast; ring
  have mp : (0 : ℝ) < ((m0 - (f1 + f2 + f3 + rf) : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt g1
  have hm : ((m0 - (f1 + f2 + f3 + rf) : ℕ) : ℝ) ≤ ‖(N : ℂ) * f‖ := by
    have l := lb_ok h0
    have a := norm_sub_norm_le (zC (Inc.c0 F)) (val F y)
    rw [norm_sub_rev] at a
    have b := norm_sub_norm_le (val F y) ((N : ℂ) * f)
    rw [norm_sub_rev] at b
    rw [em]; linarith
  have fp := lt_of_lt_of_le mp hm
  have f0 : f ≠ 0 := by rintro rfl; rw [mul_zero, norm_zero] at fp; exact lt_irrefl _ fp
  refine ⟨f0, ?_⟩
  have sQ : ‖val Q y‖ ≤ (q0 : ℝ) + (q1 + q2 + q3) := by
    have : val Q y = zC (Inc.c0 Q) + (val Q y - zC (Inc.c0 Q)) := by ring
    rw [this]; exact (norm_add_le _ _).trans (by linarith)
  have mid : ‖(N : ℂ) * val X y - val Q y * val F y‖ ≤ (n0 : ℝ) + n1 + n2 + n3 + (q1 + q2 + q3) * (f1 + f2 + f3) := by
    have e : (N : ℂ) * val X y - val Q y * val F y = ((((N : ℤ) : ℂ) * zC (Inc.c0 X) + ((-1 : ℤ) : ℂ) * (zC (Inc.c0 Q) * zC (Inc.c0 F))) + (y 0 : ℂ) * (((N : ℤ) : ℂ) * zC (Inc.c1 X) + ((-1 : ℤ) : ℂ) * (zC (Inc.c0 Q) * zC (Inc.c1 F) + zC (Inc.c1 Q) * zC (Inc.c0 F))) +
        (y 1 : ℂ) * (((N : ℤ) : ℂ) * zC (Inc.c2 X) + ((-1 : ℤ) : ℂ) * (zC (Inc.c0 Q) * zC (Inc.c2 F) + zC (Inc.c2 Q) * zC (Inc.c0 F))) + (y 2 : ℂ) * (((N : ℤ) : ℂ) * zC (Inc.c3 X) + ((-1 : ℤ) : ℂ) * (zC (Inc.c0 Q) * zC (Inc.c3 F) + zC (Inc.c3 Q) * zC (Inc.c0 F)))) - (val Q y - zC (Inc.c0 Q)) * (val F y - zC (Inc.c0 F)) := by
      unfold val; push_cast; ring
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add (add4 K0 (yb (hy 0) K1) (yb (hy 1) K2) (yb (hy 2) K3)) ?_)
    rw [norm_mul]; exact mul_le_mul vQ vF (norm_nonneg _) (by positivity)
  have G2 : (N : ℝ) * rx + (n0 + n1 + n2 + n3) + (q1 + q2 + q3) * (f1 + f2 + f3) + (q0 + (q1 + q2 + q3)) * rf ≤ R * ((m0 - (f1 + f2 + f3 + rf) : ℕ) : ℝ) := by exact_mod_cast g2
  have e : ((N : ℂ) * (x / f) - val Q y) * ((N : ℂ) * f) = (N : ℂ) * ((N : ℂ) * x - val X y) + ((N : ℂ) * val X y - val Q y * val F y) + val Q y * (val F y - (N : ℂ) * f) := by field_simp; ring
  have big : ‖(N : ℂ) * (x / f) - val Q y‖ * ‖(N : ℂ) * f‖ ≤ (R : ℝ) * ‖(N : ℂ) * f‖ := by
    rw [← norm_mul, e]
    have a1 : ‖(N : ℂ) * ((N : ℂ) * x - val X y)‖ ≤ (N : ℝ) * rx := by rw [norm_mul, Complex.norm_natCast]; exact mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)
    have a3 : ‖val Q y * (val F y - (N : ℂ) * f)‖ ≤ ((q0 : ℝ) + (q1 + q2 + q3)) * rf := by rw [norm_mul, norm_sub_rev]; exact mul_le_mul sQ hf (norm_nonneg _) (by positivity)
    refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add a1 mid)) a3)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg R))
    linarith
  exact le_of_mul_le_mul_right big fp

/-! ## a small box -/

/-- the box `y_i = (C_i + H_i z_i) / 2^s`, `|z_i| <= 1` -/
structure SB where
  C0 : ℤ
  C1 : ℤ
  C2 : ℤ
  H0 : ℤ
  H1 : ℤ
  H2 : ℤ

/-- a letter on the small box: coefficients over the scale `2^64 2^s` (`D = 2^s`) -/
def shL (D : ℤ) (l : Lt) (b : SB) : Lt :=
  ⟨D * l.a0 + l.a1 * b.C0 + l.a2 * b.C1 + l.a3 * b.C2, l.a1 * b.H0, l.a2 * b.H1, l.a3 * b.H2, D * l.b0 + l.b1 * b.C0 + l.b2 * b.C1 + l.b3 * b.C2, l.b1 * b.H0, l.b2 * b.H1, l.b3 * b.H2, 0, 0⟩

theorem val_shL {D : ℤ} {l : Lt} {b : SB} {y z : ℕ → ℝ} (h0 : (D : ℝ) * y 0 = (b.C0 : ℝ) + (b.H0 : ℝ) * z 0) (h1 : (D : ℝ) * y 1 = (b.C1 : ℝ) + (b.H1 : ℝ) * z 1) (h2 : (D : ℝ) * y 2 = (b.C2 : ℝ) + (b.H2 : ℝ) * z 2) : val (shL D l b) z = (D : ℂ) * val l y := by
  have eD : (D : ℂ) = ((D : ℝ) : ℂ) := by push_cast; rfl
  apply Complex.ext
  · rw [val_re, eD, Complex.re_ofReal_mul, val_re]
    simp only [shL]; push_cast
    linear_combination (-(l.a1 : ℝ)) * h0 - (l.a2 : ℝ) * h1 - (l.a3 : ℝ) * h2
  · rw [val_im, eD, Complex.im_ofReal_mul, val_im]
    simp only [shL]; push_cast
    linear_combination (-(l.b1 : ℝ)) * h0 - (l.b2 : ℝ) * h1 - (l.b3 : ℝ) * h2

/-- a number of `[-1, 1]` lies in one of the `k` equal parts -/
theorem grid1 {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : |t| ≤ 1) : ∃ j < k, |(k : ℝ) * t - (2 * (j : ℝ) + 1 - k)| ≤ 1 := by
  obtain ⟨a, b⟩ := abs_le.mp ht
  have kp : (0 : ℝ) < k := by exact_mod_cast hk
  have s0 : 0 ≤ (k : ℝ) * (t + 1) / 2 := by have := mul_nonneg kp.le (by linarith : 0 ≤ t + 1); linarith
  rcases lt_or_ge ((k : ℝ) * (t + 1) / 2) (k : ℝ) with h | h
  · refine ⟨⌊(k : ℝ) * (t + 1) / 2⌋₊, by rw [Nat.floor_lt s0]; exact h, ?_⟩
    have f1 := Nat.floor_le s0
    have f2 := Nat.lt_floor_add_one ((k : ℝ) * (t + 1) / 2)
    rw [abs_le]; constructor <;> linarith
  · have t1 : t = 1 := by nlinarith
    refine ⟨k - 1, Nat.sub_lt hk one_pos, ?_⟩
    have kc : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      have h1 : (k - 1) + 1 = k := by omega
      have h2 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast h1
      linarith
    rw [t1, kc, abs_le]; constructor <;> linarith

end Inc2

/-! ## the inclusion -/

/-- numbers of one small box: lists for the cube root and the three quotients, radii over the scale of the box -/
structure HB where
  e : ℕ
  cu : List ℕ
  r4 : ℕ
  c4 : List ℕ
  rW : ℕ
  cW : List ℕ
  r5 : ℕ
  c5 : List ℕ

def rt2 (N : ℕ) (X F Q : Lt) (rx rf R : ℕ) (c : ℕ → ℕ) : Bool := Inc2.ratB N X F Q rx rf R (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9) (c 10) (c 11)
def cb2 (N : ℕ) (F U : Lt) (rf e : ℕ) (c : ℕ → ℕ) : Bool := Inc2.cubB N F U rf (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9) (c 10) e

/-- the check on one small box (`D = 2^s`); `W`: the letter `d13 / (d25 u)` in between -/
def incB (L L' : Ln) (W : Lt) (rf rq rz D : ℕ) (b : Inc2.SB) (w : HB) : Bool :=
  let N := 2 ^ 64 * D
  let F := Inc2.shL D L.l2 b
  let U := Inc2.shL D L'.l2 b
  let Ws := Inc2.shL D W b
  cb2 N F U (D * rf) w.e (ofL w.cu) && rt2 N (Inc2.shL D L.l4 b) F (Inc2.shL D L'.l4 b) (D * rq) (D * rf) w.r4 (ofL w.c4) && rt2 N (Inc2.shL D L.l5 b) U Ws (D * rz) w.e w.rW (ofL w.cW) && rt2 N Ws U (Inc2.shL D L'.l5 b) w.rW w.e w.r5 (ofL w.c5) &&
  decide (w.e ≤ D * L'.l2.rr ∧ w.e ≤ D * L'.l2.ri ∧ w.r4 ≤ D * L'.l4.rr ∧ w.r4 ≤ D * L'.l4.ri ∧ w.r5 ≤ D * L'.l5.rr ∧ w.r5 ≤ D * L'.l5.ri)

/-- the box number `(j0, j1, j2)` of the grid with `k0`, `k1`, `k2` parts, all of them divisors of `D` -/
def sbOf (D k0 k1 k2 j0 j1 j2 : ℕ) : Inc2.SB :=
  ⟨((D / k0 : ℕ) : ℤ) * (2 * (j0 : ℤ) + 1 - k0), ((D / k1 : ℕ) : ℤ) * (2 * (j1 : ℤ) + 1 - k1), ((D / k2 : ℕ) : ℤ) * (2 * (j2 : ℤ) + 1 - k2), ((D / k0 : ℕ) : ℤ), ((D / k1 : ℕ) : ℤ), ((D / k2 : ℕ) : ℤ)⟩

/-- **the check on the whole grid** -/
def incV2 (L L' : Ln) (W : Lt) (rf rq rz D k0 k1 k2 : ℕ) (w : List HB) : Bool :=
  Inc.nb ((L.l2.rr : ℤ), (L.l2.ri : ℤ)) rf && Inc.nb ((L.l4.rr : ℤ), (L.l4.ri : ℤ)) rq && Inc.nb ((L.l5.rr : ℤ), (L.l5.ri : ℤ)) rz && decide (0 < k0 ∧ 0 < k1 ∧ 0 < k2 ∧ D / k0 * k0 = D ∧ D / k1 * k1 = D ∧ D / k2 * k2 = D ∧ 0 < D) &&
  (List.range k0).all fun j0 => (List.range k1).all fun j1 => (List.range k2).all fun j2 => incB L L' W rf rq rz D (sbOf D k0 k1 k2 j0 j1 j2) (w.getD (k2 * (k1 * j0 + j1) + j2) ⟨0, [], 0, [], 0, [], 0, []⟩)

theorem scale_norm {D r : ℕ} (hD : 0 < D) {l : Lt} {y : ℕ → ℝ} {w v : ℂ} (hv : v = ((D : ℤ) : ℂ) * Inc.val l y) : ‖((2 ^ 64 * D : ℕ) : ℂ) * w - v‖ ≤ ((D * r : ℕ) : ℝ) ↔ ‖(2 ^ 64 : ℂ) * w - Inc.val l y‖ ≤ (r : ℝ) := by
  have e : ((2 ^ 64 * D : ℕ) : ℂ) * w - v = (D : ℂ) * ((2 ^ 64 : ℂ) * w - Inc.val l y) := by rw [hv]; push_cast; ring
  have p : (0 : ℝ) < D := by exact_mod_cast hD
  rw [e, norm_mul, Complex.norm_natCast, Nat.cast_mul]
  exact mul_le_mul_iff_right₀ p

/-- **the set of the line lies in the set of the new line** -/
theorem gset_subV2 {cls : Fin 3} {L : Ln} {U Q K W : Lt} {d0 d1 d3 rf rq rz D k0 k1 k2 : ℕ} {w : List HB} (h : incV2 L (newV L U Q K d0 d1 d3) W rf rq rz D k0 k1 k2 w = true) : GSet cls L ⊆ GSetV cls (newV L U Q K d0 d1 d3) := by
  unfold incV2 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, ⟨p0, p1, p2, t0, t1, t2, hD⟩⟩, H⟩ := h
  rintro b ⟨σ, ρ2, ρ3, τ, q, a2', Pv, e, s, d12, d13, d23, hσ, h2, h3, hq, hp, hM, hl, ⟨na, ne, ns⟩, ⟨n0, n1, n2, n3, n4, n5⟩, rfl⟩
  have f2 := Inc.norm_of_near n2 a1
  have f4 := Inc.norm_of_near n4 a2
  have f5 := Inc.norm_of_near n5 a3
  obtain ⟨j0, hj0, g0⟩ := Inc2.grid1 p0 (hq 0)
  obtain ⟨j1, hj1, g1⟩ := Inc2.grid1 p1 (hq 1)
  obtain ⟨j2, hj2, g2⟩ := Inc2.grid1 p2 (hq 2)
  have B := H j0 hj0 j1 hj1 j2 hj2
  obtain ⟨w', hw'⟩ : ∃ w', w' = w.getD (k2 * (k1 * j0 + j1) + j2) ⟨0, [], 0, [], 0, [], 0, []⟩ := ⟨_, rfl⟩
  rw [← hw'] at B
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℝ, z = fun i => if i = 0 then (k0 : ℝ) * q 0 - (2 * (j0 : ℝ) + 1 - k0) else if i = 1 then (k1 : ℝ) * q 1 - (2 * (j1 : ℝ) + 1 - k1) else if i = 2 then (k2 : ℝ) * q 2 - (2 * (j2 : ℝ) + 1 - k2) else 0 := ⟨_, rfl⟩
  have z0 : z 0 = (k0 : ℝ) * q 0 - (2 * (j0 : ℝ) + 1 - k0) := by rw [hz]; rfl
  have z1 : z 1 = (k1 : ℝ) * q 1 - (2 * (j1 : ℝ) + 1 - k1) := by rw [hz]; rfl
  have z2 : z 2 = (k2 : ℝ) * q 2 - (2 * (j2 : ℝ) + 1 - k2) := by rw [hz]; rfl
  have zb : ∀ i, |z i| ≤ 1 := by
    intro i; rw [hz]; beta_reduce
    split_ifs
    · exact g0
    · exact g1
    · exact g2
    · simp
  obtain ⟨m0, hm0⟩ : ∃ m0, m0 = D / k0 := ⟨_, rfl⟩
  obtain ⟨m1, hm1⟩ : ∃ m1, m1 = D / k1 := ⟨_, rfl⟩
  obtain ⟨m2, hm2⟩ : ∃ m2, m2 = D / k2 := ⟨_, rfl⟩
  have T0 : (m0 : ℝ) * k0 = D := by rw [hm0]; exact_mod_cast t0
  have T1 : (m1 : ℝ) * k1 = D := by rw [hm1]; exact_mod_cast t1
  have T2 : (m2 : ℝ) * k2 = D := by rw [hm2]; exact_mod_cast t2
  have E (l : Lt) : Inc.val (Inc2.shL D l (sbOf D k0 k1 k2 j0 j1 j2)) z = ((D : ℤ) : ℂ) * Inc.val l q := by
    refine Inc2.val_shL ?_ ?_ ?_
    · rw [z0]; simp only [sbOf]; rw [← hm0]; push_cast; linear_combination (-q 0) * T0
    · rw [z1]; simp only [sbOf]; rw [← hm1]; push_cast; linear_combination (-q 1) * T1
    · rw [z2]; simp only [sbOf]; rw [← hm2]; push_cast; linear_combination (-q 2) * T2
  unfold incB at B
  simp only [Bool.and_eq_true, decide_eq_true_eq] at B
  obtain ⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, ⟨r1, r2, r3, r4, r5, r6⟩⟩ := B
  have F2 := (scale_norm hD (E L.l2)).mpr f2
  have F4 := (scale_norm hD (E L.l4)).mpr f4
  have F5 := (scale_norm hD (E L.l5)).mpr f5
  obtain ⟨u, hu, eu⟩ := Inc2.cub_ok b1 zb F2
  obtain ⟨-, e4⟩ := Inc2.rat_ok b2 zb F4 F2
  obtain ⟨u0, eW⟩ := Inc2.rat_ok b3 zb F5 eu
  obtain ⟨-, e5⟩ := Inc2.rat_ok b4 zb eW eu
  have back {l : Lt} {x : ℂ} {r : ℕ} (hx : ‖((2 ^ 64 * D : ℕ) : ℂ) * x - Inc.val (Inc2.shL D l (sbOf D k0 k1 k2 j0 j1 j2)) z‖ ≤ (r : ℝ)) (c1 : r ≤ D * l.rr) (c2 : r ≤ D * l.ri) : Near l q x := by
    have m1 : ‖(2 ^ 64 : ℂ) * x - Inc.val l q‖ ≤ ((min l.rr l.ri : ℕ) : ℝ) := by
      refine (scale_norm hD (E l)).mp (hx.trans ?_)
      have : r ≤ D * min l.rr l.ri := by rcases le_total l.rr l.ri with h | h <;> simp [h, c1, c2]
      exact_mod_cast this
    exact Inc.near_of_norm m1 (min_le_left _ _) (min_le_right _ _)
  refine ⟨σ, ρ2, ρ3, τ, q, a2', Pv, e, s, d12, d13, d23, u, hσ, h2, h3, hq, hp, hM, hl, ⟨na, ne, ns⟩, hu, ⟨near_wid n0 d0, near_wid n1 d1, back eu r1 r2, near_wid n3 d3, ?_, ?_⟩, rfl⟩
  · have : d23 / s = d23 / e / (s / e) := by field_simp
    rw [this]; exact back e4 r3 r4
  · have : d13 / e * (u ^ 2)⁻¹ = d13 / e / u / u := by field_simp
    rw [this]; exact back e5 r5 r6

open U0AN U0AN.G C14HD PHCR KGP1.PB RKOMX HA1.GK HA1.GK.TM2 L8B.F1.Iv RK1.F3 RT0A.P384 WDL1 C143L1 GBQ1E1C VCHD DHFL WT1L GPH1 WKL1 F2HD RCLOC.EdgeW WCC1 F2NG GPH1.D35Bridge Q2AF in
/-- **the set of the old line is closed** -/
theorem inKW_ofV2 {p : MPos} {cls : Fin 3} {L : Ln} {U Q K W : Lt} {d0 d1 d3 rf rq rz D k0 k1 k2 : ℕ} {w : List HB} (h : incV2 L (newV L U Q K d0 d1 d3) W rf rq rz D k0 k1 k2 w = true) (H : RTHD1.InKW p (GSetV cls (newV L U Q K d0 d1 d3))) : RTHD1.InKW p (GSet cls L) :=
  ⟨fun _ hb => H.1 (gset_subV2 h hb), fun _ hb => H.2 (gset_subV2 h hb)⟩

end Q2SM

#print axioms Q2SM.gset_subV2
#print axioms Q2SM.inKW_ofV2
