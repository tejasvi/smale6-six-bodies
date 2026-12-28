import Q2SM.ChartW1

set_option autoImplicit false
set_option exponentiation.threshold 5000
set_option linter.all false
set_option maxHeartbeats 3200000

/-!
# Q2SM.IncV1 (pmQ2cells1, 2026-12-24; INPUT 3, hD, chart sml from sigma = 0): **THE SET OF A LINE LIES IN THE SET OF A LINE IN THE LETTERS WITH THE CUBE ROOT OF `d35 / d25`**

All letters are affine functions of the three normalized parameters with radii; products, quotients and the cube root are compared coefficient by coefficient with integers (units `2^-64`).
* `Inc.cube_one`, `Inc.cube_near`: a cube root near a number;  `Inc.val`: the affine function of a letter times `2^64`;
* `Inc.cubB`, **`Inc.cub_ok`** (cube root of a letter), `Inc.ratB`, **`Inc.rat_ok`** (quotient of two letters);
* `incV`, `newV`, **`gset_subV`**: `GSet cls L ⊆ GSetV cls (newV L ..)`.
Standard axioms only. -/

namespace Q2SM

open C143L1

namespace Inc

theorem cube_one {w : ℂ} (h : ‖w - 1‖ ≤ 1 / 4) : ∃ u : ℂ, u ^ 3 = w ∧ ‖u - 1‖ ≤ 2 / 5 * ‖w - 1‖ := by
  obtain ⟨u0, hu0⟩ := IsAlgClosed.exists_pow_nat_eq w (n := 3) (by norm_num)
  obtain ⟨o, ho⟩ : ∃ o : ℂ, o ^ 2 + o + 1 = 0 := by
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : ℂ) (n := 2) (by norm_num)
    exact ⟨(-1 + r) / 2, by linear_combination hr / 4⟩
  have o3 : o ^ 3 = 1 := by linear_combination (o - 1) * ho
  have key : ∃ u : ℂ, u ^ 3 = w ∧ ‖u - 1‖ ≤ 16 / 25 := by
    by_contra hc
    have a (u : ℂ) (hu : u ^ 3 = w) : 16 / 25 < ‖u - 1‖ := by
      by_contra h1; exact hc ⟨u, hu, not_lt.mp h1⟩
    have a0 := a u0 hu0
    have a1 := a (o * u0) (by rw [mul_pow, o3, one_mul]; exact hu0)
    have a2 := a (o ^ 2 * u0) (by rw [mul_pow, ← pow_mul, show 2 * 3 = 3 * 2 from rfl, pow_mul, o3, one_pow, one_mul]; exact hu0)
    have e : (u0 - 1) * ((o * u0 - 1) * (o ^ 2 * u0 - 1)) = w - 1 := by
      rw [← hu0]; linear_combination (u0 ^ 3 - u0 ^ 2) * o3 + (u0 - u0 ^ 2) * ho
    have n := congrArg norm e
    rw [norm_mul, norm_mul] at n
    have b1 : (16 / 25 : ℝ) * (16 / 25) < ‖o * u0 - 1‖ * ‖o ^ 2 * u0 - 1‖ := mul_lt_mul'' a1 a2 (by norm_num) (by norm_num)
    have b2 : (16 / 25 : ℝ) * (16 / 25 * (16 / 25)) < ‖u0 - 1‖ * (‖o * u0 - 1‖ * ‖o ^ 2 * u0 - 1‖) := mul_lt_mul'' a0 b1 (by norm_num) (by norm_num)
    rw [n] at b2
    linarith
  obtain ⟨u, hu, h1⟩ := key
  refine ⟨u, hu, ?_⟩
  obtain ⟨v, hv⟩ : ∃ v : ℂ, v = u - 1 := ⟨_, rfl⟩
  have e : v * (3 + 3 * v + v * v) = w - 1 := by rw [hv, ← hu]; ring
  rw [← hv] at h1 ⊢
  have n := congrArg norm e
  rw [norm_mul] at n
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
  have v0 := norm_nonneg v
  have k0 : ‖v‖ * (3 - 3 * ‖v‖ - ‖v‖ * ‖v‖) ≤ ‖w - 1‖ := by rw [← n]; exact mul_le_mul_of_nonneg_left lo v0
  have s1 : ‖v‖ ≤ 1 / 10 := by
    by_contra hc
    have t := not_le.mp hc
    have p1 := mul_nonneg (sub_nonneg.mpr t.le) (sub_nonneg.mpr h1)
    have p2 := mul_nonneg v0 p1
    nlinarith
  nlinarith [mul_nonneg v0 (sub_nonneg.mpr s1), mul_nonneg v0 v0]

theorem cube_near {S z : ℂ} {m d e : ℝ} (hm : 0 < m) (hS : m ≤ ‖S‖) (hd : ‖S ^ 3 - z‖ ≤ d) (h8 : 4 * d ≤ m ^ 3) (he : 2 * d ≤ 5 * e * m ^ 2) : ∃ t : ℂ, t ^ 3 = z ∧ ‖t - S‖ ≤ e := by
  have S0 : 0 < ‖S‖ := lt_of_lt_of_le hm hS
  have hS0 : S ≠ 0 := norm_pos_iff.mp S0
  have m3 : m ^ 3 ≤ ‖S‖ ^ 3 := pow_le_pow_left₀ hm.le hS 3
  have e1 : z / S ^ 3 - 1 = -(S ^ 3 - z) / S ^ 3 := by field_simp; ring
  have n1 : ‖z / S ^ 3 - 1‖ = ‖S ^ 3 - z‖ / ‖S‖ ^ 3 := by rw [e1, norm_div, norm_neg, norm_pow]
  have h1 : ‖z / S ^ 3 - 1‖ ≤ 1 / 4 := by rw [n1, div_le_iff₀ (by positivity)]; linarith
  obtain ⟨u, hu, h2⟩ := cube_one h1
  refine ⟨S * u, by rw [mul_pow, hu]; field_simp, ?_⟩
  have e2 : S * u - S = S * (u - 1) := by ring
  rw [e2, norm_mul]
  have h3 : ‖S‖ * ‖u - 1‖ ≤ 2 / 5 * (‖S ^ 3 - z‖ / ‖S‖ ^ 2) := by
    calc ‖S‖ * ‖u - 1‖ ≤ ‖S‖ * (2 / 5 * ‖z / S ^ 3 - 1‖) := mul_le_mul_of_nonneg_left h2 S0.le
      _ = 2 / 5 * (‖S ^ 3 - z‖ / ‖S‖ ^ 2) := by rw [n1]; field_simp
  refine h3.trans ?_
  have m2 : m ^ 2 ≤ ‖S‖ ^ 2 := pow_le_pow_left₀ hm.le hS 2
  have h4 : ‖S ^ 3 - z‖ / ‖S‖ ^ 2 ≤ d / m ^ 2 := div_le_div₀ ((norm_nonneg _).trans hd) hd (by positivity) m2
  have h5 : d / m ^ 2 ≤ 5 / 2 * e := by rw [div_le_iff₀ (by positivity)]; linarith
  linarith

/-! ## complex integers -/

def mz (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
def az (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 + b.1, a.2 + b.2)
def sz (k : ℤ) (a : ℤ × ℤ) : ℤ × ℤ := (k * a.1, k * a.2)
noncomputable def zC (a : ℤ × ℤ) : ℂ := ⟨(a.1 : ℝ), (a.2 : ℝ)⟩
theorem zC_mz (a b : ℤ × ℤ) : zC (mz a b) = zC a * zC b := by apply Complex.ext <;> simp [zC, mz]
theorem zC_az (a b : ℤ × ℤ) : zC (az a b) = zC a + zC b := by apply Complex.ext <;> simp [zC, az]
theorem zC_sz (k : ℤ) (a : ℤ × ℤ) : zC (sz k a) = (k : ℂ) * zC a := by apply Complex.ext <;> simp [zC, sz]
/-- `|a| <= n` -/
def nb (a : ℤ × ℤ) (n : ℕ) : Bool := decide (a.1 * a.1 + a.2 * a.2 ≤ (n : ℤ) * (n : ℤ))
theorem nb_ok {a : ℤ × ℤ} {n : ℕ} (h : nb a n = true) : ‖zC a‖ ≤ (n : ℝ) := by
  have h' : (a.1 : ℝ) * a.1 + (a.2 : ℝ) * a.2 ≤ (n : ℝ) * n := by exact_mod_cast of_decide_eq_true h
  rw [zC, Complex.norm_def, Real.sqrt_le_left (Nat.cast_nonneg n), Complex.normSq_mk]; nlinarith
/-- `n <= |a|` -/
def lb (a : ℤ × ℤ) (n : ℕ) : Bool := decide ((n : ℤ) * (n : ℤ) ≤ a.1 * a.1 + a.2 * a.2)
theorem lb_ok {a : ℤ × ℤ} {n : ℕ} (h : lb a n = true) : (n : ℝ) ≤ ‖zC a‖ := by
  have h' : (n : ℝ) * n ≤ (a.1 : ℝ) * a.1 + (a.2 : ℝ) * a.2 := by exact_mod_cast of_decide_eq_true h
  rw [zC, Complex.norm_def]; exact Real.le_sqrt_of_sq_le (by rw [Complex.normSq_mk]; nlinarith)

def c0 (l : Lt) : ℤ × ℤ := (l.a0, l.b0)
def c1 (l : Lt) : ℤ × ℤ := (l.a1, l.b1)
def c2 (l : Lt) : ℤ × ℤ := (l.a2, l.b2)
def c3 (l : Lt) : ℤ × ℤ := (l.a3, l.b3)
/-- the affine function of a letter, times `2^64` -/
noncomputable def val (l : Lt) (y : ℕ → ℝ) : ℂ := zC (c0 l) + (y 0 : ℂ) * zC (c1 l) + (y 1 : ℂ) * zC (c2 l) + (y 2 : ℂ) * zC (c3 l)

theorem val_re (l : Lt) (y : ℕ → ℝ) : (val l y).re = (l.a0 : ℝ) + (l.a1 : ℝ) * y 0 + (l.a2 : ℝ) * y 1 + (l.a3 : ℝ) * y 2 := by
  simp only [val, zC, c0, c1, c2, c3, Complex.add_re, Complex.re_ofReal_mul]; ring
theorem val_im (l : Lt) (y : ℕ → ℝ) : (val l y).im = (l.b0 : ℝ) + (l.b1 : ℝ) * y 0 + (l.b2 : ℝ) * y 1 + (l.b3 : ℝ) * y 2 := by
  simp only [val, zC, c0, c1, c2, c3, Complex.add_im, Complex.im_ofReal_mul]; ring

theorem two64 : (2 ^ 64 : ℂ) = ((2 ^ 64 : ℝ) : ℂ) := by push_cast; rfl
theorem re64 (w : ℂ) : ((2 ^ 64 : ℂ) * w).re = 2 ^ 64 * w.re := by rw [two64, Complex.re_ofReal_mul]
theorem im64 (w : ℂ) : ((2 ^ 64 : ℂ) * w).im = 2 ^ 64 * w.im := by rw [two64, Complex.im_ofReal_mul]

/-- from the radii of a line to a norm -/
theorem norm_of_near {l : Lt} {y : ℕ → ℝ} {w : ℂ} (h : Near l y w) {r : ℕ} (hr : nb ((l.rr : ℤ), (l.ri : ℤ)) r = true) : ‖(2 ^ 64 : ℂ) * w - val l y‖ ≤ (r : ℝ) := by
  obtain ⟨h1, h2⟩ := h
  have h9 : (l.rr : ℤ) * l.rr + (l.ri : ℤ) * l.ri ≤ (r : ℤ) * r := of_decide_eq_true hr
  have hr' : (l.rr : ℝ) * l.rr + (l.ri : ℝ) * l.ri ≤ (r : ℝ) * r := by exact_mod_cast h9
  rw [Complex.norm_def, Real.sqrt_le_left (Nat.cast_nonneg r), Complex.normSq_apply, Complex.sub_re, Complex.sub_im, re64, im64, val_re, val_im]
  obtain ⟨a1, a2⟩ := abs_le.mp h1
  obtain ⟨b1, b2⟩ := abs_le.mp h2
  nlinarith
/-- from a norm to the radii of a line -/
theorem near_of_norm {l : Lt} {y : ℕ → ℝ} {w : ℂ} {r : ℕ} (h : ‖(2 ^ 64 : ℂ) * w - val l y‖ ≤ (r : ℝ)) (h1 : r ≤ l.rr) (h2 : r ≤ l.ri) : Near l y w := by
  have r1 : (r : ℝ) ≤ l.rr := by exact_mod_cast h1
  have r2 : (r : ℝ) ≤ l.ri := by exact_mod_cast h2
  have a := (Complex.abs_re_le_norm _).trans h
  have b := (Complex.abs_im_le_norm _).trans h
  rw [Complex.sub_re, re64, val_re] at a
  rw [Complex.sub_im, im64, val_im] at b
  exact ⟨a.trans r1, b.trans r2⟩

theorem yb {y : ℝ} (hy : |y| ≤ 1) {z : ℂ} {n : ℝ} (h : ‖z‖ ≤ n) : ‖(y : ℂ) * z‖ ≤ n := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) hy).trans h

theorem add4 {a b c d : ℂ} {p q r s : ℝ} (h1 : ‖a‖ ≤ p) (h2 : ‖b‖ ≤ q) (h3 : ‖c‖ ≤ r) (h4 : ‖d‖ ≤ s) : ‖a + b + c + d‖ ≤ p + q + r + s :=
  (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)) h4)

/-- size of the part with the parameters -/
theorem var_le {l : Lt} {y : ℕ → ℝ} (hy : ∀ i, |y i| ≤ 1) {n1 n2 n3 : ℕ} (h1 : nb (c1 l) n1 = true) (h2 : nb (c2 l) n2 = true) (h3 : nb (c3 l) n3 = true) : ‖val l y - zC (c0 l)‖ ≤ (n1 : ℝ) + n2 + n3 := by
  have e : val l y - zC (c0 l) = (y 0 : ℂ) * zC (c1 l) + (y 1 : ℂ) * zC (c2 l) + (y 2 : ℂ) * zC (c3 l) := by unfold val; ring
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (yb (hy 0) (nb_ok h1)) (yb (hy 1) (nb_ok h2)))) (yb (hy 2) (nb_ok h3)))

/-! ## the cube root of a letter -/

/-- numbers: lower bound of `|U0|`, upper bounds of `|U0| .. |U3|`, the four coefficients of `2 U^3 - 2^129 F` after `y^2 = 1/2 + ..`, `d`, `e` -/
def cubB (F U : Lt) (rf m0 u0 u1 u2 u3 n0 n1 n2 n3 d e : ℕ) : Bool :=
  lb (c0 U) m0 && nb (c0 U) u0 && nb (c1 U) u1 && nb (c2 U) u2 && nb (c3 U) u3 &&
  nb (az (az (sz 2 (mz (mz (c0 U) (c0 U)) (c0 U))) (sz 3 (mz (c0 U) (az (az (mz (c1 U) (c1 U)) (mz (c2 U) (c2 U))) (mz (c3 U) (c3 U)))))) (sz (-(2 ^ 129)) (c0 F))) n0 &&
  nb (az (sz 3 (mz (mz (c0 U) (c0 U)) (c1 U))) (sz (-(2 ^ 128)) (c1 F))) n1 && nb (az (sz 3 (mz (mz (c0 U) (c0 U)) (c2 U))) (sz (-(2 ^ 128)) (c2 F))) n2 && nb (az (sz 3 (mz (mz (c0 U) (c0 U)) (c3 U))) (sz (-(2 ^ 128)) (c3 F))) n3 &&
  decide (n0 + 2 * (n1 + n2 + n3) + 3 * u0 * (u1 * u1 + u2 * u2 + u3 * u3) + 12 * u0 * (u1 * u2 + u1 * u3 + u2 * u3) + 2 * (u1 + u2 + u3) ^ 3 + 2 ^ 129 * rf ≤ 2 * d ∧ u1 + u2 + u3 < m0 ∧
    4 * d ≤ (m0 - (u1 + u2 + u3)) ^ 3 ∧ 2 * d ≤ 5 * e * (m0 - (u1 + u2 + u3)) ^ 2)

theorem cub_ok {F U : Lt} {rf m0 u0 u1 u2 u3 n0 n1 n2 n3 d e : ℕ} (hb : cubB F U rf m0 u0 u1 u2 u3 n0 n1 n2 n3 d e = true) {y : ℕ → ℝ} (hy : ∀ i, |y i| ≤ 1) {f : ℂ} (hf : ‖(2 ^ 64 : ℂ) * f - val F y‖ ≤ (rf : ℝ)) :
    ∃ u : ℂ, u ^ 3 = f ∧ ‖(2 ^ 64 : ℂ) * u - val U y‖ ≤ (e : ℝ) := by
  unfold cubB at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h0'⟩, h1⟩, h2⟩, h3⟩, k0⟩, k1⟩, k2⟩, k3⟩, ⟨g1, g2, g3, g4⟩⟩ := hb
  have v := var_le hy h1 h2 h3
  have K0 := nb_ok k0; have K1 := nb_ok k1; have K2 := nb_ok k2; have K3 := nb_ok k3
  have U0 := nb_ok h0'; have U1 := nb_ok h1; have U2 := nb_ok h2; have U3 := nb_ok h3
  simp only [zC_az, zC_sz, zC_mz] at K0 K1 K2 K3
  obtain ⟨a0, ha0⟩ : ∃ a0, a0 = zC (c0 U) := ⟨_, rfl⟩
  obtain ⟨a1, ha1⟩ : ∃ a1, a1 = zC (c1 U) := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ a2, a2 = zC (c2 U) := ⟨_, rfl⟩
  obtain ⟨a3, ha3⟩ : ∃ a3, a3 = zC (c3 U) := ⟨_, rfl⟩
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
  have big : ‖2 * (val U y ^ 3 - 2 ^ 128 * val F y)‖ ≤ (n0 : ℝ) + 2 * (n1 + n2 + n3) + 3 * u0 * (u1 * u1 + u2 * u2 + u3 * u3) + 12 * u0 * (u1 * u2 + u1 * u3 + u2 * u3) + 2 * (u1 + u2 + u3) ^ 3 := by
    have e : 2 * (val U y ^ 3 - 2 ^ 128 * val F y) =
        ((((2 : ℤ) : ℂ) * (a0 * a0 * a0) + ((3 : ℤ) : ℂ) * (a0 * (a1 * a1 + a2 * a2 + a3 * a3)) + ((-(2 ^ 129) : ℤ) : ℂ) * zC (c0 F)) + ((2 : ℕ) : ℂ) * ((y 0 : ℂ) * (((3 : ℤ) : ℂ) * (a0 * a0 * a1) + ((-(2 ^ 128) : ℤ) : ℂ) * zC (c1 F)) + (y 1 : ℂ) * (((3 : ℤ) : ℂ) * (a0 * a0 * a2) + ((-(2 ^ 128) : ℤ) : ℂ) * zC (c2 F)) + (y 2 : ℂ) * (((3 : ℤ) : ℂ) * (a0 * a0 * a3) + ((-(2 ^ 128) : ℤ) : ℂ) * zC (c3 F)))) +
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
  have G1 : (n0 : ℝ) + 2 * (n1 + n2 + n3) + 3 * u0 * (u1 * u1 + u2 * u2 + u3 * u3) + 12 * u0 * (u1 * u2 + u1 * u3 + u2 * u3) + 2 * (u1 + u2 + u3) ^ 3 + 2 ^ 129 * rf ≤ 2 * d := by exact_mod_cast g1
  have hS3 : ‖val U y ^ 3 - 2 ^ 128 * ((2 ^ 64 : ℂ) * f)‖ ≤ (d : ℝ) := by
    have e : val U y ^ 3 - 2 ^ 128 * ((2 ^ 64 : ℂ) * f) = (val U y ^ 3 - 2 ^ 128 * val F y) - 2 ^ 128 * ((2 ^ 64 : ℂ) * f - val F y) := by ring
    have n2' : ‖(2 : ℂ) * (val U y ^ 3 - 2 ^ 128 * val F y)‖ = 2 * ‖val U y ^ 3 - 2 ^ 128 * val F y‖ := by rw [norm_mul]; norm_num
    have n128 : ‖(2 ^ 128 : ℂ) * ((2 ^ 64 : ℂ) * f - val F y)‖ ≤ 2 ^ 128 * rf := by rw [norm_mul, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num]; exact mul_le_mul_of_nonneg_left hf (by positivity)
    rw [n2'] at big
    rw [e]; refine (norm_sub_le _ _).trans ?_
    linarith
  have em : ((m0 - (u1 + u2 + u3) : ℕ) : ℝ) = (m0 : ℝ) - (u1 + u2 + u3) := by rw [Nat.cast_sub g2.le]; push_cast; ring
  have mp : (0 : ℝ) < ((m0 - (u1 + u2 + u3) : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt g2
  have hm : ((m0 - (u1 + u2 + u3) : ℕ) : ℝ) ≤ ‖val U y‖ := by
    have l := lb_ok h0
    have := norm_sub_norm_le (zC (c0 U)) (val U y)
    rw [norm_sub_rev] at this
    rw [em]; linarith
  obtain ⟨t, ht, hte⟩ := cube_near (e := (e : ℝ)) mp hm hS3 (by exact_mod_cast g3) (by exact_mod_cast g4)
  refine ⟨t / 2 ^ 64, ?_, ?_⟩
  · rw [div_pow, ht]; field_simp <;> ring
  · rw [mul_div_cancel₀ _ (by norm_num : (2 ^ 64 : ℂ) ≠ 0)]; exact hte

/-! ## the quotient of two letters -/

/-- numbers: lower bound of `|F0|`, upper bounds of `|F1| .. |F3|`, `|Q0| .. |Q3|`, the four coefficients of `2^64 X - Q F`;  `R`: radius of the quotient -/
def ratB (X F Q : Lt) (rx rf R m0 f1 f2 f3 q0 q1 q2 q3 n0 n1 n2 n3 : ℕ) : Bool :=
  lb (c0 F) m0 && nb (c1 F) f1 && nb (c2 F) f2 && nb (c3 F) f3 && nb (c0 Q) q0 && nb (c1 Q) q1 && nb (c2 Q) q2 && nb (c3 Q) q3 &&
  nb (az (sz (2 ^ 64) (c0 X)) (sz (-1) (mz (c0 Q) (c0 F)))) n0 && nb (az (sz (2 ^ 64) (c1 X)) (sz (-1) (az (mz (c0 Q) (c1 F)) (mz (c1 Q) (c0 F))))) n1 &&
  nb (az (sz (2 ^ 64) (c2 X)) (sz (-1) (az (mz (c0 Q) (c2 F)) (mz (c2 Q) (c0 F))))) n2 && nb (az (sz (2 ^ 64) (c3 X)) (sz (-1) (az (mz (c0 Q) (c3 F)) (mz (c3 Q) (c0 F))))) n3 &&
  decide (f1 + f2 + f3 + rf < m0 ∧ 2 ^ 64 * rx + (n0 + n1 + n2 + n3) + (q1 + q2 + q3) * (f1 + f2 + f3) + (q0 + (q1 + q2 + q3)) * rf ≤ R * (m0 - (f1 + f2 + f3 + rf)))

theorem rat_ok {X F Q : Lt} {rx rf R m0 f1 f2 f3 q0 q1 q2 q3 n0 n1 n2 n3 : ℕ} (hb : ratB X F Q rx rf R m0 f1 f2 f3 q0 q1 q2 q3 n0 n1 n2 n3 = true) {y : ℕ → ℝ} (hy : ∀ i, |y i| ≤ 1) {x f : ℂ} (hx : ‖(2 ^ 64 : ℂ) * x - val X y‖ ≤ (rx : ℝ))
    (hf : ‖(2 ^ 64 : ℂ) * f - val F y‖ ≤ (rf : ℝ)) : f ≠ 0 ∧ ‖(2 ^ 64 : ℂ) * (x / f) - val Q y‖ ≤ (R : ℝ) := by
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
  have hm : ((m0 - (f1 + f2 + f3 + rf) : ℕ) : ℝ) ≤ ‖(2 ^ 64 : ℂ) * f‖ := by
    have l := lb_ok h0
    have a := norm_sub_norm_le (zC (c0 F)) (val F y)
    rw [norm_sub_rev] at a
    have b := norm_sub_norm_le (val F y) ((2 ^ 64 : ℂ) * f)
    rw [norm_sub_rev] at b
    rw [em]; linarith
  have fp := lt_of_lt_of_le mp hm
  have f0 : f ≠ 0 := by rintro rfl; rw [mul_zero, norm_zero] at fp; exact lt_irrefl _ fp
  refine ⟨f0, ?_⟩
  have sQ : ‖val Q y‖ ≤ (q0 : ℝ) + (q1 + q2 + q3) := by
    have : val Q y = zC (c0 Q) + (val Q y - zC (c0 Q)) := by ring
    rw [this]; exact (norm_add_le _ _).trans (by linarith)
  have mid : ‖2 ^ 64 * val X y - val Q y * val F y‖ ≤ (n0 : ℝ) + n1 + n2 + n3 + (q1 + q2 + q3) * (f1 + f2 + f3) := by
    have e : 2 ^ 64 * val X y - val Q y * val F y = ((((2 ^ 64 : ℤ) : ℂ) * zC (c0 X) + ((-1 : ℤ) : ℂ) * (zC (c0 Q) * zC (c0 F))) + (y 0 : ℂ) * (((2 ^ 64 : ℤ) : ℂ) * zC (c1 X) + ((-1 : ℤ) : ℂ) * (zC (c0 Q) * zC (c1 F) + zC (c1 Q) * zC (c0 F))) +
        (y 1 : ℂ) * (((2 ^ 64 : ℤ) : ℂ) * zC (c2 X) + ((-1 : ℤ) : ℂ) * (zC (c0 Q) * zC (c2 F) + zC (c2 Q) * zC (c0 F))) + (y 2 : ℂ) * (((2 ^ 64 : ℤ) : ℂ) * zC (c3 X) + ((-1 : ℤ) : ℂ) * (zC (c0 Q) * zC (c3 F) + zC (c3 Q) * zC (c0 F)))) - (val Q y - zC (c0 Q)) * (val F y - zC (c0 F)) := by
      unfold val; push_cast; ring
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add (add4 K0 (yb (hy 0) K1) (yb (hy 1) K2) (yb (hy 2) K3)) ?_)
    rw [norm_mul]; exact mul_le_mul vQ vF (norm_nonneg _) (by positivity)
  have G2 : (2 : ℝ) ^ 64 * rx + (n0 + n1 + n2 + n3) + (q1 + q2 + q3) * (f1 + f2 + f3) + (q0 + (q1 + q2 + q3)) * rf ≤ R * ((m0 - (f1 + f2 + f3 + rf) : ℕ) : ℝ) := by exact_mod_cast g2
  have e : ((2 ^ 64 : ℂ) * (x / f) - val Q y) * ((2 ^ 64 : ℂ) * f) = 2 ^ 64 * ((2 ^ 64 : ℂ) * x - val X y) + (2 ^ 64 * val X y - val Q y * val F y) + val Q y * (val F y - (2 ^ 64 : ℂ) * f) := by field_simp; ring
  have big : ‖(2 ^ 64 : ℂ) * (x / f) - val Q y‖ * ‖(2 ^ 64 : ℂ) * f‖ ≤ (R : ℝ) * ‖(2 ^ 64 : ℂ) * f‖ := by
    rw [← norm_mul, e]
    have a1 : ‖(2 ^ 64 : ℂ) * ((2 ^ 64 : ℂ) * x - val X y)‖ ≤ 2 ^ 64 * rx := by rw [norm_mul, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num]; exact mul_le_mul_of_nonneg_left hx (by positivity)
    have a3 : ‖val Q y * (val F y - (2 ^ 64 : ℂ) * f)‖ ≤ ((q0 : ℝ) + (q1 + q2 + q3)) * rf := by rw [norm_mul, norm_sub_rev]; exact mul_le_mul sQ hf (norm_nonneg _) (by positivity)
    refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add a1 mid)) a3)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg R))
    linarith
  exact le_of_mul_le_mul_right big fp

end Inc

/-! ## the inclusion -/

/-- the numbers of the check: radii of the old letters 2, 4, 5 as norms; the three lists; the letter `W = d13 / (d25 u)` in between -/
structure HV where
  rf : ℕ
  rq : ℕ
  rz : ℕ
  eU : ℕ
  cu : ℕ → ℕ
  r4 : ℕ
  c4 : ℕ → ℕ
  W : Lt
  rW : ℕ
  cW : ℕ → ℕ
  r5 : ℕ
  c5 : ℕ → ℕ

def rt (X F Q : Lt) (rx rf R : ℕ) (c : ℕ → ℕ) : Bool := Inc.ratB X F Q rx rf R (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9) (c 10) (c 11)
def ofL (l : List ℕ) : ℕ → ℕ := fun i => l.getD i 0

/-- the line `L'` in the new letters contains the line `L`: letters 0, 1, 3 are the same -/
def incV (L L' : Ln) (w : HV) : Bool :=
  Inc.nb ((L.l2.rr : ℤ), (L.l2.ri : ℤ)) w.rf && Inc.nb ((L.l4.rr : ℤ), (L.l4.ri : ℤ)) w.rq && Inc.nb ((L.l5.rr : ℤ), (L.l5.ri : ℤ)) w.rz &&
  Inc.cubB L.l2 L'.l2 w.rf (w.cu 0) (w.cu 1) (w.cu 2) (w.cu 3) (w.cu 4) (w.cu 5) (w.cu 6) (w.cu 7) (w.cu 8) (w.cu 9) w.eU && rt L.l4 L.l2 L'.l4 w.rq w.rf w.r4 w.c4 && rt L.l5 L'.l2 w.W w.rz w.eU w.rW w.cW && rt w.W L'.l2 L'.l5 w.rW w.eU w.r5 w.c5 &&
  decide (w.eU ≤ L'.l2.rr ∧ w.eU ≤ L'.l2.ri ∧ w.r4 ≤ L'.l4.rr ∧ w.r4 ≤ L'.l4.ri ∧ w.r5 ≤ L'.l5.rr ∧ w.r5 ≤ L'.l5.ri)

/-- a letter with larger radii -/
def wid (l : Lt) (d : ℕ) : Lt := { l with rr := l.rr + d, ri := l.ri + d }
theorem near_wid {l : Lt} {y : ℕ → ℝ} {w : ℂ} (h : Near l y w) (d : ℕ) : Near (wid l d) y w := by
  have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  refine ⟨h.1.trans ?_, h.2.trans ?_⟩
  · show (l.rr : ℝ) ≤ ((l.rr + d : ℕ) : ℝ); push_cast; linarith
  · show (l.ri : ℝ) ≤ ((l.ri + d : ℕ) : ℝ); push_cast; linarith

/-- the new line: the box of the old one, its letters 0, 1, 3 with radii larger by `d0`, `d1`, `d3` -/
def newV (L : Ln) (U Q K : Lt) (d0 d1 d3 : ℕ) : Ln := { L with l0 := wid L.l0 d0, l1 := wid L.l1 d1, l2 := U, l3 := wid L.l3 d3, l4 := Q, l5 := K }

/-- **the set of the line lies in the set of the new line** -/
theorem gset_subV {cls : Fin 3} {L : Ln} {U Q K : Lt} {d0 d1 d3 : ℕ} {w : HV} (h : incV L (newV L U Q K d0 d1 d3) w = true) : GSet cls L ⊆ GSetV cls (newV L U Q K d0 d1 d3) := by
  unfold incV at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, b1⟩, b2⟩, b3⟩, b4⟩, ⟨r1, r2, r3, r4, r5, r6⟩⟩ := h
  rintro b ⟨σ, ρ2, ρ3, τ, q, a2', Pv, e, s, d12, d13, d23, hσ, h2, h3, hq, hp, hM, hl, ⟨na, ne, ns⟩, ⟨n0, n1, n2, n3, n4, n5⟩, rfl⟩
  have f2 := Inc.norm_of_near n2 a1
  have f4 := Inc.norm_of_near n4 a2
  have f5 := Inc.norm_of_near n5 a3
  obtain ⟨u, hu, eu⟩ := Inc.cub_ok b1 hq f2
  obtain ⟨-, e4⟩ := Inc.rat_ok b2 hq f4 f2
  obtain ⟨u0, eW⟩ := Inc.rat_ok b3 hq f5 eu
  obtain ⟨-, e5⟩ := Inc.rat_ok b4 hq eW eu
  refine ⟨σ, ρ2, ρ3, τ, q, a2', Pv, e, s, d12, d13, d23, u, hσ, h2, h3, hq, hp, hM, hl, ⟨na, ne, ns⟩, hu, ⟨near_wid n0 d0, near_wid n1 d1, Inc.near_of_norm eu r1 r2, near_wid n3 d3, ?_, ?_⟩, rfl⟩
  · have : d23 / s = d23 / e / (s / e) := by field_simp
    rw [this]; exact Inc.near_of_norm e4 r3 r4
  · have : d13 / e * (u ^ 2)⁻¹ = d13 / e / u / u := by field_simp
    rw [this]; exact Inc.near_of_norm e5 r5 r6

end Q2SM

#print axioms Q2SM.gset_subV
