import K40W.NodeV1
import K40W.AutoV1

set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000

/-!
# `K40W.ANodeV1` (k40Leaf1, 2026-12-23): the nodes of the automatic driver: dyadic squares with constant centres

A node is `(k, X, Y)`, `X, Y < 2 ^ k`: the square of half side `2 ^ -k` with the centre `((2 X + 1) / 2 ^ k - 1) + i ((2 Y + 1) / 2 ^ k - 1)`; `(0, 0, 0)` is the square `[-1, 1] ^ 2`.
* `regK`, `cutK`, `regK_cut` (quarter `i`: bit 0 = real part `+`, bit 1 = imaginary part `+`), `eqK`, `regK_root`;
* **`nk_point`**: for a point `u` of a node with `k <= 30` there is `ζ`, `‖ζ‖ <= 1`, such that `kA n, kB n, kM n` is a register of `u` (units `2 ^ -30`, `u = centre + r ζ`, `r ^ 2 >= 2 (half side) ^ 2`).
-/

namespace K40W

open PT PT.L35 Finset

/-- **a dyadic square** in `[-1, 1] ^ 2` -/
structure Nk where
  k : ℕ
  X : ℕ
  Y : ℕ
deriving DecidableEq, Repr

/-- `u` lies in the square -/
def regK (n : Nk) (u : ℂ) : Prop :=
  n.X < 2 ^ n.k ∧ n.Y < 2 ^ n.k ∧ |u.re * 2 ^ n.k - (2 * (n.X : ℝ) + 1 - 2 ^ n.k)| ≤ 1 ∧ |u.im * 2 ^ n.k - (2 * (n.Y : ℝ) + 1 - 2 ^ n.k)| ≤ 1

/-- a quarter -/
def cutK (n : Nk) : Fin 4 → Nk
  | 0 => ⟨n.k + 1, 2 * n.X, 2 * n.Y⟩
  | 1 => ⟨n.k + 1, 2 * n.X + 1, 2 * n.Y⟩
  | 2 => ⟨n.k + 1, 2 * n.X, 2 * n.Y + 1⟩
  | 3 => ⟨n.k + 1, 2 * n.X + 1, 2 * n.Y + 1⟩

/-- equality of nodes -/
def eqK (a b : Nk) : Bool := Nat.beq a.k b.k && (Nat.beq a.X b.X && Nat.beq a.Y b.Y)

theorem eqK_ok (a b : Nk) (h : eqK a b = true) : a = b := by
  obtain ⟨k, X, Y⟩ := a
  obtain ⟨k', X', Y'⟩ := b
  simp only [eqK, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3]

theorem regK_root {u : ℂ} (h : ‖u‖ ≤ 1) : regK ⟨0, 0, 0⟩ u := by
  have a := (Complex.abs_re_le_norm u).trans h
  have b := (Complex.abs_im_le_norm u).trans h
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · simpa using a
  · simpa using b

/-- **the four quarters hold the square** -/
theorem regK_cut (n : Nk) (u : ℂ) (h : regK n u) : ∃ i, regK (cutK n i) u := by
  obtain ⟨hX, hY, h1, h2⟩ := h
  have one (R : ℝ) (Z : ℕ) (hR : |R * 2 ^ n.k - (2 * (Z : ℝ) + 1 - 2 ^ n.k)| ≤ 1) :
      |R * 2 ^ (n.k + 1) - (2 * ((2 * Z : ℕ) : ℝ) + 1 - 2 ^ (n.k + 1))| ≤ 1 ∨ |R * 2 ^ (n.k + 1) - (2 * ((2 * Z + 1 : ℕ) : ℝ) + 1 - 2 ^ (n.k + 1))| ≤ 1 := by
    rw [abs_le] at hR
    rw [pow_succ]
    push_cast
    rcases le_total (R * 2 ^ n.k) (2 * (Z : ℝ) + 1 - 2 ^ n.k) with c | c
    · left; rw [abs_le]; constructor <;> linarith [hR.1, hR.2]
    · right; rw [abs_le]; constructor <;> linarith [hR.1, hR.2]
  have p : 2 ^ (n.k + 1) = 2 * 2 ^ n.k := by rw [pow_succ]; ring
  rcases one _ _ h1 with a | a <;> rcases one _ _ h2 with b | b
  · exact ⟨0, by show 2 * n.X < 2 ^ (n.k + 1); omega, by show 2 * n.Y < 2 ^ (n.k + 1); omega, a, b⟩
  · exact ⟨2, by show 2 * n.X < 2 ^ (n.k + 1); omega, by show 2 * n.Y + 1 < 2 ^ (n.k + 1); omega, a, b⟩
  · exact ⟨1, by show 2 * n.X + 1 < 2 ^ (n.k + 1); omega, by show 2 * n.Y < 2 ^ (n.k + 1); omega, a, b⟩
  · exact ⟨3, by show 2 * n.X + 1 < 2 ^ (n.k + 1); omega, by show 2 * n.Y + 1 < 2 ^ (n.k + 1); omega, a, b⟩

/-! ## the register of `u` -/

/-- the centre coordinate plus 1, in units `2 ^ -30` -/
def kc (k X : ℕ) : ℕ := (2 * X + 1) * 2 ^ (30 - k)

/-- its distance from 1 -/
def kd (k X : ℕ) : ℕ := (kc k X - 2 ^ 30) + (2 ^ 30 - kc k X)

/-- the radius of the disc round the square -/
def kr (k : ℕ) : ℕ := rOf (2 ^ (30 - k))

/-- real digits -/
def kA (n : Nk) : ℕ := kc n.k n.X + (NN0 - 2 ^ 30) + kr n.k * 2 ^ 3440
/-- imaginary digits -/
def kB (n : Nk) : ℕ := kc n.k n.Y + (NN0 - 2 ^ 30)
/-- bounds: `16 max + 7 min` for the centre, the radius for `ζ` -/
def kM (n : Nk) : ℕ := (16 * max (kd n.k n.X) (kd n.k n.Y) + 7 * min (kd n.k n.X) (kd n.k n.Y)) / 16 + 1 + kr n.k * 2 ^ 80

theorem kc_lt {k X : ℕ} (hk : k ≤ 30) (hX : X < 2 ^ k) : kc k X < 2 ^ 31 := by
  unfold kc
  calc (2 * X + 1) * 2 ^ (30 - k) < 2 * 2 ^ k * 2 ^ (30 - k) := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = 2 * 2 ^ (k + (30 - k)) := by rw [pow_add]; ring
    _ = 2 ^ 31 := by rw [Nat.add_sub_cancel' hk]; norm_num

/-- `16 max + 7 min` bounds 16 times the modulus -/
theorem maxmin {a b : ℕ} {x y : ℤ} (hx : x.natAbs = a) (hy : y.natAbs = b) : x ^ 2 + y ^ 2 ≤ (((16 * max a b + 7 * min a b) / 16 + 1 : ℕ) : ℤ) ^ 2 := by
  have ex : x ^ 2 = (a : ℤ) ^ 2 := by rw [← hx, Int.natAbs_sq]
  have ey : y ^ 2 = (b : ℤ) ^ 2 := by rw [← hy, Int.natAbs_sq]
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = (16 * max a b + 7 * min a b) / 16 + 1 := ⟨_, rfl⟩
  have h16 : 16 * max a b + 7 * min a b ≤ 16 * q := by omega
  rw [← hq, ex, ey]
  have key : ∀ M m : ℕ, m ≤ M → 16 * M + 7 * m ≤ 16 * q → (M : ℤ) ^ 2 + (m : ℤ) ^ 2 ≤ (q : ℤ) ^ 2 := by
    intro M m h1 h2
    have h1' : (m : ℤ) ≤ M := by exact_mod_cast h1
    have h2' : 16 * (M : ℤ) + 7 * m ≤ 16 * q := by exact_mod_cast h2
    have m0 : (0 : ℤ) ≤ m := by positivity
    have M0 : (0 : ℤ) ≤ M := by positivity
    nlinarith [mul_nonneg m0 (sub_nonneg.mpr h1'), mul_nonneg m0 m0, mul_nonneg M0 m0]
  rcases le_total a b with c | c
  · rw [max_eq_right c, min_eq_left c] at h16
    have := key b a c h16; linarith
  · rw [max_eq_left c, min_eq_right c] at h16
    exact key a b c h16

theorem mm_lt {a b : ℕ} (ha : a < 2147483648) (hb : b < 2147483648) : (16 * max a b + 7 * min a b) / 16 + 1 < 2 ^ 64 := by
  have m1 : max a b < 2147483648 := max_lt ha hb
  have m2 : min a b < 2147483648 := lt_of_le_of_lt (min_le_left _ _) ha
  have : (16 * max a b + 7 * min a b) / 16 + 1 < 18446744073709551616 := by omega
  exact this.trans_le (by norm_num)

theorem kd_lt {k X : ℕ} (h : kc k X < 2 ^ 31) : kd k X < 2147483648 := by
  have h' : kc k X < 2147483648 := h.trans_le (by norm_num)
  have e : (2 : ℕ) ^ 30 = 1073741824 := by norm_num
  unfold kd
  rw [e]; omega

/-- **a point of a square**: the register of `u`, at a point `ζ` of the unit disc -/
theorem nk_point {t1 t2 t3 : ℝ} (h1 : |t1| ≤ 1) (h2 : |t2| ≤ 1) (h3 : |t3| ≤ 1) {n : Nk} {u : ℂ} (hu : regK n u) (hk : n.k ≤ 30) :
    ∃ ζ : ℂ, ‖ζ‖ ≤ 1 ∧ Rg L35.y (L35.mu t1 t2 t3 ζ) 2 30 (kA n) (kB n) (kM n) u := by
  obtain ⟨hX, hY, a1, a2⟩ := hu
  have c1 := kc_lt hk hX
  have c2 := kc_lt hk hY
  have hr : kr n.k < 2 ^ 64 := by
    unfold kr rOf
    obtain ⟨q, hq⟩ : ∃ q, q = 2 ^ (30 - n.k) := ⟨_, rfl⟩
    have h0 : q ≤ 1073741824 := by
      have h00 : 2 ^ (30 - n.k) ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le 30 n.k)
      rw [hq]; exact h00.trans (by norm_num)
    rw [← hq]
    have : q * 92682 / 65536 + 1 < 2147483648 := by omega
    exact this.trans (by norm_num)
  have r0 : (0 : ℝ) < kr n.k := by unfold kr rOf; positivity
  -- the centre
  obtain ⟨cx, hcx⟩ : ∃ cx : ℤ, cx = (kc n.k n.X : ℤ) - 2 ^ 30 := ⟨_, rfl⟩
  obtain ⟨cy, hcy⟩ : ∃ cy : ℤ, cy = (kc n.k n.Y : ℤ) - 2 ^ 30 := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂ, κ = ((cx : ℂ) + (cy : ℂ) * Complex.I) / 2 ^ 30 := ⟨_, rfl⟩
  have e30 : (2 : ℂ) ^ 30 = ((2 ^ 30 : ℝ) : ℂ) := by push_cast; rfl
  have kre : κ.re = (cx : ℝ) / 2 ^ 30 := by
    rw [hκ, e30, Complex.div_ofReal_re, Complex.add_re, Complex.mul_I_re, Complex.intCast_re, Complex.intCast_im]; ring
  have kim : κ.im = (cy : ℝ) / 2 ^ 30 := by
    rw [hκ, e30, Complex.div_ofReal_im, Complex.add_im, Complex.mul_I_im, Complex.intCast_im, Complex.intCast_re]; ring
  -- one coordinate: `|R - c| 2 ^ 30 <= 2 ^ (30 - k)`
  have p30 : (2 : ℝ) ^ 30 = 2 ^ n.k * 2 ^ (30 - n.k) := by rw [← pow_add, Nat.add_sub_cancel' hk]
  have one (R : ℝ) (Z : ℕ) (hR : |R * 2 ^ n.k - (2 * (Z : ℝ) + 1 - 2 ^ n.k)| ≤ 1) : |R - (((kc n.k Z : ℤ) - 2 ^ 30 : ℤ) : ℝ) / 2 ^ 30| * 2 ^ 30 ≤ 2 ^ (30 - n.k) := by
    have e : (R - (((kc n.k Z : ℤ) - 2 ^ 30 : ℤ) : ℝ) / 2 ^ 30) * 2 ^ 30 = (R * 2 ^ n.k - (2 * (Z : ℝ) + 1 - 2 ^ n.k)) * 2 ^ (30 - n.k) := by
      unfold kc
      push_cast
      rw [sub_mul, div_mul_cancel₀ _ (by positivity : (2 : ℝ) ^ 30 ≠ 0)]
      linear_combination (R + 1) * p30
    have p : (0 : ℝ) < 2 ^ 30 := by positivity
    have p' : (0 : ℝ) < 2 ^ (30 - n.k) := by positivity
    calc |R - (((kc n.k Z : ℤ) - 2 ^ 30 : ℤ) : ℝ) / 2 ^ 30| * 2 ^ 30 = |(R - (((kc n.k Z : ℤ) - 2 ^ 30 : ℤ) : ℝ) / 2 ^ 30) * 2 ^ 30| := by rw [abs_mul, abs_of_pos p]
      _ = |R * 2 ^ n.k - (2 * (Z : ℝ) + 1 - 2 ^ n.k)| * 2 ^ (30 - n.k) := by rw [e, abs_mul, abs_of_pos p']
      _ ≤ 1 * 2 ^ (30 - n.k) := mul_le_mul_of_nonneg_right hR p'.le
      _ = 2 ^ (30 - n.k) := one_mul _
  have b1 : |(u - κ).re| * 2 ^ 30 ≤ 2 ^ (30 - n.k) := by rw [Complex.sub_re, kre, hcx]; exact one _ _ a1
  have b2 : |(u - κ).im| * 2 ^ 30 ≤ 2 ^ (30 - n.k) := by rw [Complex.sub_im, kim, hcy]; exact one _ _ a2
  -- the point `ζ`
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, ζ = (u - κ) * 2 ^ 30 / kr n.k := ⟨_, rfl⟩
  have r0' : ((kr n.k : ℕ) : ℂ) ≠ 0 := by exact_mod_cast r0.ne'
  have hz : ‖ζ‖ ≤ 1 := by
    have e : ‖ζ‖ ^ 2 * (kr n.k : ℝ) ^ 2 = (|(u - κ).re| * 2 ^ 30) ^ 2 + (|(u - κ).im| * 2 ^ 30) ^ 2 := by
      rw [hζ, norm_div, norm_mul, norm_pow, Complex.norm_natCast, div_pow, div_mul_cancel₀ _ (by positivity), mul_pow, Complex.sq_norm, Complex.normSq_apply]
      have : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [this, mul_pow, mul_pow, sq_abs, sq_abs]; ring
    have d1 := pow_le_pow_left₀ (by positivity) b1 2
    have d2 := pow_le_pow_left₀ (by positivity) b2 2
    have d3 : 2 * ((2 : ℝ) ^ (30 - n.k)) ^ 2 ≤ (kr n.k : ℝ) ^ 2 := by have := rOf_sq (2 ^ (30 - n.k)); push_cast at this; exact this
    have d4 : ‖ζ‖ ^ 2 * (kr n.k : ℝ) ^ 2 ≤ 1 * (kr n.k : ℝ) ^ 2 := by rw [e]; linarith
    have d5 : ‖ζ‖ ^ 2 ≤ 1 := le_of_mul_le_mul_right d4 (by positivity)
    exact (sq_le_one_iff₀ (norm_nonneg ζ)).mp d5
  refine ⟨ζ, hz, ?_⟩
  have hN : 2 ^ 31 ≤ NN0 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have cong (Z : ℕ) : ((kc n.k Z + (NN0 - 2 ^ 30) : ℕ) : ℤ) ≡ (kc n.k Z : ℤ) - 2 ^ 30 [ZMOD (L35.y.N : ℤ)] := by
    rw [yN, Nat.cast_add, Nat.cast_sub (by omega)]
    have : (kc n.k Z : ℤ) + ((NN0 : ℤ) - ((2 ^ 30 : ℕ) : ℤ)) = ((kc n.k Z : ℤ) - 2 ^ 30) + NN0 := by push_cast; ring
    rw [this]; simp [Int.ModEq]
  have d1 : cx.natAbs = kd n.k n.X := by rw [hcx]; unfold kd; omega
  have d2 : cy.natAbs = kd n.k n.Y := by rw [hcy]; unfold kd; omega
  have K := Rg.cst (L35.mo h1 h2 h3 hz) (q := 30) cx cy (a := kc n.k n.X + (NN0 - 2 ^ 30)) (b := kc n.k n.Y + (NN0 - 2 ^ 30))
    (n := (16 * max (kd n.k n.X) (kd n.k n.Y) + 7 * min (kd n.k n.X) (kd n.k n.Y)) / 16 + 1) (by rw [yN]; omega) (by rw [yN]; omega) (by rw [hcx]; exact cong _) (by rw [hcy]; exact cong _)
    (maxmin d1 d2) (mm_lt (kd_lt c1) (kd_lt c2))
  rw [← hκ] at K
  have Z := rg_mono (t1 := t1) (t2 := t2) (t3 := t3) (ζ := ζ) (s := 43) (r := kr n.k) (by norm_num) (by decide +kernel) (by decide +kernel) hr
  have c43 : L35.y.cl 43 = 1 := by decide +kernel
  have m43 : L35.mu t1 t2 t3 ζ 43 = ζ := by
    have e : tE ET 0 43 = 0 ∧ tE ET 1 43 = 0 ∧ tE ET 2 43 = 0 ∧ tE ET 3 43 = 1 := by decide +kernel
    unfold L35.mu mon; rw [e.1, e.2.1, e.2.2.1, e.2.2.2]; simp
  rw [c43, m43] at Z
  have S := K.add Z
  have e : κ + (kr n.k : ℂ) * ζ / 2 ^ 30 = u := by rw [hζ]; field_simp; ring
  rw [e] at S
  exact S

end K40W
