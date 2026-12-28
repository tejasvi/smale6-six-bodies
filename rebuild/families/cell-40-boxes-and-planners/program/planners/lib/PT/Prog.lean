import PT.Fast

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option linter.deprecated false
set_option maxHeartbeats 1000000

/-! # PT.Prog (k40Tm4, 2026-12-23): packed Taylor evaluator, part 13: small pieces for programs: constants and multiples in one step, scalars made in the kernel, remainders with the factor `1 / (1 - Q e)` -/

namespace PT

open Finset

/-! ## windows of several bound words at once -/

theorem lor_win {a b W : ℕ} (h : Nat.land (Nat.lor a b) W = 0) : Nat.land a W = 0 ∧ Nat.land b W = 0 := by
  have e : (a ||| b) &&& W = 0 := h
  rw [Nat.and_or_distrib_right] at e
  exact Nat.or_eq_zero_iff.mp e

/-- `a && b` for the kernel -/
def an (a b : Bool) : Bool := @Bool.rec (fun _ => Bool) false b a
theorem an_t {a b : Bool} (h : an a b = true) : a = true ∧ b = true := by cases a <;> cases b <;> simp_all [an]

/-! ## constants -/

/-- the constant `c / 2^q` for a natural number `c` -/
theorem Rg.cn {y : Ly} {μ : ℕ → ℂ} (h : Mo y μ) (q : ℕ) {c : ℕ} (hc : c < 2 ^ y.u) (hN : c < 2 * y.N) : Rg y μ 1 q c 0 c ((c : ℂ) / 2 ^ q) := by
  have := Rg.cst (μ := μ) h (q := q) (c : ℤ) 0 (a := c) (b := 0) (n := c) hN (by omega) (Int.ModEq.refl _) (Int.ModEq.refl _) (by simp) hc
  simpa using this

/-- `c - n x` (`CJ = c + J`, `J` = `2 i` times the modulus) -/
theorem Rg.csub {y : Ly} {μ : ℕ → ℂ} (h : Mo y μ) {j q a b M : ℕ} {z : ℂ} (r : Rg y μ j q a b M z) {c n J CJ i : ℕ} (hc : c < 2 ^ y.u) (hN : c < 2 * y.N) (hn : 0 < n) (hJ : J = i * (2 * y.N)) (hi : n * j ≤ i) (hCJ : CJ = c + J) :
    Rg y μ (1 + i) q (Nat.sub CJ (Nat.mul n a)) (Nat.sub J (Nat.mul n b)) (Nat.add c (Nat.mul n M)) ((c : ℂ) / 2 ^ q - n * z) := by
  have := (Rg.cn h q hc hN).sub (r.smc n hn) hJ hi
  rw [hCJ]
  have e : Nat.sub (Nat.add 0 J) (Nat.mul n b) = Nat.sub J (Nat.mul n b) := by show 0 + J - _ = J - _; rw [zero_add]
  rw [e] at this
  exact this

/-- `c + n x - x'` (`CJ = c + J`) -/
theorem Rg.cas {y : Ly} {μ : ℕ → ℂ} (h : Mo y μ) {j q a b M : ℕ} {z : ℂ} (r : Rg y μ j q a b M z) {j' a' b' M' : ℕ} {z' : ℂ} (r' : Rg y μ j' q a' b' M' z') {c n J CJ i : ℕ} (hc : c < 2 ^ y.u) (hN : c < 2 * y.N) (hn : 0 < n)
    (hJ : J = i * (2 * y.N)) (hi : j' ≤ i) (hCJ : CJ = c + J) :
    Rg y μ (n * j + 1 + i) q (Nat.sub (Nat.add (Nat.mul n a) CJ) a') (Nat.sub (Nat.add (Nat.mul n b) J) b') (Nat.add (Nat.add (Nat.mul n M) c) M') ((c : ℂ) / 2 ^ q + n * z - z') := by
  have := ((r.smc n hn).add (Rg.cn h q hc hN)).sub r' hJ hi
  rw [hCJ, add_comm ((c : ℂ) / 2 ^ q)]
  have e1 : Nat.sub (Nat.add (Nat.add (Nat.mul n a) c) J) a' = Nat.sub (Nat.add (Nat.mul n a) (c + J)) a' := by show n * a + c + J - a' = n * a + (c + J) - a'; rw [add_assoc]
  rw [e1] at this
  exact this

/-- `c - n x + x'` -/
theorem Rg.csa {y : Ly} {μ : ℕ → ℂ} (h : Mo y μ) {j q a b M : ℕ} {z : ℂ} (r : Rg y μ j q a b M z) {j' a' b' M' : ℕ} {z' : ℂ} (r' : Rg y μ j' q a' b' M' z') {c n J CJ i : ℕ} (hc : c < 2 ^ y.u) (hN : c < 2 * y.N) (hn : 0 < n)
    (hJ : J = i * (2 * y.N)) (hi : n * j ≤ i) (hCJ : CJ = c + J) :
    Rg y μ (1 + i + j') q (Nat.add (Nat.sub CJ (Nat.mul n a)) a') (Nat.add (Nat.sub J (Nat.mul n b)) b') (Nat.add (Nat.add c (Nat.mul n M)) M') ((c : ℂ) / 2 ^ q - n * z + z') :=
  (r.csub h hc hN hn hJ hi hCJ).add r'

/-- `x - c` for a natural constant (`Cm + c` = the modulus) -/
theorem Rg.subc {y : Ly} {μ : ℕ → ℂ} (h : Mo y μ) {j q a b M : ℕ} {z : ℂ} (r : Rg y μ j q a b M z) {c Cm : ℕ} (hc : c < 2 ^ y.u) (hCm : Cm + c = y.N) : Rg y μ (j + 1) q (Nat.add a Cm) b (Nat.add M c) (z - (c : ℂ) / 2 ^ q) := by
  have hNp : 0 < y.N := by unfold Ly.N; positivity
  have k := Rg.cst (μ := μ) h (q := q) (-(c : ℤ)) 0 (a := Cm) (b := 0) (n := c) (by omega) (by omega) (by rw [← hCm]; refine Int.modEq_iff_dvd.mpr ⟨-1, ?_⟩; push_cast; ring) (Int.ModEq.refl _) (by simp) hc
  have := r.add k
  have e : z + (((-(c : ℤ) : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * Complex.I) / 2 ^ q = z - (c : ℂ) / 2 ^ q := by push_cast; ring
  rw [e] at this
  exact this

/-- raw register minus a natural constant -/
theorem Rw.subc {y : Ly} {μ : ℕ → ℂ} (h : Mo y μ) {j q A1 A2 B1 B2 M : ℕ} {z : ℂ} (r : Rw y μ j q A1 A2 B1 B2 M z) {c : ℕ} (hc : c < 2 ^ y.u) (hT : 2 ^ y.u ≤ y.T) (hN : 2 ^ y.u < 2 * y.N) :
    Rw y μ (j + 1) q A1 (Nat.add A2 c) B1 B2 (Nat.add M c) (z - (c : ℂ) / 2 ^ q) := by
  have k := (Rg.cn h q hc (hc.trans hN)).raw (by rw [one_mul]; exact hT) (by omega)
  have := r.sub k
  exact this

/-! ## scalars: residues modulo `2^64` -/

/-- a small integer from its residue -/
theorem land64 {x : ℕ} {v : ℤ} (h : (x : ℤ) ≡ v [ZMOD 2 ^ 64]) (h0 : 0 ≤ v) (h1 : v < 2 ^ 64) : ((Nat.land x (2 ^ 64 - 1) : ℕ) : ℤ) = v := by
  have e : Nat.land x (2 ^ 64 - 1) = x % 2 ^ 64 := Nat.and_two_pow_sub_one_eq_mod _ _
  rw [e, Int.natCast_mod, show ((2 ^ 64 : ℕ) : ℤ) = 2 ^ 64 by norm_num, show (x : ℤ) % 2 ^ 64 = v % 2 ^ 64 from h]
  exact Int.emod_eq_of_lt h0 h1

/-- real part of the square, offset `H2`: `X`, `Y` residues of `x`, `y` -/
def s2r (cA X Y : ℕ) : ℕ := Nat.land (Nat.sub (Nat.add (Nat.mul X X) cA) (Nat.mul Y Y)) (nat_lit 18446744073709551615)
def s2i (H2 X Y : ℕ) : ℕ := Nat.land (Nat.add (Nat.mul (Nat.add X X) Y) H2) (nat_lit 18446744073709551615)
/-- the cube -/
def s3r (H3 X X2 Y2 : ℕ) : ℕ := Nat.land (Nat.add (Nat.mul X (Nat.sub (Nat.add X2 (nat_lit 0x1000000000000000000000000000000000)) (Nat.mul (nat_lit 3) Y2))) H3) (nat_lit 18446744073709551615)
def s3i (H3 Y X2 Y2 : ℕ) : ℕ := Nat.land (Nat.add (Nat.mul Y (Nat.sub (Nat.add (Nat.mul (nat_lit 3) X2) (nat_lit 0x1000000000000000000000000000000000)) Y2)) H3) (nat_lit 18446744073709551615)

theorem res_bd {X : ℕ} {x : ℤ} {H : ℕ} (hX : (X : ℤ) = 2 ^ 64 + x) (hx : |x| ≤ H) (hH : H ≤ 2 ^ 20) : X ≤ 2 ^ 65 := by
  have := (abs_le.mp hx).2
  have h2 : (H : ℤ) ≤ 2 ^ 20 := by exact_mod_cast hH
  have : (X : ℤ) ≤ ((2 ^ 65 : ℕ) : ℤ) := by push_cast; linarith
  exact_mod_cast this

theorem s2r_eq {X Y H H2 cA : ℕ} {x y : ℤ} (hX : (X : ℤ) = 2 ^ 64 + x) (hY : (Y : ℤ) = 2 ^ 64 + y) (hx : |x| ≤ H) (hy : |y| ≤ H) (hH : H ≤ 2 ^ 20) (hH2 : 2 * H ^ 2 ≤ H2) (hH3 : H2 ≤ 2 ^ 62) (hcA : cA = H2 + 2 ^ 130) :
    ((s2r cA X Y : ℕ) : ℤ) = H2 + (x ^ 2 - y ^ 2) := by
  have bY := res_bd hY hy hH
  have hle : Y * Y ≤ X * X + cA := by
    have : Y * Y ≤ 2 ^ 65 * 2 ^ 65 := Nat.mul_le_mul bY bY
    have : (2 : ℕ) ^ 65 * 2 ^ 65 = 2 ^ 130 := by norm_num
    omega
  have sx : x ^ 2 ≤ (H : ℤ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have sy : y ^ 2 ≤ (H : ℤ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have h2 : 2 * (H : ℤ) ^ 2 ≤ H2 := by exact_mod_cast hH2
  have h3 : (H2 : ℤ) ≤ 2 ^ 62 := by exact_mod_cast hH3
  refine land64 (x := X * X + cA - Y * Y) ?_ (by nlinarith [sq_nonneg x, sq_nonneg y]) (by nlinarith [sq_nonneg x, sq_nonneg y])
  rw [Nat.cast_sub hle]
  push_cast
  rw [hX, hY, hcA]
  refine Int.modEq_iff_dvd.mpr ⟨-(2 * x - 2 * y + 2 ^ 66), ?_⟩
  push_cast; ring

theorem s2i_eq {X Y H H2 : ℕ} {x y : ℤ} (hX : (X : ℤ) = 2 ^ 64 + x) (hY : (Y : ℤ) = 2 ^ 64 + y) (hx : |x| ≤ H) (hy : |y| ≤ H) (hH2 : 2 * H ^ 2 ≤ H2) (hH3 : H2 ≤ 2 ^ 62) :
    ((s2i H2 X Y : ℕ) : ℤ) = H2 + 2 * x * y := by
  have sxy : |x * y| ≤ (H : ℤ) ^ 2 := by rw [abs_mul, sq]; exact mul_le_mul hx hy (abs_nonneg _) (by positivity)
  obtain ⟨l, u⟩ := abs_le.mp sxy
  have h2 : 2 * (H : ℤ) ^ 2 ≤ H2 := by exact_mod_cast hH2
  have h3 : (H2 : ℤ) ≤ 2 ^ 62 := by exact_mod_cast hH3
  refine land64 (x := (X + X) * Y + H2) ?_ (by linarith) (by linarith)
  push_cast
  rw [hX, hY]
  refine Int.modEq_iff_dvd.mpr ⟨-(2 ^ 65 + 2 * x + 2 * y), ?_⟩
  ring

theorem cube_bd {x y : ℤ} {H : ℕ} (hx : |x| ≤ H) (hy : |y| ≤ H) : |x * (x ^ 2 - 3 * y ^ 2)| ≤ 3 * (H : ℤ) ^ 3 := by
  rw [abs_mul]
  have sx : x ^ 2 ≤ (H : ℤ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have sy : y ^ 2 ≤ (H : ℤ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have h1 : |x ^ 2 - 3 * y ^ 2| ≤ 3 * (H : ℤ) ^ 2 := abs_le.mpr ⟨by nlinarith [sq_nonneg x], by nlinarith [sq_nonneg y, sq_nonneg (H : ℤ)]⟩
  calc |x| * |x ^ 2 - 3 * y ^ 2| ≤ H * (3 * (H : ℤ) ^ 2) := mul_le_mul hx h1 (abs_nonneg _) (by positivity)
    _ = 3 * (H : ℤ) ^ 3 := by ring

theorem s3r_eq {X Y H H3 : ℕ} {x y : ℤ} (hX : (X : ℤ) = 2 ^ 64 + x) (hY : (Y : ℤ) = 2 ^ 64 + y) (hx : |x| ≤ H) (hy : |y| ≤ H) (hH : H ≤ 2 ^ 20) (hH2 : 3 * H ^ 3 ≤ H3) (hH3 : H3 ≤ 2 ^ 62) :
    ((s3r H3 X (Nat.mul X X) (Nat.mul Y Y) : ℕ) : ℤ) = H3 + x * (x ^ 2 - 3 * y ^ 2) := by
  have bY := res_bd hY hy hH
  have hle : 3 * (Y * Y) ≤ X * X + 0x1000000000000000000000000000000000 := by
    have : Y * Y ≤ 2 ^ 65 * 2 ^ 65 := Nat.mul_le_mul bY bY
    norm_num at this ⊢; omega
  obtain ⟨l, u⟩ := abs_le.mp (cube_bd hx hy)
  have h2 : 3 * (H : ℤ) ^ 3 ≤ H3 := by exact_mod_cast hH2
  have h3 : (H3 : ℤ) ≤ 2 ^ 62 := by exact_mod_cast hH3
  refine land64 (x := X * (X * X + 0x1000000000000000000000000000000000 - 3 * (Y * Y)) + H3) ?_ (by linarith) (by linarith)
  push_cast [Nat.cast_sub hle]
  rw [hX, hY]
  refine Int.modEq_iff_dvd.mpr ⟨-((x ^ 2 - 3 * y ^ 2) + (x + 2 ^ 64) * (2 ^ 68 - 2 * 2 ^ 64 + 2 * x - 6 * y)), ?_⟩
  ring

theorem s3i_eq {X Y H H3 : ℕ} {x y : ℤ} (hX : (X : ℤ) = 2 ^ 64 + x) (hY : (Y : ℤ) = 2 ^ 64 + y) (hx : |x| ≤ H) (hy : |y| ≤ H) (hH : H ≤ 2 ^ 20) (hH2 : 3 * H ^ 3 ≤ H3) (hH3 : H3 ≤ 2 ^ 62) :
    ((s3i H3 Y (Nat.mul X X) (Nat.mul Y Y) : ℕ) : ℤ) = H3 + y * (3 * x ^ 2 - y ^ 2) := by
  have bY := res_bd hY hy hH
  have hle : Y * Y ≤ 3 * (X * X) + 0x1000000000000000000000000000000000 := by
    have : Y * Y ≤ 2 ^ 65 * 2 ^ 65 := Nat.mul_le_mul bY bY
    norm_num at this ⊢; omega
  obtain ⟨l, u⟩ := abs_le.mp (cube_bd hy hx)
  have h2 : 3 * (H : ℤ) ^ 3 ≤ H3 := by exact_mod_cast hH2
  have h3 : (H3 : ℤ) ≤ 2 ^ 62 := by exact_mod_cast hH3
  refine land64 (x := Y * (3 * (X * X) + 0x1000000000000000000000000000000000 - Y * Y) + H3) ?_ (by linarith) (by linarith)
  push_cast [Nat.cast_sub hle]
  rw [hX, hY]
  refine Int.modEq_iff_dvd.mpr ⟨-((3 * x ^ 2 - y ^ 2) + (y + 2 ^ 64) * (2 ^ 68 + 2 * 2 ^ 64 + 6 * x - 2 * y)), ?_⟩
  ring

/-- residue of an offset coded number: `l = H + x`, `Hm + H = 2^64` -/
theorem res_eq {l H Hm : ℕ} {x : ℤ} (hx : (l : ℤ) = H + x) (hH : Hm + H = 2 ^ 64) : ((Nat.add l Hm : ℕ) : ℤ) = 2 ^ 64 + x := by
  show ((l + Hm : ℕ) : ℤ) = _
  have : (Hm : ℤ) + H = 2 ^ 64 := by exact_mod_cast hH
  push_cast; rw [hx]; linarith

theorem off_bd {l H : ℕ} (h : l ≤ 2 * H) : |(l : ℤ) - H| ≤ H := abs_le.mpr ⟨by omega, by omega⟩

/-! ## the constant near `1 / (81 lam)` -/

/-- the core: `c = (x K / D + δ1) + i (- y K / D + δ2)` with `D = 81 (x^2 + y^2)` -/
theorem inv81_core {x y c1 c2 d1 d2 D K : ℝ} (hD : D = 81 * (x ^ 2 + y ^ 2)) (hD0 : 0 < D) (h1 : c1 = x * K / D + d1) (h2 : c2 = -(y * K / D) + d2) :
    (81 : ℂ) * (((c1 : ℂ) + (c2 : ℂ) * Complex.I) * ((x : ℂ) + (y : ℂ) * Complex.I)) = K + 81 * (((d1 : ℂ) + (d2 : ℂ) * Complex.I) * ((x : ℂ) + (y : ℂ) * Complex.I)) := by
  have hD1 : (D : ℂ) ≠ 0 := by exact_mod_cast hD0.ne'
  have dC : (D : ℂ) = 81 * ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) := by exact_mod_cast hD
  have e1 : (c1 : ℂ) * D = x * K + d1 * D := by
    have : c1 * D = x * K + d1 * D := by rw [h1]; field_simp
    exact_mod_cast this
  have e2 : (c2 : ℂ) * D = -(y * K) + d2 * D := by
    have : c2 * D = -(y * K) + d2 * D := by rw [h2]; field_simp
    exact_mod_cast this
  refine mul_right_cancel₀ hD1 ?_
  linear_combination 81 * ((x : ℂ) + y * Complex.I) * e1 + 81 * Complex.I * ((x : ℂ) + y * Complex.I) * e2 - (K : ℂ) * dC - 81 * (y : ℂ) ^ 2 * K * Complex.I_sq

/-- **the constant near `1 / (81 lam)`**: `l1 K / D`, `H K / D`, `(2 H - l2) K / D` with `D = 81 (x^2 + y^2)` -/
theorem inv81 {l1 l2 H D K q p : ℕ} {x y : ℤ} (h1 : (l1 : ℤ) = H + x) (h2 : (l2 : ℤ) = H + y) (hl1 : l1 ≤ 2 * H) (hl2 : l2 ≤ 2 * H) (hD : (D : ℤ) = 81 * (x ^ 2 + y ^ 2)) (hD0 : 0 < D) (hK : K = 2 ^ (q + p)) (hH : 324 * H * 2 ^ 24 ≤ K)
    {n1 n0 n2 : ℕ} (hn1 : n1 = l1 * K / D) (hn0 : n0 = H * K / D) (hn2 : n2 = (2 * H - l2) * K / D) {c1 c2 : ℤ} (hc1 : (n1 : ℤ) = n0 + c1) (hc2 : (n2 : ℤ) = n0 + c2) :
    ‖(81 : ℂ) * (((c1 : ℂ) + (c2 : ℂ) * Complex.I) / 2 ^ q * (((x : ℂ) + (y : ℂ) * Complex.I) / 2 ^ p)) - 1‖ ≤ 1 / 2 ^ 24 := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD0
  have fl : ∀ n : ℕ, ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ ((n / D : ℕ) : ℝ) = (n : ℝ) / D - t := fun n => by
    refine ⟨(n : ℝ) / D - ((n / D : ℕ) : ℝ), ?_, ?_, by ring⟩
    · rw [sub_nonneg]; exact Nat.cast_div_le
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hDr]
      have h3 := Nat.div_add_mod n D
      have h4 := Nat.mod_lt n hD0
      have : n < (1 + n / D) * D := by rw [add_mul, one_mul, mul_comm (n / D)]; omega
      exact_mod_cast this
  obtain ⟨t1, a1, b1, e1⟩ := fl (l1 * K)
  obtain ⟨t0, a0, b0, e0⟩ := fl (H * K)
  obtain ⟨t2, a2, b2, e2⟩ := fl ((2 * H - l2) * K)
  rw [← hn1] at e1
  rw [← hn0] at e0
  rw [← hn2] at e2
  have r1 : (l1 : ℝ) = H + x := by exact_mod_cast h1
  have r2 : (l2 : ℝ) = H + y := by exact_mod_cast h2
  have r3 : ((2 * H - l2 : ℕ) : ℝ) = H - y := by rw [Nat.cast_sub hl2]; push_cast; rw [r2]; ring
  have rD : (D : ℝ) = 81 * ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) := by exact_mod_cast hD
  have rK : (K : ℝ) = 2 ^ q * 2 ^ p := by rw [hK, pow_add]; push_cast; ring
  have s1 : (c1 : ℝ) = x * K / D + (t0 - t1) := by
    have : (n1 : ℝ) = n0 + c1 := by exact_mod_cast hc1
    rw [e1, e0] at this; push_cast at this; rw [r1] at this
    have e : ((H : ℝ) + x) * K / D = H * K / D + x * K / D := by ring
    linarith
  have s2 : (c2 : ℝ) = -(y * K / D) + (t0 - t2) := by
    have : (n2 : ℝ) = n0 + c2 := by exact_mod_cast hc2
    rw [e2, e0, Nat.cast_mul, r3] at this; push_cast at this
    have e : ((H : ℝ) - y) * K / D = H * K / D - y * K / D := by ring
    linarith
  have key := inv81_core rD hDr s1 s2
  have hKr : (0 : ℝ) < K := by rw [rK]; positivity
  have hK1 : (K : ℂ) ≠ 0 := by exact_mod_cast hKr.ne'
  have kC : (K : ℂ) = 2 ^ q * 2 ^ p := by exact_mod_cast rK
  have e : (81 : ℂ) * (((c1 : ℂ) + (c2 : ℂ) * Complex.I) / 2 ^ q * (((x : ℂ) + (y : ℂ) * Complex.I) / 2 ^ p)) - 1 = 81 * ((((t0 - t1 : ℝ) : ℂ) + ((t0 - t2 : ℝ) : ℂ) * Complex.I) * ((x : ℂ) + (y : ℂ) * Complex.I)) / K := by
    have k2 : (81 : ℂ) * (((c1 : ℂ) + (c2 : ℂ) * Complex.I) / 2 ^ q * (((x : ℂ) + (y : ℂ) * Complex.I) / 2 ^ p)) = 81 * (((c1 : ℂ) + (c2 : ℂ) * Complex.I) * ((x : ℂ) + (y : ℂ) * Complex.I)) / K := by rw [kC]; field_simp
    rw [k2, sub_eq_iff_eq_add, div_add_one hK1]
    congr 1
    push_cast at key ⊢
    linear_combination key
  rw [e, norm_div, norm_mul, norm_mul]
  have n1' : ‖((t0 - t1 : ℝ) : ℂ) + ((t0 - t2 : ℝ) : ℂ) * Complex.I‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have := abs_le.mpr (⟨by linarith, by linarith⟩ : -1 ≤ t0 - t1 ∧ t0 - t1 ≤ 1)
    have := abs_le.mpr (⟨by linarith, by linarith⟩ : -1 ≤ t0 - t2 ∧ t0 - t2 ≤ 1)
    linarith
  have n2' : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ 2 * H := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast, Complex.norm_intCast]
    have b1 : |x| ≤ H := abs_le.mpr ⟨by omega, by omega⟩
    have b2 : |y| ≤ H := abs_le.mpr ⟨by omega, by omega⟩
    have b1' : |(x : ℝ)| ≤ H := by exact_mod_cast b1
    have b2' : |(y : ℝ)| ≤ H := by exact_mod_cast b2
    linarith
  have nK : ‖(K : ℂ)‖ = K := Complex.norm_natCast K
  have n81 : ‖(81 : ℂ)‖ = 81 := by norm_num
  rw [nK, n81, div_le_div_iff₀ hKr (by positivity), one_mul]
  have hH' : (324 : ℝ) * H * 2 ^ 24 ≤ K := by exact_mod_cast hH
  have := mul_le_mul n1' n2' (norm_nonneg _) (by norm_num)
  nlinarith

/-! ## remainders -/

/-- `2^32 315/128 e^4 / (1 - 11/10 e)` for `e = E / 2^28`, rounded up -/
def tk (E : ℕ) : ℕ := Nat.add (Nat.div (Nat.mul (sqr1 (nat_lit 28) (sqr1 (nat_lit 28) E)) (nat_lit 105696460800)) (Nat.sub (nat_lit 2684354560) (Nat.mul (nat_lit 11) E))) (nat_lit 1)
/-- `2^26 10/3 e^4 / (1 - e) + 512` for `e = E / 2^26` -/
def tv (E : ℕ) : ℕ := Nat.add (Nat.div (Nat.mul (sqr1 (nat_lit 26) (sqr1 (nat_lit 26) E)) (nat_lit 671088640)) (Nat.mul (nat_lit 3) (Nat.sub (nat_lit 67108864) E))) (nat_lit 513)

theorem div_ge {n d : ℕ} {x : ℝ} (hd : 0 < d) (h : x * d ≤ n) : x ≤ ((n / d : ℕ) : ℝ) + 1 := by
  have h3 := Nat.div_add_mod n d
  have h4 := Nat.mod_lt n hd
  have h5 : n ≤ (n / d + 1) * d := by rw [add_mul, one_mul, mul_comm (n / d)]; omega
  have h6 : (n : ℝ) ≤ ((n / d : ℕ) + 1) * d := by exact_mod_cast h5
  exact le_of_mul_le_mul_right (h.trans h6) (by exact_mod_cast hd)

theorem sqr2_ge (q E : ℕ) : ((E : ℝ) / 2 ^ q) ^ 4 * 2 ^ q ≤ (sqr1 q (sqr1 q E) : ℝ) := by
  have hp : (0 : ℝ) < 2 ^ q := by positivity
  have h1 := sqr1_ge q E
  have h2 := sqr1_ge q (sqr1 q E)
  have h4 : ((E : ℝ) ^ 2 / 2 ^ q) ^ 2 ≤ (sqr1 q E : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have e : ((E : ℝ) / 2 ^ q) ^ 4 * 2 ^ q = ((E : ℝ) ^ 2 / 2 ^ q) ^ 2 / 2 ^ q := by field_simp
  rw [e]; exact (div_le_div_of_nonneg_right h4 hp.le).trans h2

theorem tk_ge {E : ℕ} (hE : E ≤ 201326592) : 315 / 128 * ((E : ℝ) / 2 ^ 28) ^ 4 / (1 - 11 / 10 * ((E : ℝ) / 2 ^ 28)) * 2 ^ 32 ≤ (tk E : ℝ) := by
  have h1 := sqr2_ge 28 E
  have hE' : (E : ℝ) ≤ 201326592 := by exact_mod_cast hE
  have hd : 0 < 2684354560 - 11 * E := by omega
  have ed : ((2684354560 - 11 * E : ℕ) : ℝ) = 2684354560 - 11 * E := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hq : (0 : ℝ) < 1 - 11 / 10 * ((E : ℝ) / 2 ^ 28) := by norm_num; linarith
  have key := div_ge (n := sqr1 28 (sqr1 28 E) * 105696460800) (d := 2684354560 - 11 * E) (x := 315 / 128 * ((E : ℝ) / 2 ^ 28) ^ 4 / (1 - 11 / 10 * ((E : ℝ) / 2 ^ 28)) * 2 ^ 32) hd (by
    rw [ed]
    have e : 315 / 128 * ((E : ℝ) / 2 ^ 28) ^ 4 / (1 - 11 / 10 * ((E : ℝ) / 2 ^ 28)) * 2 ^ 32 * (2684354560 - 11 * E) = ((E : ℝ) / 2 ^ 28) ^ 4 * 2 ^ 28 * 105696460800 := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hq.ne']; ring
    rw [e]; push_cast
    exact mul_le_mul_of_nonneg_right h1 (by norm_num))
  refine key.trans (le_of_eq ?_)
  show _ = ((sqr1 28 (sqr1 28 E) * 105696460800 / (2684354560 - 11 * E) + 1 : ℕ) : ℝ)
  push_cast; ring

theorem tv_ge {E : ℕ} (hE : E ≤ 50331648) : 10 / 3 * ((E : ℝ) / 2 ^ 26) ^ 4 / (1 - (E : ℝ) / 2 ^ 26) * 2 ^ 26 + 512 ≤ (tv E : ℝ) := by
  have h1 := sqr2_ge 26 E
  have hE' : (E : ℝ) ≤ 50331648 := by exact_mod_cast hE
  have hd : 0 < 3 * (67108864 - E) := by omega
  have ed : ((3 * (67108864 - E) : ℕ) : ℝ) = 3 * (67108864 - E) := by rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
  have hq : (0 : ℝ) < 1 - (E : ℝ) / 2 ^ 26 := by norm_num; linarith
  have key := div_ge (n := sqr1 26 (sqr1 26 E) * 671088640) (d := 3 * (67108864 - E)) (x := 10 / 3 * ((E : ℝ) / 2 ^ 26) ^ 4 / (1 - (E : ℝ) / 2 ^ 26) * 2 ^ 26) hd (by
    rw [ed]
    have e : 10 / 3 * ((E : ℝ) / 2 ^ 26) ^ 4 / (1 - (E : ℝ) / 2 ^ 26) * 2 ^ 26 * (3 * (67108864 - E)) = ((E : ℝ) / 2 ^ 26) ^ 4 * 2 ^ 26 * 671088640 := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hq.ne']; ring
    rw [e]; push_cast
    exact mul_le_mul_of_nonneg_right h1 (by norm_num))
  have e2 : (tv E : ℝ) = ((sqr1 26 (sqr1 26 E) * 671088640 / (3 * (67108864 - E)) : ℕ) : ℝ) + 513 := by
    show ((sqr1 26 (sqr1 26 E) * 671088640 / (3 * (67108864 - E)) + 513 : ℕ) : ℝ) = _
    push_cast; ring
  rw [e2]; linarith

/-- the remainders stay small -/
theorem tk_lt {E : ℕ} (hE : E ≤ 201326592) : tk E < 2 ^ 40 := by
  have h1 : sqr1 28 E ≤ 2 ^ 28 := by
    show (E * E) >>> 28 + 1 ≤ _
    rw [Nat.shiftRight_eq_div_pow]
    have : E * E ≤ 201326592 * 201326592 := Nat.mul_le_mul hE hE
    omega
  have h2 : sqr1 28 (sqr1 28 E) ≤ 2 ^ 28 + 1 := by
    show (sqr1 28 E * sqr1 28 E) >>> 28 + 1 ≤ _
    rw [Nat.shiftRight_eq_div_pow]
    have : sqr1 28 E * sqr1 28 E ≤ 2 ^ 28 * 2 ^ 28 := Nat.mul_le_mul h1 h1
    omega
  show sqr1 28 (sqr1 28 E) * 105696460800 / (2684354560 - 11 * E) + 1 < _
  have hd : 469762048 ≤ 2684354560 - 11 * E := by omega
  have h3 : sqr1 28 (sqr1 28 E) * 105696460800 / (2684354560 - 11 * E) ≤ (2 ^ 28 + 1) * 105696460800 / 469762048 := Nat.div_le_div (Nat.mul_le_mul_right _ h2) hd (by norm_num)
  have h4 : (2 ^ 28 + 1) * 105696460800 / 469762048 < 2 ^ 39 := by norm_num
  omega
theorem tv_lt {E : ℕ} (hE : E ≤ 50331648) : tv E < 2 ^ 40 := by
  have h1 : sqr1 26 E ≤ 2 ^ 26 := by
    show (E * E) >>> 26 + 1 ≤ _
    rw [Nat.shiftRight_eq_div_pow]
    have : E * E ≤ 50331648 * 50331648 := Nat.mul_le_mul hE hE
    omega
  have h2 : sqr1 26 (sqr1 26 E) ≤ 2 ^ 26 + 1 := by
    show (sqr1 26 E * sqr1 26 E) >>> 26 + 1 ≤ _
    rw [Nat.shiftRight_eq_div_pow]
    have : sqr1 26 E * sqr1 26 E ≤ 2 ^ 26 * 2 ^ 26 := Nat.mul_le_mul h1 h1
    omega
  show sqr1 26 (sqr1 26 E) * 671088640 / (3 * (67108864 - E)) + 513 < _
  have hd : 50331648 ≤ 3 * (67108864 - E) := by omega
  have h3 : sqr1 26 (sqr1 26 E) * 671088640 / (3 * (67108864 - E)) ≤ (2 ^ 26 + 1) * 671088640 / 50331648 := Nat.div_le_div (Nat.mul_le_mul_right _ h2) hd (by norm_num)
  have h4 : (2 ^ 26 + 1) * 671088640 / 50331648 < 2 ^ 39 := by norm_num
  omega

end PT
#print axioms PT.s3i_eq
#print axioms PT.inv81
#print axioms PT.tk_ge
#print axioms PT.tv_ge
#print axioms PT.tk_lt
#print axioms PT.tv_lt
