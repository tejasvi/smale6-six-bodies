import PT.Root

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.deprecated false
set_option maxHeartbeats 1000000

/-! # PT.Let (k40Tm4, 2026-12-23): packed Taylor evaluator, part 9: letters at register level

* `Rg.smc`: small multiple of a clean register; `Rg.sca`: a scalar `(l1 - H) + i (l2 - H)` (offset coded, made by the kernel) times a register;
* `Rg.totM`: the total of a bound word; `Rg.slk`: a larger rest;
* `tl4`, `tl3`: the remainders of the root series as natural numbers. -/

namespace PT

open Finset

/-! ## small multiples and scalars -/

theorem Rg.smc {y : Ly} {μ : ℕ → ℂ} {j q a b M : ℕ} {z : ℂ} (r : Rg y μ j q a b M z) (n : ℕ) (hn : 0 < n) : Rg y μ (n * j) q (Nat.mul n a) (Nat.mul n b) (Nat.mul n M) (n * z) := by
  obtain ⟨⟨f, g, m, s0, s1, s2, s3, s4, s5, s6⟩, ha, hb⟩ := r
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨⟨fun s => (n : ℤ) * f s, fun s => (n : ℤ) * g s, fun d => n * m d, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [cx_nat]; exact sup_smul s0 _
  · rw [ev_smul]; show ((n * a : ℕ) : ℤ) ≡ _ [ZMOD _]; push_cast; exact s1.mul_left _
  · rw [ev_smul]; show ((n * b : ℕ) : ℤ) ≡ _ [ZMOD _]; push_cast; exact s2.mul_left _
  · show n * M = _; rw [s3, nd_smul]
  · intro d hd; rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left (s4 d hd) hn
  · intro d hd; rw [cx_nat, cn_smul, Complex.norm_natCast]; push_cast; exact mul_le_mul_of_nonneg_left (s5 d hd) hn0
  · rw [cx_nat, val_smul, show (n : ℂ) * z * 2 ^ q - n * val y μ (cx f g) = n * (z * 2 ^ q - val y μ (cx f g)) by ring, norm_mul, Complex.norm_natCast]; push_cast; exact mul_le_mul_of_nonneg_left s6 hn0
  · show n * a < _; rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left ha hn
  · show n * b < _; rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hb hn

theorem cx_sca (f g : ℕ → ℤ) (x x' : ℤ) : cx (fun s => x * f s - x' * g s) (fun s => x * g s + x' * f s) = fun s => ((x : ℂ) + (x' : ℂ) * Complex.I) * cx f g s := by
  funext s; unfold cx; push_cast; linear_combination (-(x' : ℂ) * (g s : ℂ)) * Complex.I_sq

/-- **a scalar times a register**: the scalar is `x + i x'` with `x = l1 - H`, `x' = l2 - H` -/
theorem Rg.sca {y : Ly} {μ : ℕ → ℂ} {j q a b M : ℕ} {z : ℂ} (r : Rg y μ j q a b M z) {WM k' : ℕ} (hWM : WM = nd (2 ^ y.W) (y.D + 2) (fun _ => 2 ^ y.W - 2 ^ k')) (hk : k' ≤ y.W)
    (hu : j * 2 ^ y.u ≤ 2 ^ y.W) (w : Nat.land M WM = 0) {l1 l2 H n HB : ℕ} {x x' : ℤ} (hx : (l1 : ℤ) = H + x) (hx' : (l2 : ℤ) = H + x') (hl1 : l1 ≤ HB) (hl2 : l2 ≤ HB) (hl3 : H ≤ HB) (hn : x ^ 2 + x' ^ 2 ≤ (n : ℤ) ^ 2)
    (hnT : n * 2 ^ k' ≤ y.T) (hH : 4 * j * HB ≤ 8192 * y.N) :
    Rw y μ 1 q (Nat.add (Nat.mul l1 a) (Nat.mul H b)) (Nat.add (Nat.mul l2 b) (Nat.mul H a)) (Nat.add (Nat.mul l1 b) (Nat.mul l2 a)) (Nat.add (Nat.mul H b) (Nat.mul H a)) (Nat.mul n M)
      (((x : ℂ) + (x' : ℂ) * Complex.I) * z) := by
  obtain ⟨⟨f, g, m, s0, s1, s2, s3, s4, s5, s6⟩, ha, hb⟩ := r
  have w1 := win_eq (W := y.W) (n := y.D + 2) hk hWM (m := m) (fun d hd => (s4 d hd).trans_le hu) (by rw [← s3]; exact w)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnx : ‖(x : ℂ) + (x' : ℂ) * Complex.I‖ ≤ n := by
    rw [Complex.norm_def, Complex.normSq_apply]
    refine Real.sqrt_le_iff.mpr ⟨hn0, ?_⟩
    have : ((x : ℝ) ^ 2 + (x' : ℝ) ^ 2) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hn
    simp; nlinarith
  have sz : ∀ {l l' u v : ℕ}, l + l' ≤ 2 * HB → u < j * (2 * y.N) → v < j * (2 * y.N) → l * u + l' * v ≤ 1 * (8192 * y.N ^ 2) := fun {l l' u v} h h1 h2 => by
    rw [one_mul]
    calc l * u + l' * v ≤ l * (j * (2 * y.N)) + l' * (j * (2 * y.N)) := Nat.add_le_add (Nat.mul_le_mul_left _ h1.le) (Nat.mul_le_mul_left _ h2.le)
      _ = (l + l') * (j * (2 * y.N)) := by ring
      _ ≤ 2 * HB * (j * (2 * y.N)) := Nat.mul_le_mul_right _ h
      _ = 4 * j * HB * y.N := by ring
      _ ≤ 8192 * y.N * y.N := Nat.mul_le_mul_right _ hH
      _ = 8192 * y.N ^ 2 := by ring
  refine ⟨⟨fun s => x * f s - x' * g s, fun s => x * g s + x' * f s, fun d => n * m d, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨sz (by omega) ha hb, sz (by omega) hb ha⟩, ⟨sz (by omega) hb ha, sz (by omega) hb ha⟩⟩
  · rw [ev_sub, ev_smul, ev_smul]
    show ((l1 * a + H * b : ℕ) : ℤ) - ((l2 * b + H * a : ℕ) : ℤ) ≡ _ [ZMOD _]
    push_cast
    rw [hx, hx', show ((H : ℤ) + x) * a + H * b - ((H + x') * b + H * a) = x * a - x' * b by ring]
    exact (s1.mul_left _).sub (s2.mul_left _)
  · rw [ev_add, ev_smul, ev_smul]
    show ((l1 * b + l2 * a : ℕ) : ℤ) - ((H * b + H * a : ℕ) : ℤ) ≡ _ [ZMOD _]
    push_cast
    rw [hx, hx', show ((H : ℤ) + x) * b + (H + x') * a - (H * b + H * a) = x * b + x' * a by ring]
    exact (s2.mul_left _).add (s1.mul_left _)
  · show n * M = _; rw [s3, nd_smul]
  · intro d hd; rw [one_mul]
    exact (Nat.mul_le_mul_left n (w1 d hd).le).trans hnT
  · intro d hd; rw [cx_sca, cn_smul]; push_cast; exact mul_le_mul hnx (s5 d hd) (cn_nonneg _ _ _) hn0
  · intro s hs hK; rw [cx_sca]; show ‖_ * cx f g s‖ ≤ _; rw [s0 s hs hK, mul_zero, norm_zero]; positivity
  · rw [cx_sca, val_smul, show ((x : ℂ) + x' * Complex.I) * z * 2 ^ q - ((x : ℂ) + x' * Complex.I) * val y μ (cx f g) = ((x : ℂ) + x' * Complex.I) * (z * 2 ^ q - val y μ (cx f g)) by ring, norm_mul]
    push_cast; exact mul_le_mul hnx s6 (norm_nonneg _) hn0

/-- the distance of an offset coded number from its offset -/
def adf (l H : ℕ) : ℕ := Nat.add (Nat.sub l H) (Nat.sub H l)
theorem adf_eq {l H : ℕ} {x : ℤ} (hx : (l : ℤ) = H + x) : adf l H = x.natAbs := by
  show l - H + (H - l) = _; omega
theorem adf2 {l1 l2 H : ℕ} {x x' : ℤ} (hx : (l1 : ℤ) = H + x) (hx' : (l2 : ℤ) = H + x') : x ^ 2 + x' ^ 2 ≤ ((Nat.add (adf l1 H) (adf l2 H) : ℕ) : ℤ) ^ 2 := by
  show _ ≤ ((adf l1 H + adf l2 H : ℕ) : ℤ) ^ 2
  rw [adf_eq hx, adf_eq hx']
  push_cast
  rw [← sq_abs x, ← sq_abs x']
  nlinarith [abs_nonneg x, abs_nonneg x']

/-! ## totals and rests -/

/-- **the total of a bound word** (one remainder): `|z| 2^q ≤ M mod (2^W - 1)` -/
theorem Rg.totM {y : Ly} {μ : ℕ → ℂ} (h : Mo y μ) {j q a b M : ℕ} {z : ℂ} (r : Rg y μ j q a b M z) {X1 : ℕ} (hX : X1 = 2 ^ y.W - 1) (hu : (y.D + 2) * (j * 2 ^ y.u) < 2 ^ y.W - 1) :
    ‖z‖ * 2 ^ q ≤ (Nat.mod M X1 : ℕ) := by
  obtain ⟨⟨f, g, m, s0, s1, s2, s3, s4, s5, s6⟩, ha, hb⟩ := r
  have hs : ∑ d ∈ range (y.D + 2), m d < 2 ^ y.W - 1 := by
    refine lt_of_le_of_lt ((sum_le_card_nsmul _ _ (j * 2 ^ y.u) fun d hd => (s4 d (mem_range.mp hd)).le).trans ?_) hu
    rw [card_range, smul_eq_mul]
  have e : Nat.mod M X1 = ∑ d ∈ range (y.D + 2), m d := by
    have := nd_fold (X := 2 ^ y.W) (n := y.D + 2) (d := 0) (w := m) Nat.one_le_two_pow (fun _ _ _ => Nat.zero_le _) hs
    rw [zero_add, pow_one, pow_zero, mul_one] at this
    rw [s3, hX]; exact this
  rw [e, show y.D + 2 = y.D + 1 + 1 by ring, sum_range_succ, Nat.cast_add, Nat.cast_sum]
  have v := (val_le h (cx f g)).trans (sum_le_sum fun i hi => s5 i (Nat.lt_succ_iff.mp (mem_range.mp hi)))
  have n2 : ‖z * 2 ^ q‖ = ‖z‖ * 2 ^ q := by rw [norm_mul, norm_pow]; norm_num
  rw [← n2]
  have : z * 2 ^ q = val y μ (cx f g) + (z * 2 ^ q - val y μ (cx f g)) := by ring
  rw [this]; exact (norm_add_le _ _).trans (add_le_add v s6)

/-- **a larger rest**: the register of `z` serves for every `z'` near `z` -/
theorem Rg.slk {y : Ly} {μ : ℕ → ℂ} {j q a b M : ℕ} {z : ℂ} (r : Rg y μ j q a b M z) {z' : ℂ} {t hs : ℕ} (hh : hs = y.W * (y.D + 1)) (ht : ‖z' - z‖ * 2 ^ q ≤ t) (hu : t < 2 ^ y.u) :
    Rg y μ (j + 1) q a b (Nat.add M (Nat.shiftLeft t hs)) z' := by
  obtain ⟨⟨f, g, m, s0, s1, s2, s3, s4, s5, s6⟩, ha, hb⟩ := r
  refine ⟨⟨f, g, fun d => m d + if d = y.D + 1 then t else 0, s0, s1, s2, ?_, ?_, ?_, ?_⟩, ha.trans_le (Nat.mul_le_mul_right _ (Nat.le_succ j)), hb.trans_le (Nat.mul_le_mul_right _ (Nat.le_succ j))⟩
  · have e1 : Nat.shiftLeft t hs = nd (2 ^ y.W) (y.D + 2) (fun d => if d = y.D + 1 then t else 0) := by
      have e2 : Nat.shiftLeft t hs = t * 2 ^ hs := Nat.shiftLeft_eq _ _
      rw [e2, hh, pow_mul]
      unfold nd
      rw [sum_eq_single_of_mem (y.D + 1) (mem_range.mpr (by omega)) (fun d _ hd => by simp [hd])]
      simp
    show M + Nat.shiftLeft t hs = _
    rw [e1, s3, nd_add]
  · intro d hd; have := s4 d hd; rw [add_mul, one_mul]; beta_reduce; split_ifs <;> omega
  · intro d hd; beta_reduce; rw [if_neg (by omega), add_zero]; exact s5 d hd
  · beta_reduce; rw [if_pos rfl]; push_cast
    have n2 : ‖(z' - z) * 2 ^ q‖ = ‖z' - z‖ * 2 ^ q := by rw [norm_mul, norm_pow]; norm_num
    rw [show z' * 2 ^ q - val y μ (cx f g) = (z * 2 ^ q - val y μ (cx f g)) + (z' - z) * 2 ^ q by ring]
    exact (norm_add_le _ _).trans (add_le_add s6 (by rw [n2]; exact ht))

/-! ## the remainders of the series as natural numbers -/

/-- `x^2 / 2^q`, rounded up -/
def sqr1 (q x : ℕ) : ℕ := Nat.add (Nat.shiftRight (Nat.mul x x) q) (nat_lit 1)
/-- `9/2 e^4 2^q` for `e = E / 2^q`, rounded up -/
def tl4 (q E : ℕ) : ℕ := Nat.add (Nat.shiftRight (Nat.mul (nat_lit 9) (sqr1 q (sqr1 q E))) (nat_lit 1)) (nat_lit 1)
/-- `17/4 e^3 2^q` -/
def tl3 (q E : ℕ) : ℕ := Nat.add (Nat.shiftRight (Nat.mul (nat_lit 17) (Nat.add (Nat.shiftRight (Nat.mul (sqr1 q E) E) q) (nat_lit 1))) (nat_lit 2)) (nat_lit 1)
/-- `3/16 e^3 2^q` -/
def tlc (q E : ℕ) : ℕ := Nat.add (Nat.shiftRight (Nat.mul (nat_lit 3) (Nat.add (Nat.shiftRight (Nat.mul (sqr1 q E) E) q) (nat_lit 1))) (nat_lit 4)) (nat_lit 1)

theorem shr_ge (x q : ℕ) : (x : ℝ) / 2 ^ q ≤ ((Nat.add (Nat.shiftRight x q) (nat_lit 1) : ℕ) : ℝ) := by
  have e : Nat.shiftRight x q = x / 2 ^ q := Nat.shiftRight_eq_div_pow _ _
  show _ ≤ ((Nat.shiftRight x q + 1 : ℕ) : ℝ)
  rw [e, div_le_iff₀ (by positivity)]
  have h1 := Nat.div_add_mod x (2 ^ q)
  have h2 := Nat.mod_lt x (show 2 ^ q > 0 by positivity)
  have h3 : x ≤ (x / 2 ^ q + 1) * 2 ^ q := by rw [add_mul, one_mul, mul_comm]; omega
  exact_mod_cast h3

theorem sqr1_ge (q x : ℕ) : (x : ℝ) ^ 2 / 2 ^ q ≤ (sqr1 q x : ℝ) := by
  have := shr_ge (x * x) q
  rw [Nat.cast_mul, ← sq] at this
  exact this

theorem tl4_ge (q E : ℕ) : 9 / 2 * ((E : ℝ) / 2 ^ q) ^ 4 * 2 ^ q ≤ (tl4 q E : ℝ) := by
  have hp : (0 : ℝ) < 2 ^ q := by positivity
  have h1 := sqr1_ge q E
  have h2 := sqr1_ge q (sqr1 q E)
  have h3 := shr_ge (9 * sqr1 q (sqr1 q E)) 1
  have h0 : 0 ≤ (E : ℝ) ^ 2 / 2 ^ q := by positivity
  have h4 : ((E : ℝ) ^ 2 / 2 ^ q) ^ 2 ≤ (sqr1 q E : ℝ) ^ 2 := pow_le_pow_left₀ h0 h1 2
  have h5 : ((E : ℝ) ^ 2 / 2 ^ q) ^ 2 / 2 ^ q ≤ sqr1 q (sqr1 q E) := (div_le_div_of_nonneg_right h4 hp.le).trans h2
  have e : 9 / 2 * ((E : ℝ) / 2 ^ q) ^ 4 * 2 ^ q = 9 / 2 * (((E : ℝ) ^ 2 / 2 ^ q) ^ 2 / 2 ^ q) := by field_simp
  rw [e]
  refine le_trans ?_ h3
  push_cast; linarith

theorem cub_ge (q E : ℕ) : ((E : ℝ) / 2 ^ q) ^ 3 * 2 ^ q ≤ ((Nat.add (Nat.shiftRight (Nat.mul (sqr1 q E) E) q) (nat_lit 1) : ℕ) : ℝ) := by
  have hp : (0 : ℝ) < 2 ^ q := by positivity
  have h1 := sqr1_ge q E
  have h2 := shr_ge (sqr1 q E * E) q
  refine le_trans ?_ h2
  have e : ((E : ℝ) / 2 ^ q) ^ 3 * 2 ^ q = (E : ℝ) ^ 2 / 2 ^ q * E / 2 ^ q := by field_simp
  rw [e]; push_cast
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)) hp.le

theorem tl3_ge (q E : ℕ) : 17 / 4 * ((E : ℝ) / 2 ^ q) ^ 3 * 2 ^ q ≤ (tl3 q E : ℝ) := by
  have h1 := cub_ge q E
  have h3 := shr_ge (17 * Nat.add (Nat.shiftRight (Nat.mul (sqr1 q E) E) q) (nat_lit 1)) 2
  refine le_trans ?_ h3
  push_cast at h1 ⊢; linarith

theorem tlc_ge (q E : ℕ) : 3 / 16 * ((E : ℝ) / 2 ^ q) ^ 3 * 2 ^ q ≤ (tlc q E : ℝ) := by
  have h1 := cub_ge q E
  have h3 := shr_ge (3 * Nat.add (Nat.shiftRight (Nat.mul (sqr1 q E) E) q) (nat_lit 1)) 4
  refine le_trans ?_ h3
  push_cast at h1 ⊢; linarith

end PT
#print axioms PT.Rg.sca
#print axioms PT.Rg.totM
#print axioms PT.Rg.slk
#print axioms PT.tl4_ge
#print axioms PT.tl3_ge
#print axioms PT.tlc_ge
