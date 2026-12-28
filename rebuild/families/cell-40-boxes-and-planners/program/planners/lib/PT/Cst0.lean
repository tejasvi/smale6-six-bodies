import PT.Br

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option linter.deprecated false
set_option maxHeartbeats 1000000

/-! # PT.Cst0 (k40Tm4, 2026-12-23): packed Taylor evaluator, part 16: the constant coefficient of a register as two offset coded numbers; tests that a node lies outside the region of the chart

`Rg.con0`: `z 2^q` is the constant coefficient `x + i y` up to `oth M` = all other class sums and the rest. `out_ge`: `|z| > 1`; `out_re`: `Re (κ z) < - 1/2`. -/

namespace PT

open Finset

/-- the constant digit with offset `2^39` -/
def cz (a : ℕ) : ℕ := Nat.land (Nat.add a (nat_lit 549755813888)) (nat_lit 1099511627775)

/-- the class sums from 1 on and the rest -/
def oth (W X1 M : ℕ) : ℕ := Nat.mod (Nat.shiftRight M W) X1

theorem ev_low (S : ℤ) (n : ℕ) (f : ℕ → ℤ) (hn : 0 < n) : ev S n f ≡ f 0 [ZMOD S] := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold ev
  rw [sum_range_succ', pow_zero, mul_one]
  have : ∑ k ∈ range m, f (k + 1) * S ^ (k + 1) ≡ 0 [ZMOD S] := by
    refine Int.modEq_zero_iff_dvd.mpr (dvd_sum fun k _ => ?_)
    rw [pow_succ]; exact Dvd.intro_left (f (k + 1) * S ^ k) (by ring)
  simpa using this.add_right (f 0)

theorem cz_eq {W L a : ℕ} {f : ℕ → ℤ} (hW : 40 ≤ W) (hL : 0 < L) (h : (a : ℤ) ≡ ev (2 ^ W) L f [ZMOD (2 ^ W) ^ L]) (hf : |f 0| < 2 ^ 39) : ((cz a : ℕ) : ℤ) = 2 ^ 39 + f 0 := by
  have e : cz a = (a + 549755813888) % 2 ^ 40 := Nat.and_two_pow_sub_one_eq_mod _ 40
  rw [e, Int.natCast_mod]
  have h1 : (a : ℤ) ≡ f 0 [ZMOD 2 ^ 40] := by
    have h2 : (a : ℤ) ≡ f 0 [ZMOD 2 ^ W] := (h.of_dvd (dvd_pow_self _ hL.ne')).trans (ev_low _ _ _ hL)
    exact h2.of_dvd (pow_dvd_pow 2 hW)
  have h3 : ((a + 549755813888 : ℕ) : ℤ) ≡ 2 ^ 39 + f 0 [ZMOD 2 ^ 40] := by
    push_cast
    have := h1.add_right (549755813888 : ℤ)
    rw [show f 0 + 549755813888 = 2 ^ 39 + f 0 by norm_num; ring] at this
    exact this
  have e2 : ((2 ^ 40 : ℕ) : ℤ) = 2 ^ 40 := by norm_num
  rw [e2, show ((a + 549755813888 : ℕ) : ℤ) % 2 ^ 40 = (2 ^ 39 + f 0) % 2 ^ 40 from h3]
  have := abs_lt.mp hf
  exact Int.emod_eq_of_lt (by linarith) (by norm_num at this ⊢; linarith)

/-- **the constant coefficient of a register**, any window `2^k'` up to `2^39` -/
theorem Rg.conk {y : Ly} {μ : ℕ → ℂ} (h : Mo y μ) {WM k' : ℕ} (hWM : WM = nd (2 ^ y.W) (y.D + 2) (fun _ => 2 ^ y.W - 2 ^ k')) (hk : k' ≤ y.W) (hk39 : k' ≤ 39) (hW : 40 ≤ y.W) {j q a b M : ℕ} {z : ℂ} (r : Rg y μ j q a b M z)
    (hu : j * 2 ^ y.u ≤ 2 ^ y.W) (w : Nat.land M WM = 0) (hs : (y.D + 2) * 2 ^ k' < 2 ^ y.W - 1) (hz0 : ∀ s < y.L, y.K s = true → y.cl s = 0 → s = 0) {X1 : ℕ} (hX : X1 = 2 ^ y.W - 1) :
    ∃ x y' : ℤ, ((cz a : ℕ) : ℤ) = 2 ^ 39 + x ∧ ((cz b : ℕ) : ℤ) = 2 ^ 39 + y' ∧ ‖z * 2 ^ q - ((x : ℂ) + (y' : ℂ) * Complex.I)‖ ≤ (oth y.W X1 M : ℝ) := by
  obtain ⟨⟨f, g, m, s0, s1, s2, s3, s4, s5, s6⟩, ha, hb⟩ := r
  have w1 := win_eq (W := y.W) (n := y.D + 2) hk hWM (m := m) (fun d hd => (s4 d hd).trans_le hu) (by rw [← s3]; exact w)
  obtain ⟨h1, h2, h3, h4⟩ := h.h0
  have c0 : ‖cx f g 0‖ ≤ m 0 := by have := le_cn (cx f g) h1 h2; rw [h3] at this; exact this.trans (s5 0 (Nat.zero_le _))
  have m0 : (m 0 : ℝ) < 2 ^ 39 := by
    have := (w1 0 (by omega)).trans_le (Nat.pow_le_pow_right (by norm_num : 0 < 2) hk39)
    exact_mod_cast this
  have ff : |f 0| < 2 ^ 39 := by have := ((abs_re_cx f g 0).trans c0).trans_lt m0; exact_mod_cast this
  have gg : |g 0| < 2 ^ 39 := by have := ((abs_im_cx f g 0).trans c0).trans_lt m0; exact_mod_cast this
  refine ⟨f 0, g 0, cz_eq hW h1 s1 ff, cz_eq hW h1 s2 gg, ?_⟩
  -- the other class sums
  have e1 : oth y.W X1 M = ∑ d ∈ range (y.D + 1), m (d + 1) := by
    show (M >>> y.W) % X1 = _
    have e2 : M >>> y.W = nd (2 ^ y.W) (y.D + 1) (fun d => m (d + 1)) := by
      rw [Nat.shiftRight_eq_div_pow, s3, show y.D + 2 = y.D + 1 + 1 by ring, nd_succ, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt ((s4 0 (by omega)).trans_le hu), Nat.zero_add]
    have hs' : ∑ d ∈ range (y.D + 1), m (d + 1) < 2 ^ y.W - 1 := by
      refine lt_of_le_of_lt ((sum_le_card_nsmul _ _ (2 ^ k') fun d hd => (w1 (d + 1) (by have := mem_range.mp hd; omega)).le).trans ?_) hs
      rw [card_range, smul_eq_mul]; exact Nat.mul_le_mul_right _ (by omega)
    have := nd_fold (X := 2 ^ y.W) (n := y.D + 1) (d := 0) (w := fun d => m (d + 1)) Nat.one_le_two_pow (fun _ _ _ => Nat.zero_le _) hs'
    rw [zero_add, pow_one, pow_zero, mul_one] at this
    rw [e2, hX]; exact this
  have e3 : cx f g 0 = (f 0 : ℂ) + (g 0 : ℂ) * Complex.I := rfl
  rw [e1, ← e3]
  -- value = constant + classes from 1 on
  have v : ‖val y μ (cx f g) - cx f g 0‖ ≤ ∑ d ∈ range y.D, PT.cn y (cx f g) (d + 1) := by
    have k0 : val y μ (cx f g) - cx f g 0 = val y μ (fun s => if s = 0 then 0 else cx f g s) := by
      unfold val
      rw [← add_sum_erase _ _ (mem_range.mpr h1), ← add_sum_erase (range y.L) (fun s => (if s = 0 then 0 else cx f g s) * (if y.K s then μ s else 0)) (mem_range.mpr h1), if_pos h2, h4, mul_one, if_pos rfl, zero_mul, zero_add, add_sub_cancel_left]
      exact sum_congr rfl fun s hs => by rw [if_neg (mem_erase.mp hs).1]
    rw [k0]
    refine (val_le h _).trans ?_
    rw [sum_range_succ']
    have z0 : PT.cn y (fun s => if s = 0 then 0 else cx f g s) 0 = 0 := by
      unfold PT.cn
      refine sum_eq_zero fun s hs => ?_
      by_cases hc : y.K s = true ∧ y.cl s = 0
      · rw [hz0 s (mem_range.mp hs) hc.1 hc.2]; simp
      · rw [if_neg hc]
    rw [z0, add_zero]
    refine sum_le_sum fun d _ => ?_
    unfold PT.cn
    refine sum_le_sum fun s _ => ?_
    beta_reduce
    by_cases a1 : y.K s = true ∧ y.cl s = d + 1
    · rw [if_pos a1, if_pos a1]; by_cases a2 : s = 0
      · rw [if_pos a2, norm_zero]; exact norm_nonneg _
      · rw [if_neg a2]
    · rw [if_neg a1, if_neg a1]
  rw [sum_range_succ, Nat.cast_add, Nat.cast_sum]
  have v2 := v.trans (sum_le_sum fun d hd => s5 (d + 1) (by have := mem_range.mp hd; omega))
  rw [show z * 2 ^ q - cx f g 0 = (val y μ (cx f g) - cx f g 0) + (z * 2 ^ q - val y μ (cx f g)) by ring]
  exact (norm_add_le _ _).trans (add_le_add v2 s6)

/-- the same with the window of the layout -/
theorem Rg.con0 {y : Ly} {μ : ℕ → ℂ} (h : Mo y μ) {WM : ℕ} (hWM : WM = nd (2 ^ y.W) (y.D + 2) (fun _ => 2 ^ y.W - 2 ^ y.k)) (hk : y.k ≤ y.W) (hk39 : y.k ≤ 39) (hW : 40 ≤ y.W) {j q a b M : ℕ} {z : ℂ} (r : Rg y μ j q a b M z)
    (hu : j * 2 ^ y.u ≤ 2 ^ y.W) (w : Nat.land M WM = 0) (hs : (y.D + 2) * 2 ^ y.k < 2 ^ y.W - 1) (hz0 : ∀ s < y.L, y.K s = true → y.cl s = 0 → s = 0) {X1 : ℕ} (hX : X1 = 2 ^ y.W - 1) :
    ∃ x y' : ℤ, ((cz a : ℕ) : ℤ) = 2 ^ 39 + x ∧ ((cz b : ℕ) : ℤ) = 2 ^ 39 + y' ∧ ‖z * 2 ^ q - ((x : ℂ) + (y' : ℂ) * Complex.I)‖ ≤ (oth y.W X1 M : ℝ) := r.conk h hWM hk hk39 hW hu w hs hz0 hX

/-! ## the node lies outside the region -/

/-- `|z| > 1` from the constant coefficient (`2^q` = 1 in units) -/
def ge1 (Q za zb o : ℕ) : Bool := Nat.blt (Nat.mul (Nat.add Q o) (Nat.add Q o)) (Nat.add (Nat.mul (adf za (nat_lit 549755813888)) (adf za (nat_lit 549755813888))) (Nat.mul (adf zb (nat_lit 549755813888)) (adf zb (nat_lit 549755813888))))

theorem out_ge {z : ℂ} {q za zb o : ℕ} {x y : ℤ} (hx : (za : ℤ) = 2 ^ 39 + x) (hy : (zb : ℤ) = 2 ^ 39 + y) (h : ‖z * 2 ^ q - ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ o) (ht : ge1 (2 ^ q) za zb o = true) : 1 < ‖z‖ := by
  have e1 : adf za 549755813888 = x.natAbs := adf_eq (by push_cast; norm_num at hx ⊢; exact hx)
  have e2 : adf zb 549755813888 = y.natAbs := adf_eq (by push_cast; norm_num at hy ⊢; exact hy)
  have h1 : (2 ^ q + o) * (2 ^ q + o) < adf za 549755813888 * adf za 549755813888 + adf zb 549755813888 * adf zb 549755813888 := Nat.ble_eq.mp ht
  rw [e1, e2] at h1
  have h2 : ((2 : ℝ) ^ q + o) ^ 2 < (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by
    have h3 : (((2 ^ q + o) * (2 ^ q + o) : ℕ) : ℤ) < ((x.natAbs * x.natAbs + y.natAbs * y.natAbs : ℕ) : ℤ) := by exact_mod_cast h1
    rw [Nat.cast_add (x.natAbs * x.natAbs), Nat.cast_mul x.natAbs, Nat.cast_mul y.natAbs, Int.natAbs_mul_self', Int.natAbs_mul_self'] at h3
    have h4 : (((2 ^ q + o) * (2 ^ q + o) : ℕ) : ℝ) < ((x * x + y * y : ℤ) : ℝ) := by exact_mod_cast h3
    push_cast at h4; nlinarith
  have n0 : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  rw [← n0] at h2
  have h5 : (2 : ℝ) ^ q + o < ‖(x : ℂ) + (y : ℂ) * Complex.I‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h2
  have h6 := norm_sub_norm_le ((x : ℂ) + (y : ℂ) * Complex.I) (((x : ℂ) + (y : ℂ) * Complex.I) - z * 2 ^ q)
  rw [sub_sub_cancel, norm_sub_rev] at h6
  have n2 : ‖z * 2 ^ q‖ = ‖z‖ * 2 ^ q := by rw [norm_mul, norm_pow]; norm_num
  rw [n2] at h6
  have hp : (0 : ℝ) < 2 ^ q := by positivity
  have : 1 * (2 : ℝ) ^ q < ‖z‖ * 2 ^ q := by linarith
  exact lt_of_mul_lt_mul_right this hp.le

/-- `Re (κ z) < - 1/2`: `κ` is `(k1 + i k2) / 2^10` up to `dk / 2^10` (`K1 = Hk + k1`, `K2 = Hk + k2`), `z` in units `2^-30` -/
def reh (Hk K1 K2 dk za zb o : ℕ) : Bool :=
  Nat.blt (Nat.add (Nat.add (Nat.add (Nat.mul K1 za) (Nat.mul Hk zb)) (Nat.mul K2 (nat_lit 549755813888))) (Nat.add (Nat.add (Nat.mul (Nat.add (adf K1 Hk) (adf K2 Hk)) o) (Nat.mul dk (Nat.add (Nat.add (adf za (nat_lit 549755813888)) (adf zb (nat_lit 549755813888))) o))) (nat_lit 549755813888)))
    (Nat.add (Nat.add (Nat.mul K1 (nat_lit 549755813888)) (Nat.mul Hk za)) (Nat.mul K2 zb))

theorem out_re {κ z : ℂ} {Hk K1 K2 dk za zb o : ℕ} {k1 k2 x y : ℤ} (h1 : (K1 : ℤ) = Hk + k1) (h2 : (K2 : ℤ) = Hk + k2) (hκ : ‖κ * 2 ^ 10 - ((k1 : ℂ) + (k2 : ℂ) * Complex.I)‖ ≤ dk)
    (hx : (za : ℤ) = 2 ^ 39 + x) (hy : (zb : ℤ) = 2 ^ 39 + y) (h : ‖z * 2 ^ 30 - ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ o) (ht : reh Hk K1 K2 dk za zb o = true) : (κ * z).re < -(1 / 2) := by
  have e1 : adf za 549755813888 = x.natAbs := adf_eq (by push_cast; norm_num at hx ⊢; exact hx)
  have e2 : adf zb 549755813888 = y.natAbs := adf_eq (by push_cast; norm_num at hy ⊢; exact hy)
  have e3 : adf K1 Hk = k1.natAbs := adf_eq h1
  have e4 : adf K2 Hk = k2.natAbs := adf_eq h2
  have t : K1 * za + Hk * zb + K2 * 549755813888 + ((adf K1 Hk + adf K2 Hk) * o + dk * (adf za 549755813888 + adf zb 549755813888 + o) + 549755813888) < K1 * 549755813888 + Hk * za + K2 * zb := Nat.ble_eq.mp ht
  rw [e1, e2, e3, e4] at t
  have t' : ((K1 * za + Hk * zb + K2 * 549755813888 + ((k1.natAbs + k2.natAbs) * o + dk * (x.natAbs + y.natAbs + o) + 549755813888) : ℕ) : ℤ) < ((K1 * 549755813888 + Hk * za + K2 * zb : ℕ) : ℤ) := by exact_mod_cast t
  push_cast at t'
  rw [h1, h2, hx, hy] at t'
  -- the inequality without offsets
  have t2 : k1 * x - k2 * y + ((|k1| + |k2|) * o + dk * (|x| + |y| + o)) + 2 ^ 39 < 0 := by norm_num at t' ⊢; nlinarith
  have t3 : (k1 : ℝ) * x - k2 * y + ((|(k1 : ℝ)| + |(k2 : ℝ)|) * o + dk * (|(x : ℝ)| + |(y : ℝ)| + o)) + 2 ^ 39 < 0 := by exact_mod_cast t2
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = (k1 : ℂ) + (k2 : ℂ) * Complex.I := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℂ, d = (x : ℂ) + (y : ℂ) * Complex.I := ⟨_, rfl⟩
  rw [← hc] at hκ
  rw [← hd] at h
  have nc : ‖c‖ ≤ |(k1 : ℝ)| + |(k2 : ℝ)| := by rw [hc]; refine (norm_add_le _ _).trans ?_; rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast, Complex.norm_intCast]
  have nd : ‖d‖ ≤ |(x : ℝ)| + |(y : ℝ)| := by rw [hd]; refine (norm_add_le _ _).trans ?_; rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast, Complex.norm_intCast]
  have cd : (c * d).re = k1 * x - k2 * y := by rw [hc, hd, Complex.mul_re]; simp
  have k : κ * 2 ^ 10 * (z * 2 ^ 30) = c * d + (c * (z * 2 ^ 30 - d) + (κ * 2 ^ 10 - c) * (d + (z * 2 ^ 30 - d))) := by ring
  have b1 : ‖c * (z * 2 ^ 30 - d) + (κ * 2 ^ 10 - c) * (d + (z * 2 ^ 30 - d))‖ ≤ (|(k1 : ℝ)| + |(k2 : ℝ)|) * o + dk * (|(x : ℝ)| + |(y : ℝ)| + o) := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]; exact mul_le_mul nc h (norm_nonneg _) (by positivity)
    · rw [norm_mul]; exact mul_le_mul hκ ((norm_add_le _ _).trans (add_le_add nd h)) (norm_nonneg _) (Nat.cast_nonneg _)
  have k2' : (κ * 2 ^ 10 * (z * 2 ^ 30)).re = (κ * z).re * 2 ^ 40 := by
    have : κ * 2 ^ 10 * (z * 2 ^ 30) = ((2 ^ 40 : ℝ) : ℂ) * (κ * z) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul]; ring
  have k3 := congrArg Complex.re k
  rw [k2', Complex.add_re, cd] at k3
  have b2 := (Complex.re_le_norm (c * (z * 2 ^ 30 - d) + (κ * 2 ^ 10 - c) * (d + (z * 2 ^ 30 - d)))).trans b1
  have : (κ * z).re * 2 ^ 40 < -(2 ^ 39) := by rw [k3]; linarith
  norm_num at this ⊢; linarith

end PT
#print axioms PT.Rg.con0
#print axioms PT.out_ge
#print axioms PT.out_re
