import PT.Lin

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option linter.deprecated false
set_option maxHeartbeats 1000000

/-! # PT.Read (k40Tm4, 2026-12-23): packed Taylor evaluator, part 6: absolute values of all digits at once, moduli `16 max + 7 min`, class sums and totals -/

namespace PT

open Finset

/-! ## digits with a bias -/

/-- the digits of `A1 - A2` with the bias `β` -/
theorem dig_rep {W n β C BC A1 A2 : ℕ} {f : ℕ → ℤ} (hB : BC = nd (2 ^ W) n (fun _ => β) + C) (hd : 2 ^ (W * n) ∣ C) (hC : A2 ≤ C) (hA : (A1 : ℤ) - A2 ≡ ev (2 ^ W) n f [ZMOD (2 ^ W) ^ n])
    (hf : ∀ s < n, 0 ≤ f s + β ∧ f s + β < 2 ^ W) : Nat.land (Nat.sub (Nat.add A1 BC) A2) (2 ^ (W * n) - 1) = nd (2 ^ W) n (fun s => (f s + β).toNat) := by
  have gz : ∀ s < n, (((f s + β).toNat : ℕ) : ℤ) = f s + β := fun s hs => Int.toNat_of_nonneg (hf s hs).1
  have gl : ∀ s < n, (f s + β).toNat < 2 ^ W := fun s hs => by
    have h1 := gz s hs
    have : (((f s + β).toNat : ℕ) : ℤ) < ((2 ^ W : ℕ) : ℤ) := by rw [h1]; push_cast; exact (hf s hs).2
    exact_mod_cast this
  have hle : A2 ≤ A1 + BC := by omega
  have hlt := nd_lt n (fun s => (f s + β).toNat) gl
  refine (Nat.and_two_pow_sub_one_eq_mod _ _).trans ?_
  show (A1 + BC - A2) % 2 ^ (W * n) = _
  have e : ((A1 + BC - A2 : ℕ) : ℤ) ≡ ((nd (2 ^ W) n (fun s => (f s + β).toNat) : ℕ) : ℤ) [ZMOD ((2 ^ (W * n) : ℕ) : ℤ)] := by
    have hN : (((2 ^ (W * n) : ℕ) : ℤ)) = (2 ^ W) ^ n := by push_cast; rw [pow_mul]
    rw [Nat.cast_sub hle, Nat.cast_add, hB, Nat.cast_add, hN]
    have c0 : ((C : ℕ) : ℤ) ≡ 0 [ZMOD (2 ^ W) ^ n] := by rw [← hN]; exact Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast hd)
    have c1 : ((nd (2 ^ W) n (fun s => (f s + β).toNat) : ℕ) : ℤ) = ev (2 ^ W) n f + ((nd (2 ^ W) n (fun _ => β) : ℕ) : ℤ) := by
      rw [nd_ev, nd_ev]
      push_cast
      rw [← ev_add]
      exact ev_congr fun s hs => gz s hs
    rw [c1]
    have := (hA.add (Int.ModEq.refl ((nd (2 ^ W) n (fun _ => β) : ℕ) : ℤ))).add c0
    rw [add_zero] at this
    rw [show (A1 : ℤ) + ((nd (2 ^ W) n (fun _ => β) : ℕ) + (C : ℤ)) - A2 = (A1 : ℤ) - A2 + ((nd (2 ^ W) n (fun _ => β) : ℕ) : ℤ) + C by ring]
    exact this
  have e2 := Int.natCast_modEq_iff.mp e
  rw [Nat.ModEq, Nat.mod_eq_of_lt hlt] at e2
  exact e2

/-- exclusive or acts digit by digit -/
theorem nd_xor {W : ℕ} : ∀ (n : ℕ) (d m : ℕ → ℕ), (∀ i < n, d i < 2 ^ W) → (∀ i < n, m i < 2 ^ W) → Nat.xor (nd (2 ^ W) n d) (nd (2 ^ W) n m) = nd (2 ^ W) n (fun i => Nat.xor (d i) (m i))
  | 0, d, m, _, _ => by rw [nd_zero, nd_zero, nd_zero]; rfl
  | n + 1, d, m, hd, hm => by
      have ih := nd_xor n (fun i => d (i + 1)) (fun i => m (i + 1)) (fun i hi => hd (i + 1) (by omega)) (fun i hi => hm (i + 1) (by omega))
      have ha : d 0 < 2 ^ W := hd 0 (by omega)
      have hb : m 0 < 2 ^ W := hm 0 (by omega)
      rw [nd_succ, nd_succ, nd_succ, ← ih]
      generalize nd (2 ^ W) n (fun i => d (i + 1)) = D
      generalize nd (2 ^ W) n (fun i => m (i + 1)) = M
      generalize d 0 = a at ha ⊢
      generalize m 0 = b at hb ⊢
      show (a + 2 ^ W * D) ^^^ (b + 2 ^ W * M) = (a ^^^ b) + 2 ^ W * (D ^^^ M)
      have h := Nat.mod_add_div ((a + 2 ^ W * D) ^^^ (b + 2 ^ W * M)) (2 ^ W)
      rw [Nat.xor_mod_two_pow, Nat.xor_div_two_pow, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
        Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb, Nat.zero_add, Nat.zero_add] at h
      exact h.symm

/-- `x` or `|x| - 1` -/
def ab1 (x : ℤ) : ℕ := if 0 ≤ x then x.toNat else (-x - 1).toNat
theorem ab1_le (x : ℤ) : ab1 x ≤ x.natAbs := by unfold ab1; split_ifs <;> omega
theorem le_ab1 (x : ℤ) : x.natAbs ≤ ab1 x + 1 := by unfold ab1; split_ifs <;> omega

/-- the absolute values of all digits (up to 1): the lower bits are turned round when the top bit is missing -/
def abw (PP J w v : ℕ) : ℕ := Nat.xor v (Nat.add PP (Nat.land (Nat.shiftRight v w) J))

theorem xor_low {n v : ℕ} (h : v < 2 ^ n) : v ^^^ (2 ^ n - 1) = 2 ^ n - 1 - v := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, show 2 ^ n - 1 - v = 2 ^ n - (v + 1) by omega, Nat.testBit_two_pow_sub_succ h]
  by_cases hi : i < n
  · simp [hi]
  · have : v.testBit i = false := Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [hi, this]

theorem xor_top {n r : ℕ} (h : r < 2 ^ n) : (2 ^ n + r) ^^^ 2 ^ n = r := by
  have h1 := Nat.mod_add_div ((2 ^ n + r) ^^^ 2 ^ n) (2 ^ n)
  rw [Nat.xor_mod_two_pow, Nat.xor_div_two_pow, Nat.add_mod_left, Nat.mod_self, Nat.xor_zero, Nat.mod_eq_of_lt h, Nat.div_self (by positivity), Nat.add_div_left _ (by positivity), Nat.div_eq_of_lt h] at h1
  simpa using h1.symm

theorem abw_eq {W n PP J : ℕ} (hW : 1 ≤ W) (hP : PP = nd (2 ^ W) n (fun _ => 2 ^ (W - 1) - 1)) (hJ : J = nd (2 ^ W) n (fun _ => 1)) {f : ℕ → ℤ} (hf : ∀ s < n, |f s| < 2 ^ (W - 1)) :
    abw PP J (W - 1) (nd (2 ^ W) n (fun s => (f s + ((2 ^ (W - 1) : ℕ) : ℤ)).toNat)) = nd (2 ^ W) n (fun s => ab1 (f s)) := by
  have h2 : 2 ^ W = 2 * 2 ^ (W - 1) := by rw [← pow_succ']; congr 1; omega
  have hp : 0 < 2 ^ (W - 1) := by positivity
  set H := 2 ^ (W - 1) with hH
  have hf' : ∀ s < n, -(H : ℤ) < f s ∧ f s < H := fun s hs => by have := abs_lt.mp (hf s hs); rw [hH]; push_cast; exact this
  have hd : ∀ s < n, (f s + (H : ℤ)).toNat < 2 ^ W := fun s hs => by have := hf' s hs; omega
  have e1 : Nat.land (Nat.shiftRight (nd (2 ^ W) n (fun s => (f s + (H : ℤ)).toNat)) (W - 1)) J = nd (2 ^ W) n (fun s => if 0 ≤ f s then 1 else 0) := by
    rw [hJ, nd_sl (by omega) n _ _ hd (fun _ _ => by rw [show W - (W - 1) = 1 by omega]; norm_num)]
    refine nd_congr fun s hs => ?_
    have b1 : Nat.shiftRight ((f s + (H : ℤ)).toNat) (W - 1) = (f s + (H : ℤ)).toNat / H := Nat.shiftRight_eq_div_pow _ _
    have b2 : Nat.land ((f s + (H : ℤ)).toNat / H) 1 = (f s + (H : ℤ)).toNat / H % 2 := Nat.and_one_is_mod _
    rw [b1, b2]
    have h3 := hf' s hs
    by_cases h : 0 ≤ f s
    · rw [if_pos h]
      have : (f s + (H : ℤ)).toNat / H = 1 := by rw [Nat.div_eq_iff hp]; omega
      rw [this]
    · rw [if_neg h]
      have : (f s + (H : ℤ)).toNat / H = 0 := Nat.div_eq_of_lt (by omega)
      rw [this]
  show Nat.xor _ (PP + Nat.land (Nat.shiftRight _ (W - 1)) J) = _
  rw [e1, hP, nd_add, nd_xor n _ _ hd (fun s hs => by split_ifs <;> omega)]
  refine nd_congr fun s hs => ?_
  have h3 := hf' s hs
  show (f s + (H : ℤ)).toNat ^^^ (H - 1 + if 0 ≤ f s then 1 else 0) = ab1 (f s)
  unfold ab1
  by_cases h : 0 ≤ f s
  · rw [if_pos h, if_pos h, show H - 1 + 1 = 2 ^ (W - 1) by omega, show (f s + (H : ℤ)).toNat = 2 ^ (W - 1) + (f s).toNat by omega]
    exact xor_top (by omega)
  · rw [if_neg h, if_neg h, add_zero]
    refine (xor_low (n := W - 1) (by omega)).trans ?_
    omega

/-! ## the modulus: 16 max + 7 min -/

/-- `d - 2^(W-1)` for the digits with the top bit, `0` for the others -/
def ps (J P w x : ℕ) : ℕ := Nat.land x (Nat.mul (Nat.land (Nat.shiftRight x w) J) P)
/-- `16 max + 7 min`, digit by digit -/
def mo (J P w BB u v : ℕ) : ℕ := Nat.add (Nat.add (Nat.mul (nat_lit 16) v) (Nat.mul (nat_lit 7) u)) (Nat.mul (nat_lit 9) (ps J P w (Nat.sub (Nat.add u BB) v)))

theorem nd_land {W n : ℕ} {a b : ℕ → ℕ} (ha : ∀ s < n, a s < 2 ^ W) (hb : ∀ s < n, b s < 2 ^ W) : Nat.land (nd (2 ^ W) n a) (nd (2 ^ W) n b) = nd (2 ^ W) n (fun s => Nat.land (a s) (b s)) :=
  nd_sl (s := 0) (Nat.zero_le _) n a b ha hb

theorem ps_eq {W n J P : ℕ} (hW : 1 ≤ W) (hJ : J = nd (2 ^ W) n (fun _ => 1)) (hP : P = 2 ^ (W - 1) - 1) {d : ℕ → ℕ} (hd : ∀ s < n, d s < 2 ^ W) :
    ps J P (W - 1) (nd (2 ^ W) n d) = nd (2 ^ W) n (fun s => d s - 2 ^ (W - 1)) := by
  have h2 : 2 ^ W = 2 * 2 ^ (W - 1) := by rw [← pow_succ']; congr 1; omega
  have hp : 0 < 2 ^ (W - 1) := by positivity
  have h1 : Nat.land (Nat.shiftRight (nd (2 ^ W) n d) (W - 1)) J = nd (2 ^ W) n (fun s => if 2 ^ (W - 1) ≤ d s then 1 else 0) := by
    rw [hJ, nd_sl (by omega) n _ _ hd (fun _ _ => by rw [show W - (W - 1) = 1 by omega]; norm_num)]
    refine nd_congr fun s hs => ?_
    have b1 : Nat.shiftRight (d s) (W - 1) = d s / 2 ^ (W - 1) := Nat.shiftRight_eq_div_pow _ _
    have b2 : Nat.land (d s / 2 ^ (W - 1)) 1 = d s / 2 ^ (W - 1) % 2 := Nat.and_one_is_mod _
    rw [b1, b2]
    have := hd s hs
    by_cases h : 2 ^ (W - 1) ≤ d s
    · rw [if_pos h]
      have : d s / 2 ^ (W - 1) = 1 := by rw [Nat.div_eq_iff hp]; omega
      rw [this]
    · rw [if_neg h, Nat.div_eq_of_lt (by omega)]
  show Nat.land (nd (2 ^ W) n d) (Nat.land (Nat.shiftRight (nd (2 ^ W) n d) (W - 1)) J * P) = _
  rw [h1, mul_comm, nd_smul]
  have h3 : ∀ s < n, P * (if 2 ^ (W - 1) ≤ d s then 1 else 0) = if 2 ^ (W - 1) ≤ d s then 2 ^ (W - 1) - 1 else 0 := fun s _ => by rw [hP]; split_ifs <;> simp
  rw [nd_congr h3, nd_land hd (fun s _ => by split_ifs <;> omega)]
  refine nd_congr fun s hs => ?_
  have := hd s hs
  by_cases h : 2 ^ (W - 1) ≤ d s
  · rw [if_pos h]
    refine (Nat.and_two_pow_sub_one_eq_mod _ _).trans ?_
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h
    rw [hr, Nat.add_mod_left, Nat.add_sub_cancel_left, Nat.mod_eq_of_lt (by omega)]
  · rw [if_neg h]
    have e : Nat.land (d s) 0 = 0 := Nat.and_zero _
    rw [e]; omega

theorem mo_eq {W n J P BB : ℕ} (hW : 1 ≤ W) (hB : BB = nd (2 ^ W) n (fun _ => 2 ^ (W - 1))) (hJ : J = nd (2 ^ W) n (fun _ => 1)) (hP : P = 2 ^ (W - 1) - 1) {a b : ℕ → ℕ}
    (ha : ∀ s < n, a s < 2 ^ (W - 1)) (hb : ∀ s < n, b s < 2 ^ (W - 1)) :
    mo J P (W - 1) BB (nd (2 ^ W) n a) (nd (2 ^ W) n b) = nd (2 ^ W) n (fun s => 16 * b s + 7 * a s + 9 * (a s - b s)) := by
  have h2 : 2 ^ W = 2 * 2 ^ (W - 1) := by rw [← pow_succ']; congr 1; omega
  show 16 * nd (2 ^ W) n b + 7 * nd (2 ^ W) n a + 9 * ps J P (W - 1) (nd (2 ^ W) n a + BB - nd (2 ^ W) n b) = _
  rw [hB, nd_add, nd_sub (fun s hs => by have := hb s hs; omega), ps_eq hW hJ hP (fun s hs => by have := ha s hs; have := hb s hs; omega), nd_smul, nd_smul, nd_smul, nd_add, nd_add]
  exact nd_congr fun s hs => by have := ha s hs; have := hb s hs; omega

/-- `16 max + 7 min` is at least 16 times the modulus -/
theorem mx_ge (x y : ℤ) : 16 * ‖((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ ((16 * y.natAbs + 7 * x.natAbs + 9 * (x.natAbs - y.natAbs) : ℕ) : ℝ) := by
  have hx : ((x.natAbs : ℕ) : ℝ) = |(x : ℝ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
  have hy : ((y.natAbs : ℕ) : ℝ) = |(y : ℝ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
  have hn : ‖((x : ℂ) + (y : ℂ) * Complex.I)‖ = Real.sqrt (|(x : ℝ)| ^ 2 + |(y : ℝ)| ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; congr 1; simp; ring
  rw [hn, ← hx, ← hy]
  generalize x.natAbs = a
  generalize y.natAbs = b
  have h16 : (16 : ℝ) * Real.sqrt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) = Real.sqrt (256 * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2)) := by
    rw [Real.sqrt_mul (by norm_num), show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h16]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h]
    have h' : (a : ℝ) ≤ b := by exact_mod_cast h
    have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    push_cast
    nlinarith
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]
    have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg _
    have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    push_cast
    nlinarith [mul_nonneg hb hc]

/-- the same with the digits of `abw` -/
def m16 (x y : ℤ) : ℕ := 16 * ab1 y + 7 * ab1 x + 9 * (ab1 x - ab1 y)
theorem m16_ge (f g : ℕ → ℤ) (s : ℕ) : 16 * ‖cx f g s‖ ≤ (m16 (f s) (g s) : ℝ) + 23 := by
  refine (mx_ge (f s) (g s)).trans ?_
  have h1 := le_ab1 (f s)
  have h2 := le_ab1 (g s)
  have h3 := ab1_le (f s)
  have h4 := ab1_le (g s)
  have : 16 * (g s).natAbs + 7 * (f s).natAbs + 9 * ((f s).natAbs - (g s).natAbs) ≤ m16 (f s) (g s) + 23 := by unfold m16; omega
  exact_mod_cast this
theorem m16_le (f g : ℕ → ℤ) (s : ℕ) : (m16 (f s) (g s) : ℝ) ≤ 23 * ‖cx f g s‖ := by
  have hx : (((f s).natAbs : ℕ) : ℝ) ≤ ‖cx f g s‖ := by
    have := abs_re_cx f g s
    rwa [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at this
  have hy : (((g s).natAbs : ℕ) : ℝ) ≤ ‖cx f g s‖ := by
    have := abs_im_cx f g s
    rwa [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at this
  have h3 := ab1_le (f s)
  have h4 := ab1_le (g s)
  have : m16 (f s) (g s) ≤ 23 * max (f s).natAbs (g s).natAbs := by unfold m16; omega
  have h5 : (m16 (f s) (g s) : ℝ) ≤ 23 * ((max (f s).natAbs (g s).natAbs : ℕ) : ℝ) := by exact_mod_cast this
  refine h5.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [Nat.cast_max]
  exact max_le hx hy

end PT
#print axioms PT.abw_eq
#print axioms PT.mo_eq
#print axioms PT.m16_ge
#print axioms PT.dig_rep
