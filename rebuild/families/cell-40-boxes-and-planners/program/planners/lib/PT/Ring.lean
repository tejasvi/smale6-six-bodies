import Mathlib.Tactic
import Mathlib.Data.Int.ModEq
import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option linter.deprecated false
set_option maxHeartbeats 1000000

/-! # PT.Ring (k40Tm4, 2026-12-23): packed Taylor evaluator, part 1: arrays of `n` digits as one number modulo `S^n`: product, natural digits, shift and mask, rounding

The digit lemmas `dl`, `nd_sl` follow fastTM1's FastT2.K1 and fastProd2's FP50.Neg. New: the ring `Z[S]/(S^n)` (dropped products vanish), rounding to nearest of a difference. -/

namespace PT

open Finset

/-! ## natural digits -/

/-- a number out of its digits -/
def nd (X n : ℕ) (d : ℕ → ℕ) : ℕ := ∑ s ∈ range n, d s * X ^ s

theorem nd_zero (X : ℕ) (d : ℕ → ℕ) : nd X 0 d = 0 := by simp [nd]
theorem nd_succ (X n : ℕ) (d : ℕ → ℕ) : nd X (n + 1) d = d 0 + X * nd X n (fun s => d (s + 1)) := by
  unfold nd
  rw [sum_range_succ', mul_sum, pow_zero, mul_one, add_comm]
  congr 1
  exact sum_congr rfl fun s _ => by rw [pow_succ]; ring
theorem nd_congr {X n : ℕ} {a b : ℕ → ℕ} (h : ∀ s < n, a s = b s) : nd X n a = nd X n b := sum_congr rfl fun s hs => by rw [h s (mem_range.mp hs)]
theorem nd_add (X n : ℕ) (a b : ℕ → ℕ) : nd X n a + nd X n b = nd X n (fun s => a s + b s) := by
  unfold nd; rw [← sum_add_distrib]; exact sum_congr rfl fun s _ => by ring
theorem nd_smul (X n k : ℕ) (a : ℕ → ℕ) : k * nd X n a = nd X n (fun s => k * a s) := by
  unfold nd; rw [mul_sum]; exact sum_congr rfl fun s _ => by ring
theorem nd_sub {X n : ℕ} {a b : ℕ → ℕ} (h : ∀ s < n, b s ≤ a s) : nd X n a - nd X n b = nd X n (fun s => a s - b s) := by
  have : nd X n a = nd X n (fun s => a s - b s) + nd X n b := by
    rw [nd_add]; exact nd_congr fun s hs => (Nat.sub_add_cancel (h s hs)).symm
  rw [this, Nat.add_sub_cancel]

theorem nd_lt {W : ℕ} : ∀ (n : ℕ) (d : ℕ → ℕ), (∀ s < n, d s < 2 ^ W) → nd (2 ^ W) n d < 2 ^ (W * n)
  | 0, d, _ => by rw [nd_zero]; positivity
  | n + 1, d, h => by
      have ih := nd_lt n (fun s => d (s + 1)) (fun s hs => h (s + 1) (by omega))
      have h0 := h 0 (by omega)
      rw [nd_succ]
      have e : 2 ^ (W * (n + 1)) = 2 ^ W * 2 ^ (W * n) := by rw [← pow_add]; congr 1; ring
      rw [e]
      calc d 0 + 2 ^ W * nd (2 ^ W) n (fun s => d (s + 1)) < 2 ^ W + 2 ^ W * nd (2 ^ W) n (fun s => d (s + 1)) := by omega
        _ = 2 ^ W * (nd (2 ^ W) n (fun s => d (s + 1)) + 1) := by ring
        _ ≤ 2 ^ W * 2 ^ (W * n) := Nat.mul_le_mul_left _ ih

theorem and_low {x b n : ℕ} (hb : b < 2 ^ n) : x &&& b = (x % 2 ^ n) &&& b := by
  have h1 : x &&& b < 2 ^ n := lt_of_le_of_lt Nat.and_le_right hb
  rw [← Nat.mod_eq_of_lt h1, Nat.and_mod_two_pow, Nat.mod_eq_of_lt hb]

/-- **shift and mask act digit by digit** -/
theorem nd_sl {W s : ℕ} (hs : s ≤ W) : ∀ (n : ℕ) (d m : ℕ → ℕ), (∀ i < n, d i < 2 ^ W) → (∀ i < n, m i < 2 ^ (W - s)) →
    Nat.land (Nat.shiftRight (nd (2 ^ W) n d) s) (nd (2 ^ W) n m) = nd (2 ^ W) n (fun i => Nat.land (Nat.shiftRight (d i) s) (m i))
  | 0, d, m, _, _ => by
      rw [nd_zero, nd_zero, nd_zero]
      show (0 >>> s) &&& 0 = 0
      rw [Nat.and_zero]
  | n + 1, d, m, hd, hm => by
      have ih := nd_sl hs n (fun i => d (i + 1)) (fun i => m (i + 1)) (fun i hi => hd (i + 1) (by omega)) (fun i hi => hm (i + 1) (by omega))
      have ha : d 0 < 2 ^ W := hd 0 (by omega)
      have hb : m 0 < 2 ^ (W - s) := hm 0 (by omega)
      rw [nd_succ, nd_succ, nd_succ, ← ih]
      generalize nd (2 ^ W) n (fun i => d (i + 1)) = D
      generalize nd (2 ^ W) n (fun i => m (i + 1)) = M
      generalize d 0 = a at ha ⊢
      generalize m 0 = b at hb ⊢
      show ((a + 2 ^ W * D) >>> s) &&& (b + 2 ^ W * M) = ((a >>> s) &&& b) + 2 ^ W * ((D >>> s) &&& M)
      have hX : 2 ^ W = 2 ^ s * 2 ^ (W - s) := by rw [← pow_add]; congr 1; omega
      have hbW : b < 2 ^ W := lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
      have e1 : (a + 2 ^ W * D) >>> s = a >>> s + 2 ^ (W - s) * D := by
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hX, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by positivity)]
      have e2 : (b + 2 ^ W * M) / 2 ^ W = M := by
        rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hbW, Nat.zero_add]
      have e3 : (b + 2 ^ W * M) % 2 ^ W = b := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbW]
      have e4 : ((a + 2 ^ W * D) >>> s) / 2 ^ W = D >>> s := by
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.mul_comm (2 ^ s), ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt ha, Nat.zero_add]
      have e5 : ((a + 2 ^ W * D) >>> s) % 2 ^ W &&& b = (a >>> s) &&& b := by
        have ha' : a >>> s < 2 ^ (W - s) := by
          rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity), Nat.mul_comm, ← hX]; exact ha
        rw [and_low hb, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.sub_le W s)), e1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha']
      have h := Nat.mod_add_div (((a + 2 ^ W * D) >>> s) &&& (b + 2 ^ W * M)) (2 ^ W)
      rw [Nat.and_mod_two_pow, Nat.and_div_two_pow, e2, e3, e4, e5] at h
      exact h.symm

/-! ## arrays over a ring; the product modulo `S^n` -/

section conv
variable {R : Type*} [CommRing R]

/-- the array moved up by `i` places -/
def sh (i : ℕ) (g : ℕ → R) (s : ℕ) : R := if i ≤ s then g (s - i) else 0
/-- the product of two arrays, places below `n` -/
def conv (n : ℕ) (f g : ℕ → R) (s : ℕ) : R := ∑ i ∈ range n, f i * sh i g s

/-- a weighted sum over a product -/
theorem conv_sum (n : ℕ) (f g φ : ℕ → R) : ∑ s ∈ range n, conv n f g s * φ s = ∑ i ∈ range n, ∑ j ∈ range n, if i + j < n then f i * g j * φ (i + j) else 0 := by
  unfold conv
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨m, rfl⟩ : ∃ m, n = i + m := ⟨n - i, by have := mem_range.mp hi; omega⟩
  rw [sum_range_add, sum_eq_zero (s := range i) (fun s hs => by unfold sh; rw [if_neg (by have := mem_range.mp hs; omega)]; ring), zero_add]
  rw [show i + m = m + i by ring, sum_range_add, sum_eq_zero (s := range i) (fun s _ => by rw [if_neg (by omega)]), add_zero]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  unfold sh
  rw [if_pos (by omega), if_pos (by omega), Nat.add_sub_cancel_left]

end conv

/-- value of an array of signed digits -/
def ev (S : ℤ) (n : ℕ) (f : ℕ → ℤ) : ℤ := ∑ s ∈ range n, f s * S ^ s

theorem ev_congr {S : ℤ} {n : ℕ} {f g : ℕ → ℤ} (h : ∀ s < n, f s = g s) : ev S n f = ev S n g := sum_congr rfl fun s hs => by rw [h s (mem_range.mp hs)]
theorem ev_add (S : ℤ) (n : ℕ) (f g : ℕ → ℤ) : ev S n (fun s => f s + g s) = ev S n f + ev S n g := by
  unfold ev; rw [← sum_add_distrib]; exact sum_congr rfl fun s _ => by ring
theorem ev_sub (S : ℤ) (n : ℕ) (f g : ℕ → ℤ) : ev S n (fun s => f s - g s) = ev S n f - ev S n g := by
  unfold ev; rw [← sum_sub_distrib]; exact sum_congr rfl fun s _ => by ring
theorem ev_neg (S : ℤ) (n : ℕ) (f : ℕ → ℤ) : ev S n (fun s => -f s) = -ev S n f := by
  unfold ev; rw [← sum_neg_distrib]; exact sum_congr rfl fun s _ => by ring
theorem ev_smul (S : ℤ) (n : ℕ) (k : ℤ) (f : ℕ → ℤ) : ev S n (fun s => k * f s) = k * ev S n f := by
  unfold ev; rw [mul_sum]; exact sum_congr rfl fun s _ => by ring
theorem nd_ev (X n : ℕ) (d : ℕ → ℕ) : ((nd X n d : ℕ) : ℤ) = ev X n (fun s => (d s : ℤ)) := by unfold nd ev; push_cast; rfl

theorem modEq_sum {ι : Type} (s : Finset ι) (f g : ι → ℤ) {N : ℤ} (h : ∀ i ∈ s, f i ≡ g i [ZMOD N]) : ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [ZMOD N] := by
  rw [Int.modEq_iff_dvd, ← sum_sub_distrib]
  exact dvd_sum fun i hi => Int.modEq_iff_dvd.mp (h i hi)

theorem sh_ev (S : ℤ) (n : ℕ) (g : ℕ → ℤ) : ∀ i, S ^ i * ev S n g ≡ ev S n (sh i g) [ZMOD S ^ n]
  | 0 => by
      have : ev S n (sh 0 g) = ev S n g := sum_congr rfl fun s _ => by simp [sh]
      rw [this, pow_zero, one_mul]
  | i + 1 => by
      have ih := sh_ev S n g i
      have h1 : S ^ (i + 1) * ev S n g = S * (S ^ i * ev S n g) := by ring
      rw [h1]
      refine (Int.ModEq.mul_left S ih).trans ?_
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [ev]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have e1 : S * ev S (m + 1) (sh i g) = (∑ s ∈ range m, sh i g s * S ^ (s + 1)) + sh i g m * S ^ (m + 1) := by
        unfold ev
        rw [mul_sum, sum_range_succ]
        congr 1
        · exact sum_congr rfl fun s _ => by ring
        · ring
      have e2 : ev S (m + 1) (sh (i + 1) g) = ∑ s ∈ range m, sh i g s * S ^ (s + 1) := by
        unfold ev
        rw [sum_range_succ']
        have h2 : sh (i + 1) g 0 = 0 := by unfold sh; rw [if_neg (by omega)]
        rw [h2, zero_mul, add_zero]
        refine sum_congr rfl fun s _ => ?_
        congr 1
        unfold sh
        by_cases h : i ≤ s
        · rw [if_pos (by omega), if_pos h]; congr 1; omega
        · rw [if_neg (by omega), if_neg h]
      rw [e1, e2]
      exact Int.modEq_iff_dvd.mpr ⟨-sh i g m, by ring⟩

/-- **the product of two arrays** -/
theorem conv_ev (S : ℤ) (n : ℕ) (f g : ℕ → ℤ) : ev S n f * ev S n g ≡ ev S n (conv n f g) [ZMOD S ^ n] := by
  have e1 : ev S n f * ev S n g = ∑ i ∈ range n, f i * (S ^ i * ev S n g) := by
    conv_lhs => rw [ev, sum_mul]
    exact sum_congr rfl fun i _ => by ring
  have e2 : ev S n (conv n f g) = ∑ i ∈ range n, f i * ev S n (sh i g) := by
    unfold ev conv
    simp_rw [sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun s _ => by ring
  rw [e1, e2]
  exact modEq_sum _ _ _ fun i _ => Int.ModEq.mul_left _ (sh_ev S n g i)

/-! ## rounding of a difference -/

/-- division by `2^σ`, rounded to the nearest integer -/
def rdn (σ : ℕ) (x : ℤ) : ℤ := (x + 2 ^ σ / 2) / 2 ^ σ

theorem rdn_bd (σ : ℕ) (x : ℤ) : |(rdn σ x : ℝ) - (x : ℝ) / 2 ^ σ| ≤ 1 / 2 := by
  unfold rdn
  rcases Nat.eq_zero_or_pos σ with rfl | hσ
  · norm_num
  obtain ⟨τ, rfl⟩ : ∃ τ, σ = τ + 1 := ⟨σ - 1, by omega⟩
  have h2 : (2 : ℤ) ^ (τ + 1) / 2 = 2 ^ τ := by rw [pow_succ]; exact Int.mul_ediv_cancel _ (by norm_num)
  rw [h2]
  have hp : (0 : ℤ) < 2 ^ (τ + 1) := by positivity
  have a1 := Int.emod_nonneg (x + 2 ^ τ) hp.ne'
  have a2 := Int.emod_lt_of_pos (x + 2 ^ τ) hp
  have a3 := Int.mul_ediv_add_emod (x + 2 ^ τ) (2 ^ (τ + 1))
  generalize (x + 2 ^ τ) / 2 ^ (τ + 1) = b at a3 ⊢
  generalize (x + 2 ^ τ) % 2 ^ (τ + 1) = r at a1 a2 a3
  have b1 : (0 : ℝ) ≤ r := by exact_mod_cast a1
  have b2 : (r : ℝ) < 2 ^ (τ + 1) := by exact_mod_cast a2
  have b3 : (2 : ℝ) ^ (τ + 1) * b + r = x + 2 ^ τ := by exact_mod_cast a3
  have hp' : (0 : ℝ) < 2 ^ τ := by positivity
  have e : (b : ℝ) - (x : ℝ) / 2 ^ (τ + 1) = (2 ^ τ - r) / 2 ^ (τ + 1) := by
    rw [eq_div_iff (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]; linarith
  rw [e, abs_le]
  have hq : (2 : ℝ) ^ (τ + 1) = 2 * 2 ^ τ := by rw [pow_succ]; ring
  rw [hq] at b2 ⊢
  constructor
  · rw [le_div_iff₀ (by positivity)]; linarith
  · rw [div_le_iff₀ (by positivity)]; linarith

/-- the kept digits of an array, rounded -/
def kr (K : ℕ → Bool) (σ : ℕ) (f : ℕ → ℤ) (s : ℕ) : ℤ := if K s then rdn σ (f s) else 0

/-- **rounding of a difference `A1 - A2`**: bias, shift, mask, bias taken away -/
def rnd (BC σ MK UN A1 A2 : ℕ) : ℕ := Nat.add (Nat.land (Nat.shiftRight (Nat.sub (Nat.add A1 BC) A2) σ) MK) UN

/-- the constants of a rounding: `C` a multiple of the modulus above every `A2` -/
structure Rnc (W n σ : ℕ) (K : ℕ → Bool) (C BC MK UN : ℕ) : Prop where
  hs : σ + 1 ≤ W
  hn : 0 < n
  hB : BC = nd (2 ^ W) n (fun _ => 2 ^ (W - 1) + 2 ^ σ / 2) + C
  hC : 2 ^ (W * n) ∣ C
  hM : MK = nd (2 ^ W) n (fun s => if K s then 2 ^ (W - σ) - 1 else 0)
  hU : UN + nd (2 ^ W) n (fun s => if K s then 2 ^ (W - 1 - σ) else 0) = 2 ^ (W * n)

theorem rnd_rep {W n σ : ℕ} {K : ℕ → Bool} {C BC MK UN : ℕ} (h : Rnc W n σ K C BC MK UN) {A1 A2 : ℕ} {f : ℕ → ℤ} (hA : (A1 : ℤ) - A2 ≡ ev (2 ^ W) n f [ZMOD (2 ^ W) ^ n])
    (hC : A2 ≤ C) (hf : ∀ s < n, |f s| + 2 ^ σ < 2 ^ (W - 1)) :
    ((rnd BC σ MK UN A1 A2 : ℕ) : ℤ) ≡ ev (2 ^ W) n (kr K σ f) [ZMOD (2 ^ W) ^ n] ∧ rnd BC σ MK UN A1 A2 < 2 * 2 ^ (W * n) := by
  have hs := h.hs
  have hp : (2 : ℤ) ^ W = 2 ^ (W - 1) + 2 ^ (W - 1) := by
    obtain ⟨w, rfl⟩ : ∃ w, W = w + 1 := ⟨W - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]; ring
  have hhalf : (2 : ℤ) ^ σ / 2 ≤ 2 ^ σ := Int.ediv_le_self _ (by positivity)
  have hhalf0 : (0 : ℤ) ≤ 2 ^ σ / 2 := by positivity
  -- the digits with bias
  set g : ℕ → ℕ := fun s => (f s + 2 ^ (W - 1) + 2 ^ σ / 2).toNat with hg
  have gz : ∀ s < n, ((g s : ℕ) : ℤ) = f s + 2 ^ (W - 1) + 2 ^ σ / 2 := fun s hs' => Int.toNat_of_nonneg (by have := (abs_lt.mp (lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) (hf s hs'))).1; linarith)
  have gl : ∀ s < n, g s < 2 ^ W := fun s hs' => by
    have h1 := gz s hs'
    have h2 := hf s hs'
    have h3 := le_abs_self (f s)
    have : ((g s : ℕ) : ℤ) < ((2 ^ W : ℕ) : ℤ) := by rw [h1]; push_cast; rw [hp]; linarith
    exact_mod_cast this
  -- the biased number modulo the modulus
  have hle : A2 ≤ A1 + BC := by have := h.hB; omega
  have hpos : 0 < 2 ^ (W * n) := by positivity
  have e1 : (A1 + BC - A2) % 2 ^ (W * n) = nd (2 ^ W) n g := by
    have hlt := nd_lt n g gl
    have e : ((A1 + BC - A2 : ℕ) : ℤ) ≡ ((nd (2 ^ W) n g : ℕ) : ℤ) [ZMOD ((2 ^ (W * n) : ℕ) : ℤ)] := by
      have hN : (((2 ^ (W * n) : ℕ) : ℤ)) = (2 ^ W) ^ n := by push_cast; rw [pow_mul]
      rw [Nat.cast_sub hle, Nat.cast_add, h.hB, Nat.cast_add, hN]
      have c0 : ((C : ℕ) : ℤ) ≡ 0 [ZMOD (2 ^ W) ^ n] := by
        rw [← hN]; exact Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast h.hC)
      have c1 : ((nd (2 ^ W) n g : ℕ) : ℤ) = ev (2 ^ W) n f + ((nd (2 ^ W) n (fun _ => 2 ^ (W - 1) + 2 ^ σ / 2) : ℕ) : ℤ) := by
        rw [nd_ev, nd_ev]
        push_cast
        rw [← ev_add]
        exact ev_congr fun s hs' => by rw [gz s hs']; ring
      rw [c1]
      have := (hA.add (Int.ModEq.refl ((nd (2 ^ W) n (fun _ => 2 ^ (W - 1) + 2 ^ σ / 2) : ℕ) : ℤ))).add c0
      rw [add_zero] at this
      rw [show (A1 : ℤ) + ((nd (2 ^ W) n (fun _ => 2 ^ (W - 1) + 2 ^ σ / 2) : ℕ) + (C : ℤ)) - A2 = (A1 : ℤ) - A2 + ((nd (2 ^ W) n (fun _ => 2 ^ (W - 1) + 2 ^ σ / 2) : ℕ) : ℤ) + C by ring]
      exact this
    have e2 := Int.natCast_modEq_iff.mp e
    rw [Nat.ModEq, Nat.mod_eq_of_lt hlt] at e2
    exact e2
  -- the mask only sees digits below the modulus
  have hm : ∀ s < n, (if K s then 2 ^ (W - σ) - 1 else 0) < 2 ^ (W - σ) := fun s _ => by
    have : 0 < 2 ^ (W - σ) := by positivity
    split_ifs <;> omega
  have hMK : MK < 2 ^ (W * n - σ) := by
    rw [h.hM]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := h.hn; omega⟩
    have e2 : nd (2 ^ W) (m + 1) (fun s => if K s then 2 ^ (W - σ) - 1 else 0) = nd (2 ^ W) m (fun s => if K s then 2 ^ (W - σ) - 1 else 0) + (if K m then 2 ^ (W - σ) - 1 else 0) * (2 ^ W) ^ m := by
      unfold nd; rw [sum_range_succ]
    have e3 := nd_lt (W := W) m (fun s => if K s then 2 ^ (W - σ) - 1 else 0) (fun s hs' => (hm s (by omega)).trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)))
    have e4 := hm m (by omega)
    have e5 : 2 ^ (W * (m + 1) - σ) = 2 ^ (W - σ) * (2 ^ W) ^ m := by rw [← pow_mul, ← pow_add]; congr 1; rw [Nat.mul_add, Nat.mul_one]; omega
    rw [e2, e5, ← pow_mul] at *
    calc _ < 2 ^ (W * m) + (if K m then 2 ^ (W - σ) - 1 else 0) * 2 ^ (W * m) := by omega
      _ = ((if K m then 2 ^ (W - σ) - 1 else 0) + 1) * 2 ^ (W * m) := by ring
      _ ≤ 2 ^ (W - σ) * 2 ^ (W * m) := Nat.mul_le_mul_right _ e4
  have e2 : rnd BC σ MK UN A1 A2 = nd (2 ^ W) n (fun i => Nat.land (Nat.shiftRight (g i) σ) (if K i then 2 ^ (W - σ) - 1 else 0)) + UN := by
    show Nat.land (Nat.shiftRight (A1 + BC - A2) σ) MK + UN = _
    congr 1
    have a1 : Nat.land (Nat.shiftRight (A1 + BC - A2) σ) MK = Nat.land (Nat.shiftRight ((A1 + BC - A2) % 2 ^ (W * n)) σ) MK := by
      have b1 := and_low (x := (A1 + BC - A2) >>> σ) hMK
      have b2 := and_low (x := ((A1 + BC - A2) % 2 ^ (W * n)) >>> σ) hMK
      have b3 : ((A1 + BC - A2) >>> σ) % 2 ^ (W * n - σ) = (((A1 + BC - A2) % 2 ^ (W * n)) >>> σ) % 2 ^ (W * n - σ) := by
        have hσ : σ ≤ W * n := le_trans (by omega) (Nat.le_mul_of_pos_right W h.hn)
        have b4 : 2 ^ (W * n) = 2 ^ σ * 2 ^ (W * n - σ) := by rw [← pow_add]; congr 1; omega
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, b4, Nat.mod_mul_right_div_self, Nat.mod_mod]
      show (A1 + BC - A2) >>> σ &&& MK = ((A1 + BC - A2) % 2 ^ (W * n)) >>> σ &&& MK
      rw [b1, b2, b3]
    rw [a1, e1, h.hM, nd_sl (by omega) n g _ gl hm]
  -- digit by digit
  have e3 : ∀ i < n, ((Nat.land (Nat.shiftRight (g i) σ) (if K i then 2 ^ (W - σ) - 1 else 0) : ℕ) : ℤ) = kr K σ f i + ((if K i then 2 ^ (W - 1 - σ) else 0 : ℕ) : ℤ) := fun i hi => by
    unfold kr
    by_cases hK : K i = true
    · rw [if_pos hK, if_pos hK, if_pos hK]
      have a1 : Nat.land (Nat.shiftRight (g i) σ) (2 ^ (W - σ) - 1) = g i / 2 ^ σ := by
        have b1 : Nat.shiftRight (g i) σ = g i / 2 ^ σ := Nat.shiftRight_eq_div_pow _ _
        rw [b1]
        refine (Nat.and_two_pow_sub_one_eq_mod _ _).trans (Nat.mod_eq_of_lt ?_)
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
        have : W - σ + σ = W := by omega
        rw [this]; exact gl i hi
      rw [a1]
      push_cast
      rw [gz i hi]
      have b3 : (2 : ℤ) ^ (W - 1) = 2 ^ (W - 1 - σ) * 2 ^ σ := by rw [← pow_add]; congr 1; omega
      unfold rdn
      rw [b3, show f i + 2 ^ (W - 1 - σ) * 2 ^ σ + 2 ^ σ / 2 = f i + 2 ^ σ / 2 + 2 ^ (W - 1 - σ) * 2 ^ σ by ring, Int.add_mul_ediv_right _ _ (by positivity)]
    · rw [if_neg hK, if_neg hK, if_neg hK]
      have : Nat.land (Nat.shiftRight (g i) σ) 0 = 0 := Nat.and_zero _
      rw [this]; simp
  constructor
  · rw [e2, Nat.cast_add]
    have h4 : ((nd (2 ^ W) n (fun i => Nat.land (Nat.shiftRight (g i) σ) (if K i then 2 ^ (W - σ) - 1 else 0)) : ℕ) : ℤ) =
        ev (2 ^ W) n (kr K σ f) + ((nd (2 ^ W) n (fun s => if K s then 2 ^ (W - 1 - σ) else 0) : ℕ) : ℤ) := by
      rw [nd_ev, nd_ev]
      push_cast
      rw [← ev_add]
      exact ev_congr fun s hs' => by have := e3 s hs'; push_cast at this ⊢; exact this
    rw [h4]
    have h5 : ((UN : ℕ) : ℤ) + ((nd (2 ^ W) n (fun s => if K s then 2 ^ (W - 1 - σ) else 0) : ℕ) : ℤ) = (2 ^ W) ^ n := by
      rw [← Nat.cast_add, h.hU]; push_cast; rw [pow_mul]
    refine Int.modEq_iff_dvd.mpr ⟨-1, ?_⟩
    linarith
  · rw [e2]
    have h1 := nd_lt (W := W) n (fun i => Nat.land (Nat.shiftRight (g i) σ) (if K i then 2 ^ (W - σ) - 1 else 0)) (fun i hi =>
      (Nat.and_le_right.trans_lt (hm i hi)).trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)))
    have h2 := h.hU
    omega

end PT
#print axioms PT.rnd_rep
#print axioms PT.conv_ev
#print axioms PT.conv_sum
