import PT.Val

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.deprecated false
set_option maxHeartbeats 1000000

/-! # PT.Maj (k40Tm4, 2026-12-23): packed Taylor evaluator, part 3: the bound word: class sums `m 0 .. m D` and the rest `m (D + 1)` as one number; its product modulo `X^(D+2) - X^(D+1)` -/

namespace PT

open Finset

/-- all bounds together -/
def tot (n : ℕ) (m : ℕ → ℕ) : ℕ := ∑ i ∈ range n, m i

theorem le_tot {n : ℕ} (m : ℕ → ℕ) {i : ℕ} (hi : i < n) : m i ≤ tot n m := single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)

/-- the product of two bound arrays of `e + 1` entries: everything from class `e` on goes to the last entry -/
def mc (e : ℕ) (m m' : ℕ → ℕ) (d : ℕ) : ℕ := ∑ i ∈ range (e + 1), ∑ j ∈ range (e + 1), if min (i + j) e = d then m i * m' j else 0

theorem mc_le (e : ℕ) (m m' : ℕ → ℕ) (d : ℕ) : mc e m m' d ≤ tot (e + 1) m * tot (e + 1) m' := by
  unfold mc tot
  rw [sum_mul_sum]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => by split_ifs <;> simp

/-- the powers from `X^e` on are the same modulo `X^(e+1) - X^e` -/
theorem pow_fold {X e : ℕ} (hX : 1 ≤ X) : ∀ k, X ^ (e + k) ≡ X ^ e [MOD X ^ (e + 1) - X ^ e]
  | 0 => Nat.ModEq.refl _
  | k + 1 => by
      have h1 : X ^ e ≤ X ^ (e + 1) := Nat.pow_le_pow_right hX (Nat.le_succ e)
      have h2 : X ^ (e + 1) ≡ X ^ e [MOD X ^ (e + 1) - X ^ e] := ((Nat.modEq_iff_dvd' h1).mpr dvd_rfl).symm
      have h3 := (pow_fold (e := e) hX k).mul_right X
      have e1 : X ^ (e + (k + 1)) = X ^ (e + k) * X := by rw [← pow_succ]; rfl
      rw [e1]
      exact h3.trans (by rw [← pow_succ]; exact h2)

theorem nmodEq_sum {ι : Type} (s : Finset ι) (f g : ι → ℕ) {N : ℕ} (h : ∀ i ∈ s, f i ≡ g i [MOD N]) : ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [MOD N] := by
  apply Int.natCast_modEq_iff.mp
  push_cast
  exact modEq_sum s _ _ fun i hi => Int.natCast_modEq_iff.mpr (h i hi)

/-- **the product of two bound words** -/
theorem mc_word {X e : ℕ} {m m' : ℕ → ℕ} (hb : tot (e + 1) m * tot (e + 1) m' + 1 < X) : nd X (e + 1) m * nd X (e + 1) m' % (X ^ (e + 1) - X ^ e) = nd X (e + 1) (mc e m m') := by
  have hX : 1 ≤ X := by omega
  have e1 : nd X (e + 1) m * nd X (e + 1) m' = ∑ i ∈ range (e + 1), ∑ j ∈ range (e + 1), m i * m' j * X ^ (i + j) := by
    unfold nd; rw [sum_mul_sum]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [pow_add]; ring
  have e2 : nd X (e + 1) (mc e m m') = ∑ i ∈ range (e + 1), ∑ j ∈ range (e + 1), m i * m' j * X ^ min (i + j) e := by
    unfold nd mc
    simp_rw [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_eq_single_of_mem (min (i + j) e) (mem_range.mpr (by omega)) (fun d _ hd => by rw [if_neg (fun h => hd h.symm), zero_mul]), if_pos rfl]
  have h3 : nd X (e + 1) m * nd X (e + 1) m' ≡ nd X (e + 1) (mc e m m') [MOD X ^ (e + 1) - X ^ e] := by
    rw [e1, e2]
    refine nmodEq_sum _ _ _ fun i _ => nmodEq_sum _ _ _ fun j _ => Nat.ModEq.mul_left _ ?_
    rcases le_total (i + j) e with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h]
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
      rw [hk]; exact pow_fold hX k
  have h4 : nd X (e + 1) (mc e m m') < X ^ (e + 1) - X ^ e := by
    have h5 : nd X (e + 1) (mc e m m') ≤ ∑ d ∈ range (e + 1), (X - 2) * X ^ d := by
      unfold nd
      exact sum_le_sum fun d _ => Nat.mul_le_mul_right _ (by have := mc_le e m m' d; omega)
    have h6 : (∑ d ∈ range (e + 1), (X - 2) * X ^ d) + X ^ e + 1 ≤ X ^ (e + 1) := by
      obtain ⟨Y, rfl⟩ : ∃ Y, X = Y + 2 := ⟨X - 2, by omega⟩
      rw [Nat.add_sub_cancel]
      have key : ∀ n, (∑ d ∈ range (n + 1), Y * (Y + 2) ^ d) + (Y + 2) ^ n + 1 ≤ (Y + 2) ^ (n + 1) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [sum_range_succ]
          have : (Y + 2) ^ (n + 1 + 1) = Y * (Y + 2) ^ (n + 1) + 2 * (Y + 2) ^ (n + 1) := by rw [pow_succ]; ring
          rw [this]
          have : 0 < (Y + 2) ^ n := by positivity
          omega
      exact key e
    omega
  rw [h3, Nat.mod_eq_of_lt h4]

/-- rounding up -/
theorem ceil_div (D r σ : ℕ) : ((D : ℝ) / 2 ^ σ + r) ≤ (((D + ((r + 1) * 2 ^ σ - 1)) / 2 ^ σ : ℕ) : ℝ) := by
  have hp : 1 ≤ 2 ^ σ := Nat.one_le_two_pow
  have h1 := Nat.div_add_mod (D + ((r + 1) * 2 ^ σ - 1)) (2 ^ σ)
  have h2 := Nat.mod_lt (D + ((r + 1) * 2 ^ σ - 1)) (show 2 ^ σ > 0 by positivity)
  generalize (D + ((r + 1) * 2 ^ σ - 1)) / 2 ^ σ = a at h1 ⊢
  have h3 : D + r * 2 ^ σ ≤ 2 ^ σ * a := by
    have : (r + 1) * 2 ^ σ = r * 2 ^ σ + 2 ^ σ := by ring
    omega
  have h4 : (D : ℝ) + r * 2 ^ σ ≤ 2 ^ σ * a := by exact_mod_cast h3
  have hp' : (0 : ℝ) < 2 ^ σ := by positivity
  rw [div_add' _ _ _ hp'.ne', div_le_iff₀ hp']
  linarith

/-- **rounding of a bound word**: division by `2^σ`, rounded up, `r` units added everywhere -/
def rnm (RD σ MM M : ℕ) : ℕ := Nat.land (Nat.shiftRight (Nat.add M RD) σ) MM

/-- the constants of the rounding of a bound word -/
structure Rmc (W n σ r : ℕ) (RD MM : ℕ) : Prop where
  hs : σ ≤ W
  hR : RD = nd (2 ^ W) n (fun _ => (r + 1) * 2 ^ σ - 1)
  hM : MM = nd (2 ^ W) n (fun _ => 2 ^ (W - σ) - 1)

theorem rnm_eq {W n σ r RD MM : ℕ} (h : Rmc W n σ r RD MM) {m : ℕ → ℕ} (hm : ∀ d < n, m d + (r + 1) * 2 ^ σ ≤ 2 ^ W) :
    rnm RD σ MM (nd (2 ^ W) n m) = nd (2 ^ W) n (fun d => (m d + ((r + 1) * 2 ^ σ - 1)) / 2 ^ σ) ∧ ∀ d < n, (m d + ((r + 1) * 2 ^ σ - 1)) / 2 ^ σ < 2 ^ (W - σ) := by
  have hp : 0 < 2 ^ σ := by positivity
  have hq : 0 < (r + 1) * 2 ^ σ := by positivity
  have hd : ∀ d < n, m d + ((r + 1) * 2 ^ σ - 1) < 2 ^ W := fun d hd => by have := hm d hd; omega
  have hW : 2 ^ W = 2 ^ (W - σ) * 2 ^ σ := by rw [← pow_add]; congr 1; have := h.hs; omega
  have hl : ∀ d < n, (m d + ((r + 1) * 2 ^ σ - 1)) / 2 ^ σ < 2 ^ (W - σ) := fun d hd' => by rw [Nat.div_lt_iff_lt_mul hp, ← hW]; exact hd d hd'
  refine ⟨?_, hl⟩
  have hm1 : ∀ d < n, 2 ^ (W - σ) - 1 < 2 ^ (W - σ) := fun _ _ => Nat.sub_lt (by positivity) one_pos
  show Nat.land (Nat.shiftRight (nd (2 ^ W) n m + RD) σ) MM = _
  rw [h.hR, h.hM, nd_add, nd_sl h.hs n _ _ hd hm1]
  refine nd_congr fun d hd' => ?_
  have b1 : Nat.shiftRight (m d + ((r + 1) * 2 ^ σ - 1)) σ = (m d + ((r + 1) * 2 ^ σ - 1)) / 2 ^ σ := Nat.shiftRight_eq_div_pow _ _
  rw [b1]
  exact (Nat.and_two_pow_sub_one_eq_mod _ _).trans (Nat.mod_eq_of_lt (hl d hd'))

/-- **window**: no bit from `2^k` on in any digit -/
theorem win_eq {W n k WM : ℕ} (hk : k ≤ W) (hW : WM = nd (2 ^ W) n (fun _ => 2 ^ W - 2 ^ k)) {m : ℕ → ℕ} (hm : ∀ d < n, m d < 2 ^ W) (h : Nat.land (nd (2 ^ W) n m) WM = 0) : ∀ d < n, m d < 2 ^ k := by
  have hp : 2 ^ k ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hk
  have hp' : 0 < 2 ^ k := by positivity
  have e := nd_sl (W := W) (s := 0) (Nat.zero_le _) n m (fun _ => 2 ^ W - 2 ^ k) hm (fun _ _ => by rw [Nat.sub_zero]; omega)
  have e' : Nat.land (nd (2 ^ W) n m) (nd (2 ^ W) n fun _ => 2 ^ W - 2 ^ k) = nd (2 ^ W) n (fun d => Nat.land (m d) (2 ^ W - 2 ^ k)) := e
  rw [hW, e'] at h
  intro d hd
  have h1 : Nat.land (m d) (2 ^ W - 2 ^ k) * (2 ^ W) ^ d ≤ nd (2 ^ W) n (fun d => Nat.land (m d) (2 ^ W - 2 ^ k)) := single_le_sum (f := fun d => Nat.land (m d) (2 ^ W - 2 ^ k) * (2 ^ W) ^ d) (fun _ _ => Nat.zero_le _) (mem_range.mpr hd)
  rw [h] at h1
  have h2 : Nat.land (m d) (2 ^ W - 2 ^ k) = 0 := by
    rcases Nat.mul_eq_zero.mp (Nat.le_zero.mp h1) with h | h
    · exact h
    · exact absurd h (by positivity)
  -- the bits of `m d` from `k` on vanish
  have h3 : m d &&& (2 ^ W - 2 ^ k) = 0 := h2
  have h4 : (m d &&& (2 ^ W - 2 ^ k)) / 2 ^ k = m d / 2 ^ k := by
    rw [Nat.and_div_two_pow]
    have e5 : (2 ^ W - 2 ^ k) / 2 ^ k = 2 ^ (W - k) - 1 := by
      have : 2 ^ W - 2 ^ k = (2 ^ (W - k) - 1) * 2 ^ k := by rw [Nat.sub_mul, one_mul, ← pow_add]; congr 2; omega
      rw [this, Nat.mul_div_cancel _ hp']
    rw [e5, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt]
    rw [Nat.div_lt_iff_lt_mul hp', ← pow_add]
    have : W - k + k = W := by omega
    rw [this]; exact hm d hd
  rw [h3, Nat.zero_div] at h4
  exact (Nat.div_eq_zero_iff_lt hp').mp h4.symm

end PT
#print axioms PT.mc_word
#print axioms PT.rnm_eq
#print axioms PT.win_eq
