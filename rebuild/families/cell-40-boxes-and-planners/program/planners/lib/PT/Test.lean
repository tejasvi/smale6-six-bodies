import PT.Let

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.deprecated false
set_option maxHeartbeats 1000000

/-! # PT.Test (k40Tm4, 2026-12-23): packed Taylor evaluator, part 10: the final tests on raw registers

* `Rw.T1`: the constant coefficient is larger than all others together with the rest: the value is not 0;
* `Rw.T2`: the real part of the value is positive; monomials with real values (without the complex variable) count only with the real part of their coefficient. -/

namespace PT

open Finset

/-- a clean register as a raw one -/
theorem Rg.raw {y : Ly} {μ : ℕ → ℂ} {j q a b M : ℕ} {z : ℂ} (r : Rg y μ j q a b M z) (hT : j * 2 ^ y.u ≤ y.T) (hN : 2 * j ≤ 8192 * y.N) : Rw y μ 1 q a 0 b 0 M z := by
  obtain ⟨⟨f, g, m, s0, s1, s2, s3, s4, s5, s6⟩, ha, hb⟩ := r
  have sz : ∀ {x : ℕ}, x < j * (2 * y.N) → x ≤ 1 * (8192 * y.N ^ 2) := fun hx => by
    rw [one_mul]
    calc _ ≤ j * (2 * y.N) := hx.le
      _ = 2 * j * y.N := by ring
      _ ≤ 8192 * y.N * y.N := Nat.mul_le_mul_right _ hN
      _ = 8192 * y.N ^ 2 := by ring
  refine ⟨⟨f, g, m, by simpa using s1, by simpa using s2, s3, fun d hd => by rw [one_mul]; exact (s4 d hd).le.trans hT, s5, fun s hs hK => by rw [s0 s hs hK, norm_zero]; positivity, s6⟩, ⟨sz ha, Nat.zero_le _⟩, ⟨sz hb, Nat.zero_le _⟩⟩

/-- the word of the absolute digits of one part -/
theorem abr_eq {W n BB N1 PP J P : ℕ} (hc : Rdc W n BB N1 PP J P) {BC C A1 A2 : ℕ} (hBC : BC = BB + C) (hC : 2 ^ (W * n) ∣ C) (hA : A2 ≤ C) {f : ℕ → ℤ}
    (h1 : (A1 : ℤ) - A2 ≡ ev (2 ^ W) n f [ZMOD (2 ^ W) ^ n]) (hf : ∀ s < n, |f s| < 2 ^ (W - 1)) :
    Nat.land (Nat.sub (Nat.add A1 BC) A2) N1 = nd (2 ^ W) n (fun s => (f s + ((2 ^ (W - 1) : ℕ) : ℤ)).toNat) ∧
      abw PP J (W - 1) (Nat.land (Nat.sub (Nat.add A1 BC) A2) N1) = nd (2 ^ W) n (fun s => ab1 (f s)) := by
  have hp : (2 : ℤ) ^ W = 2 * 2 ^ (W - 1) := by rw [← pow_succ']; congr 1; have := hc.hW; omega
  have rg : ∀ s < n, 0 ≤ f s + ((2 ^ (W - 1) : ℕ) : ℤ) ∧ f s + ((2 ^ (W - 1) : ℕ) : ℤ) < 2 ^ W := fun s hs => by
    have := abs_lt.mp (hf s hs); push_cast; rw [hp]; constructor <;> linarith
  have hBC' : BC = nd (2 ^ W) n (fun _ => 2 ^ (W - 1)) + C := by rw [hBC, hc.hB]
  rw [hc.hN, dig_rep hBC' hC hA h1 rg]
  exact ⟨rfl, abw_eq hc.hW hc.hP hc.hJ hf⟩

/-- the lowest digit -/
theorem low_digit {W n X1 : ℕ} (hn : 0 < n) (hX : X1 = 2 ^ W - 1) {d : ℕ → ℕ} (hd : d 0 < 2 ^ W) : Nat.land (nd (2 ^ W) n d) X1 = d 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [hX, nd_succ]
  refine (Nat.and_two_pow_sub_one_eq_mod _ _).trans ?_
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]

/-- the sum of masked digits -/
theorem mask_sum {W n X1 KM : ℕ} (hX : X1 = 2 ^ W - 1) (p : ℕ → Bool) (hK : KM = mask (2 ^ W) n p) {w : ℕ → ℕ} (hw : ∀ s < n, w s < 2 ^ W) (hs : ∑ s ∈ range n, (if p s then w s else 0) < 2 ^ W - 1) :
    Nat.mod (Nat.land (nd (2 ^ W) n w) KM) X1 = ∑ s ∈ range n, if p s then w s else 0 := by
  rw [hK, land_mask hw, hX]
  have := nd_fold (X := 2 ^ W) (n := n) (d := 0) (w := fun s => if p s then w s else 0) Nat.one_le_two_pow (fun _ _ _ => Nat.zero_le _) hs
  rw [zero_add, pow_one, pow_zero, mul_one] at this
  exact this

/-- what both tests need from a raw register -/
structure Dig (y : Ly) (μ : ℕ → ℂ) (q : ℕ) (va wa vb wb e : ℕ) (z : ℂ) (f g : ℕ → ℤ) : Prop where
  va : va = nd (2 ^ y.W) y.L (fun s => (f s + ((2 ^ (y.W - 1) : ℕ) : ℤ)).toNat)
  wa : wa = nd (2 ^ y.W) y.L (fun s => ab1 (f s))
  vb : vb = nd (2 ^ y.W) y.L (fun s => (g s + ((2 ^ (y.W - 1) : ℕ) : ℤ)).toNat)
  wb : wb = nd (2 ^ y.W) y.L (fun s => ab1 (g s))
  fs : ∀ s < y.L, |f s| < 2 ^ (y.W - 1)
  gs : ∀ s < y.L, |g s| < 2 ^ (y.W - 1)
  sm : ∀ s < y.L, m16 (f s) (g s) < 2 ^ y.W
  sum : (∑ s ∈ range y.L, if y.K s then (23 : ℝ) * ‖cx f g s‖ else 0) < ((2 ^ y.W - 1 : ℕ) : ℝ)
  err : ‖z * 2 ^ q - val y μ (cx f g)‖ ≤ e

theorem Rw.dig {y : Ly} {μ : ℕ → ℂ} (h : Mo y μ) {j q A1 A2 B1 B2 M : ℕ} {z : ℂ} (r : Rw y μ j q A1 A2 B1 B2 M z) {BB N1 PP J P BC C : ℕ} (hc : Rdc y.W y.L BB N1 PP J P)
    (hBC : BC = BB + C) (hC : 2 ^ (y.W * y.L) ∣ C) (hC' : j * (8192 * y.N ^ 2) ≤ C) (hR : 23 * ((y.D + 1) * (j * y.T)) < 2 ^ y.W - 1) :
    ∃ f g : ℕ → ℤ, Dig y μ q (Nat.land (Nat.sub (Nat.add A1 BC) A2) N1) (abw PP J (y.W - 1) (Nat.land (Nat.sub (Nat.add A1 BC) A2) N1))
      (Nat.land (Nat.sub (Nat.add B1 BC) B2) N1) (abw PP J (y.W - 1) (Nat.land (Nat.sub (Nat.add B1 BC) B2) N1)) (Nat.shiftRight M (y.W * (y.D + 1))) z f g := by
  obtain ⟨⟨f, g, m, s1, s2, s3, s4, s5, s6, s7⟩, ⟨-, hA⟩, ⟨-, hB⟩⟩ := r
  have hW2 : 2 ^ y.W = 2 * 2 ^ (y.W - 1) := by rw [← pow_succ']; congr 1; have := hc.hW; omega
  have hjT : j * y.T ≤ (y.D + 1) * (j * y.T) := Nat.le_mul_of_pos_left _ (by omega)
  have dg : ∀ s < y.L, ‖cx f g s‖ ≤ ((j * y.T : ℕ) : ℝ) := fun s hs => by
    by_cases hK : y.K s = true
    · have h1 := h.cD s hs hK
      exact ((le_cn (cx f g) hs hK).trans (s5 _ h1)).trans (by exact_mod_cast s4 _ (by omega))
    · exact (s6 s hs (by simpa using hK)).trans (by exact_mod_cast s4 _ (by omega))
  have sm : ∀ x : ℤ, |(x : ℝ)| ≤ ((j * y.T : ℕ) : ℝ) → |x| < 2 ^ (y.W - 1) := fun x hx => by
    have h1 : |x| ≤ ((j * y.T : ℕ) : ℤ) := by exact_mod_cast hx
    have h2 : j * y.T < 2 ^ (y.W - 1) := by omega
    exact h1.trans_lt (by exact_mod_cast h2)
  have hf := fun s hs => sm _ ((abs_re_cx f g s).trans (dg s hs))
  have hg := fun s hs => sm _ ((abs_im_cx f g s).trans (dg s hs))
  obtain ⟨a1, a2⟩ := abr_eq hc hBC hC (hA.trans hC') s1 hf
  obtain ⟨b1, b2⟩ := abr_eq hc hBC hC (hB.trans hC') s2 hg
  refine ⟨f, g, a1, a2, b1, b2, hf, hg, fun s hs => ?_, ?_, ?_⟩
  · have h1 := (m16_le f g s).trans (mul_le_mul_of_nonneg_left (dg s hs) (by norm_num))
    have h2 : m16 (f s) (g s) ≤ 23 * (j * y.T) := by exact_mod_cast h1
    omega
  · have h1 : ∑ i ∈ range (y.D + 1), cn y (cx f g) i ≤ ∑ i ∈ range (y.D + 1), ((j * y.T : ℕ) : ℝ) := sum_le_sum fun i hi => (s5 i (Nat.lt_succ_iff.mp (mem_range.mp hi))).trans (by exact_mod_cast s4 i (by have := mem_range.mp hi; omega))
    rw [sum_const, card_range, nsmul_eq_mul, kept_sum h] at h1
    have h2 : ∑ s ∈ range y.L, (if y.K s then (23 : ℝ) * ‖cx f g s‖ else 0) = 23 * ∑ s ∈ range y.L, (if y.K s = true then ‖cx f g s‖ else 0) := by rw [mul_sum]; exact sum_congr rfl fun s _ => by split_ifs <;> simp
    rw [h2]
    have h3 : ((23 * ((y.D + 1) * (j * y.T)) : ℕ) : ℝ) < ((2 ^ y.W - 1 : ℕ) : ℝ) := by exact_mod_cast hR
    push_cast at h1 h3 ⊢
    linarith
  · have e3 : Nat.shiftRight M (y.W * (y.D + 1)) = m (y.D + 1) := by rw [s3]; exact top_digit fun d hd => by have := s4 d (by omega); omega
    rw [e3]; exact s7

/-- the sum of the other coefficients, in sixteenths -/
theorem Dig.others {y : Ly} {μ : ℕ → ℂ} {q va wa vb wb e : ℕ} {z : ℂ} {f g : ℕ → ℤ} (D : Dig y μ q va wa vb wb e z f g) {BB N1 PP J P X1 KM : ℕ} (hc : Rdc y.W y.L BB N1 PP J P) (hX : X1 = 2 ^ y.W - 1)
    (p : ℕ → Bool) (hp : ∀ s < y.L, p s = true → y.K s = true) (hKM : KM = mask (2 ^ y.W) y.L p) :
    16 * ∑ s ∈ range y.L, (if p s then ‖cx f g s‖ else 0) ≤ (Nat.mod (Nat.land (mo J P (y.W - 1) BB wa wb) KM) X1 : ℕ) + 23 * ((∑ s ∈ range y.L, if p s then 1 else 0 : ℕ) : ℝ) := by
  have ab : ∀ {f : ℕ → ℤ}, (∀ s < y.L, |f s| < 2 ^ (y.W - 1)) → ∀ s < y.L, ab1 (f s) < 2 ^ (y.W - 1) := fun {f} hf s hs => by
    have h3 := hf s hs
    have h4 := ab1_le (f s)
    rw [Int.abs_eq_natAbs] at h3
    have : (f s).natAbs < 2 ^ (y.W - 1) := by exact_mod_cast h3
    omega
  have e1 : mo J P (y.W - 1) BB wa wb = nd (2 ^ y.W) y.L (fun s => m16 (f s) (g s)) := by
    rw [D.wa, D.wb, mo_eq hc.hW hc.hB hc.hJ hc.hQ (ab D.fs) (ab D.gs)]; rfl
  have hs : ∑ s ∈ range y.L, (if p s then m16 (f s) (g s) else 0) < 2 ^ y.W - 1 := by
    have h1 : ((∑ s ∈ range y.L, (if p s then m16 (f s) (g s) else 0) : ℕ) : ℝ) ≤ ∑ s ∈ range y.L, if y.K s then (23 : ℝ) * ‖cx f g s‖ else 0 := by
      push_cast
      refine sum_le_sum fun s hs => ?_
      by_cases h : p s = true
      · rw [if_pos h, if_pos (hp s (mem_range.mp hs) h)]; exact m16_le f g s
      · rw [if_neg h]; split_ifs <;> positivity
    exact_mod_cast h1.trans_lt D.sum
  rw [e1, mask_sum hX p hKM D.sm hs]
  push_cast
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun s _ => by split_ifs; exacts [by have := m16_ge f g s; linarith, by norm_num]

/-- the number of the test T1: other coefficients and rest, in sixteenths -/
def t1n (J P w1 BB KM X1 hs c wa wb M : ℕ) : ℕ := tt KM X1 hs c (mo J P w1 BB wa wb) M
/-- the test T1 -/
def t1b (X1 E wa wb : ℕ) : Bool := Nat.blt (Nat.mul E E) (Nat.mul (nat_lit 256) (Nat.add (Nat.mul (Nat.land wa X1) (Nat.land wa X1)) (Nat.mul (Nat.land wb X1) (Nat.land wb X1))))

/-- **T1**: the value is not 0 -/
theorem Rw.T1 {y : Ly} {μ : ℕ → ℂ} (h : Mo y μ) {j q A1 A2 B1 B2 M : ℕ} {z : ℂ} (r : Rw y μ j q A1 A2 B1 B2 M z) {BB N1 PP J P BC C KM X1 c wa wb : ℕ} (hc : Rdc y.W y.L BB N1 PP J P)
    (hBC : BC = BB + C) (hC : 2 ^ (y.W * y.L) ∣ C) (hC' : j * (8192 * y.N ^ 2) ≤ C) (hR : 23 * ((y.D + 1) * (j * y.T)) < 2 ^ y.W - 1) (hX : X1 = 2 ^ y.W - 1)
    (hKM : KM = mask (2 ^ y.W) y.L (fun s => y.K s && !(Nat.beq s 0))) (h23 : 23 * y.np ≤ c)
    (hwa : wa = abw PP J (y.W - 1) (Nat.land (Nat.sub (Nat.add A1 BC) A2) N1)) (hwb : wb = abw PP J (y.W - 1) (Nat.land (Nat.sub (Nat.add B1 BC) B2) N1))
    (ht : t1b X1 (t1n J P (y.W - 1) BB KM X1 (y.W * (y.D + 1)) c wa wb M) wa wb = true) : z ≠ 0 := by
  obtain ⟨f, g, D⟩ := r.dig h hc hBC hC hC' hR
  rw [← hwa, ← hwb] at D
  intro hz
  obtain ⟨h1, h2, h3, h4⟩ := h.h0
  have o := D.others hc hX (fun s => y.K s && !(Nat.beq s 0)) (fun s _ e => by rw [Bool.and_eq_true] at e; exact e.1) hKM
  have hnp : ((∑ s ∈ range y.L, if (y.K s && !(Nat.beq s 0)) = true then 1 else 0 : ℕ) : ℝ) ≤ y.np := by
    unfold Ly.np; norm_cast
    refine sum_le_sum fun s _ => ?_
    by_cases e : y.K s = true
    · rw [if_pos e]; split_ifs <;> norm_num
    · rw [if_neg e, if_neg (fun e' => e (by rw [Bool.and_eq_true] at e'; exact e'.1))]
  have h5 : (23 : ℝ) * y.np ≤ c := by exact_mod_cast h23
  -- the constant coefficient
  have e0 : val y μ (cx f g) = cx f g 0 + ∑ s ∈ range y.L, (if (y.K s && !(Nat.beq s 0)) = true then cx f g s * μ s else 0) := by
    unfold val
    rw [← add_sum_erase _ _ (mem_range.mpr h1), if_pos h2, h4, mul_one]
    congr 1
    rw [← add_sum_erase _ (fun s => if (y.K s && !(Nat.beq s 0)) = true then cx f g s * μ s else 0) (mem_range.mpr h1), if_neg (by simp), zero_add]
    refine sum_congr rfl fun s hs => ?_
    have hs0 : s ≠ 0 := (mem_erase.mp hs).1
    have : Nat.beq s 0 = false := by cases h : Nat.beq s 0 with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true h) hs0
    rw [this]; simp
  have e1 : ‖cx f g 0‖ ≤ (∑ s ∈ range y.L, if (y.K s && !(Nat.beq s 0)) = true then ‖cx f g s‖ else 0) + (Nat.shiftRight M (y.W * (y.D + 1)) : ℕ) := by
    have h6 := D.err
    rw [hz, zero_mul, zero_sub, norm_neg, e0] at h6
    have h7 := norm_sub_le (cx f g 0 + ∑ s ∈ range y.L, (if (y.K s && !(Nat.beq s 0)) = true then cx f g s * μ s else 0)) (∑ s ∈ range y.L, (if (y.K s && !(Nat.beq s 0)) = true then cx f g s * μ s else 0))
    rw [add_sub_cancel_right] at h7
    have h8 : ‖∑ s ∈ range y.L, (if (y.K s && !(Nat.beq s 0)) = true then cx f g s * μ s else 0)‖ ≤ ∑ s ∈ range y.L, if (y.K s && !(Nat.beq s 0)) = true then ‖cx f g s‖ else 0 :=
      (norm_sum_le _ _).trans (sum_le_sum fun s _ => by split_ifs; exacts [by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (h.le s), by simp])
    linarith
  have e2 : 16 * ‖cx f g 0‖ ≤ (t1n J P (y.W - 1) BB KM X1 (y.W * (y.D + 1)) c wa wb M : ℝ) := by
    have : (t1n J P (y.W - 1) BB KM X1 (y.W * (y.D + 1)) c wa wb M : ℝ) = (Nat.mod (Nat.land (mo J P (y.W - 1) BB wa wb) KM) X1 : ℕ) + 16 * (Nat.shiftRight M (y.W * (y.D + 1)) : ℕ) + c := by
      show ((Nat.mod (Nat.land (mo J P (y.W - 1) BB wa wb) KM) X1 + 16 * Nat.shiftRight M (y.W * (y.D + 1)) + c : ℕ) : ℝ) = _
      push_cast; ring
    rw [this]; linarith
  -- the digits at place 0
  have hW2 : 2 ^ y.W = 2 * 2 ^ (y.W - 1) := by rw [← pow_succ']; congr 1; have := hc.hW; omega
  have d0 : ∀ {f : ℕ → ℤ}, (∀ s < y.L, |f s| < 2 ^ (y.W - 1)) → ab1 (f 0) < 2 ^ y.W := fun {f} hf => by
    have h3 := hf 0 h1
    have h4 := ab1_le (f 0)
    rw [Int.abs_eq_natAbs] at h3
    have : (f 0).natAbs < 2 ^ (y.W - 1) := by exact_mod_cast h3
    omega
  have xa : Nat.land wa X1 = ab1 (f 0) := by rw [D.wa]; exact low_digit h1 hX (d0 D.fs)
  have xb : Nat.land wb X1 = ab1 (g 0) := by rw [D.wb]; exact low_digit h1 hX (d0 D.gs)
  unfold t1b at ht
  rw [xa, xb] at ht
  have h9 := Nat.ble_eq.mp ht
  have h10 : (t1n J P (y.W - 1) BB KM X1 (y.W * (y.D + 1)) c wa wb M : ℝ) ^ 2 < 256 * ((ab1 (f 0) : ℝ) ^ 2 + (ab1 (g 0) : ℝ) ^ 2) := by
    have : t1n J P (y.W - 1) BB KM X1 (y.W * (y.D + 1)) c wa wb M * t1n J P (y.W - 1) BB KM X1 (y.W * (y.D + 1)) c wa wb M < 256 * (ab1 (f 0) * ab1 (f 0) + ab1 (g 0) * ab1 (g 0)) := h9
    have h' : ((t1n J P (y.W - 1) BB KM X1 (y.W * (y.D + 1)) c wa wb M * t1n J P (y.W - 1) BB KM X1 (y.W * (y.D + 1)) c wa wb M : ℕ) : ℝ) < ((256 * (ab1 (f 0) * ab1 (f 0) + ab1 (g 0) * ab1 (g 0)) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h'; nlinarith
  have n0 : ‖cx f g 0‖ ^ 2 = (f 0 : ℝ) ^ 2 + (g 0 : ℝ) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, cx_re, cx_im]; ring
  have sqa : ∀ x : ℤ, (ab1 x : ℝ) ^ 2 ≤ (x : ℝ) ^ 2 := fun x => by
    have h3 : (ab1 x : ℝ) ≤ |(x : ℝ)| := by
      have : ((ab1 x : ℕ) : ℝ) ≤ ((x.natAbs : ℕ) : ℝ) := by exact_mod_cast ab1_le x
      rwa [Nat.cast_natAbs, Int.cast_abs] at this
    rw [← sq_abs (x : ℝ)]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) h3 2
  have h11 := pow_le_pow_left₀ (by positivity) e2 2
  rw [mul_pow, n0] at h11
  have := sqa (f 0); have := sqa (g 0)
  linarith

end PT
#print axioms PT.Rw.dig
#print axioms PT.Rw.T1
