import PT.Test
import PT.Fast

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.deprecated false
set_option maxHeartbeats 1000000

/-! # PT.Sgn (k40Tm4, 2026-12-23): packed Taylor evaluator, part 15: signs and sizes of numbers that are real

Monomials without the complex variable have real values, so their coefficients count only with the real (imaginary) part. `Rg.sgn`: the constant coefficients and the sums of all other terms, for both parts;
`im_ne`, `re_neg`, `re_up`, `abs_lo`, `abs_up`: the tests of a number that is real at the point. -/

namespace PT

open Finset

theorem val_split {y : Ly} {μ : ℕ → ℂ} (h : Mo y μ) (F : ℕ → ℂ) : val y μ F = F 0 + ∑ s ∈ range y.L, (if (y.K s && !(Nat.beq s 0)) = true then F s * μ s else 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := h.h0
  unfold val
  rw [← add_sum_erase _ _ (mem_range.mpr h1), if_pos h2, h4, mul_one]
  congr 1
  rw [← add_sum_erase _ (fun s => if (y.K s && !(Nat.beq s 0)) = true then F s * μ s else 0) (mem_range.mpr h1), if_neg (by simp), zero_add]
  refine sum_congr rfl fun s hs => ?_
  have hs0 : s ≠ 0 := (mem_erase.mp hs).1
  have : Nat.beq s 0 = false := by cases h : Nat.beq s 0 with
    | false => rfl
    | true => exact absurd (Nat.eq_of_beq_eq_true h) hs0
  rw [this]; simp

section Part

variable {y : Ly} {μ : ℕ → ℂ} {pr : ℕ → Bool}

theorem im_part (h : Mo y μ) (hpr : ∀ s, pr s = true → (μ s).im = 0) (f g : ℕ → ℤ) :
    |(val y μ (cx f g)).im - g 0| ≤ ∑ s ∈ range y.L, if (y.K s && !(Nat.beq s 0)) = true then (if pr s = true then |(g s : ℝ)| else ‖cx f g s‖) else 0 := by
  rw [val_split h, Complex.add_im, cx_im, add_sub_cancel_left, Complex.im_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
  split_ifs with h1 h2
  · rw [Complex.mul_im, hpr s h2, mul_zero, zero_add, cx_im, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ((Complex.abs_re_le_norm _).trans (h.le s))
  · refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (h.le s)
  · simp

theorem re_part (h : Mo y μ) (hpr : ∀ s, pr s = true → (μ s).im = 0) (f g : ℕ → ℤ) :
    |(val y μ (cx f g)).re - f 0| ≤ ∑ s ∈ range y.L, if (y.K s && !(Nat.beq s 0)) = true then (if pr s = true then |(f s : ℝ)| else ‖cx f g s‖) else 0 := by
  rw [val_split h, Complex.add_re, cx_re, add_sub_cancel_left, Complex.re_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
  split_ifs with h1 h2
  · rw [Complex.mul_re, hpr s h2, mul_zero, sub_zero, cx_re, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ((Complex.abs_re_le_norm _).trans (h.le s))
  · refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (h.le s)
  · simp

end Part

/-- the sum of the other terms of one part: `v` absolute digits of the part, `w` digits of the moduli in sixteenths -/
def sgs (KR KZ X1 v w : ℕ) : ℕ := Nat.mod (Nat.add (Nat.land (Nat.mul (nat_lit 16) v) KR) (Nat.land w KZ)) X1

theorem ab_m16l (x y : ℤ) : 16 * ab1 x ≤ m16 x y := by unfold m16; omega
theorem ab_m16r (x y : ℤ) : 16 * ab1 y ≤ m16 x y := by unfold m16; omega

theorem Dig.part {y : Ly} {μ : ℕ → ℂ} {q va wa vb wb e : ℕ} {z : ℂ} {f g : ℕ → ℤ} (D : Dig y μ q va wa vb wb e z f g) {BB N1 PP J P X1 KR KZ : ℕ} (hc : Rdc y.W y.L BB N1 PP J P) (hX : X1 = 2 ^ y.W - 1)
    {pr : ℕ → Bool} (hKR : KR = mask (2 ^ y.W) y.L (fun s => (y.K s && !(Nat.beq s 0)) && pr s)) (hKZ : KZ = mask (2 ^ y.W) y.L (fun s => (y.K s && !(Nat.beq s 0)) && !(pr s)))
    {k : ℕ → ℤ} {v : ℕ} (hv : v = nd (2 ^ y.W) y.L (fun s => ab1 (k s))) (hk : ∀ s, 16 * ab1 (k s) ≤ m16 (f s) (g s)) :
    16 * ∑ s ∈ range y.L, (if (y.K s && !(Nat.beq s 0)) = true then (if pr s = true then |(k s : ℝ)| else ‖cx f g s‖) else 0) ≤ (sgs KR KZ X1 v (mo J P (y.W - 1) BB wa wb) : ℕ) + 23 * (y.np : ℝ) := by
  have ab : ∀ {f : ℕ → ℤ}, (∀ s < y.L, |f s| < 2 ^ (y.W - 1)) → ∀ s < y.L, ab1 (f s) < 2 ^ (y.W - 1) := fun {f} hf s hs => by
    have h3 := hf s hs
    have h4 := ab1_le (f s)
    rw [Int.abs_eq_natAbs] at h3
    have : (f s).natAbs < 2 ^ (y.W - 1) := by exact_mod_cast h3
    omega
  have e1 : mo J P (y.W - 1) BB wa wb = nd (2 ^ y.W) y.L (fun s => m16 (f s) (g s)) := by
    rw [D.wa, D.wb, mo_eq hc.hW hc.hB hc.hJ hc.hQ (ab D.fs) (ab D.gs)]; rfl
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℕ, d = fun s => (if ((y.K s && !(Nat.beq s 0)) && pr s) = true then 16 * ab1 (k s) else 0) + (if ((y.K s && !(Nat.beq s 0)) && !(pr s)) = true then m16 (f s) (g s) else 0) := ⟨_, rfl⟩
  have dle : ∀ s, d s ≤ if y.K s then m16 (f s) (g s) else 0 := fun s => by
    have := hk s
    rw [hd]; beta_reduce
    cases y.K s <;> cases Nat.beq s 0 <;> cases pr s <;> simp <;> omega
  have hs : ∑ s ∈ range y.L, d s < 2 ^ y.W - 1 := by
    have h1 : ((∑ s ∈ range y.L, d s : ℕ) : ℝ) ≤ ∑ s ∈ range y.L, if y.K s then (23 : ℝ) * ‖cx f g s‖ else 0 := by
      push_cast
      refine sum_le_sum fun s _ => ?_
      have h2 : (d s : ℝ) ≤ ((if y.K s then m16 (f s) (g s) else 0 : ℕ) : ℝ) := by exact_mod_cast dle s
      refine h2.trans ?_
      split_ifs
      · exact m16_le f g s
      · simp
    exact_mod_cast h1.trans_lt D.sum
  have e2 : sgs KR KZ X1 v (mo J P (y.W - 1) BB wa wb) = ∑ s ∈ range y.L, d s := by
    have e3 : Nat.mul (nat_lit 16) v = nd (2 ^ y.W) y.L (fun s => 16 * ab1 (k s)) := by rw [hv]; exact nd_smul _ _ _ _
    unfold sgs
    rw [e3, e1, hKR, hKZ, land_mask (fun s hs => (hk s).trans_lt (D.sm s hs)), land_mask D.sm]
    have e4 := nd_add (2 ^ y.W) y.L (fun s => if ((y.K s && !(Nat.beq s 0)) && pr s) = true then 16 * ab1 (k s) else 0) (fun s => if ((y.K s && !(Nat.beq s 0)) && !(pr s)) = true then m16 (f s) (g s) else 0)
    show (_ + _) % X1 = _
    rw [e4, hX]
    have := nd_fold (X := 2 ^ y.W) (n := y.L) (d := 0) (w := d) Nat.one_le_two_pow (fun _ _ _ => Nat.zero_le _) hs
    rw [zero_add, pow_one, pow_zero, mul_one, hd] at this
    rw [hd]; exact this
  rw [e2]
  push_cast
  rw [mul_sum, np_cast, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  have a1 : (16 : ℝ) * |(k s : ℝ)| ≤ 16 * (ab1 (k s) : ℝ) + 16 := by
    have h1 : ((k s).natAbs : ℝ) ≤ (ab1 (k s) : ℝ) + 1 := by exact_mod_cast le_ab1 (k s)
    rw [Nat.cast_natAbs, Int.cast_abs] at h1; linarith
  have a2 := m16_ge f g s
  rw [hd]; beta_reduce
  cases y.K s <;> cases Nat.beq s 0 <;> cases pr s <;> simp <;> first | positivity | linarith

/-- **signs of a clean register**: constant coefficients `f0 + i g0` and the sums of all other terms, for both parts, in sixteenths -/
theorem Rg.sgn {y : Ly} {μ : ℕ → ℂ} (h : Mo y μ) {j q a b M : ℕ} {z : ℂ} (r : Rg y μ j q a b M z) {BB N1 PP J P BC C X1 KR KZ c : ℕ} {pr : ℕ → Bool} (hpr : ∀ s, pr s = true → (μ s).im = 0)
    (hT : j * 2 ^ y.u ≤ y.T) (hN : 2 * j ≤ 8192 * y.N) (hc : Rdc y.W y.L BB N1 PP J P)
    (hBC : BC = BB + C) (hC : 2 ^ (y.W * y.L) ∣ C) (hC' : 8192 * y.N ^ 2 ≤ C) (hR : 23 * ((y.D + 1) * y.T) < 2 ^ y.W - 1) (hX : X1 = 2 ^ y.W - 1)
    (hKR : KR = mask (2 ^ y.W) y.L (fun s => (y.K s && !(Nat.beq s 0)) && pr s)) (hKZ : KZ = mask (2 ^ y.W) y.L (fun s => (y.K s && !(Nat.beq s 0)) && !(pr s))) (h23 : 23 * y.np ≤ c)
    {va vb wa wb : ℕ} (hva : va = Nat.land (Nat.sub (Nat.add a BC) 0) N1) (hvb : vb = Nat.land (Nat.sub (Nat.add b BC) 0) N1) (hwa : wa = abw PP J (y.W - 1) va) (hwb : wb = abw PP J (y.W - 1) vb) :
    ∃ f0 g0 : ℤ, ((Nat.land va X1 : ℕ) : ℤ) = f0 + 2 ^ (y.W - 1) ∧ Nat.land wa X1 = ab1 f0 ∧ Nat.land wb X1 = ab1 g0 ∧
      16 * |z.im * 2 ^ q - g0| ≤ (Nat.add (Nat.add (sgs KR KZ X1 wb (mo J P (y.W - 1) BB wa wb)) (Nat.mul (nat_lit 16) (Nat.shiftRight M (y.W * (y.D + 1))))) c : ℕ) ∧
      16 * |z.re * 2 ^ q - f0| ≤ (Nat.add (Nat.add (sgs KR KZ X1 wa (mo J P (y.W - 1) BB wa wb)) (Nat.mul (nat_lit 16) (Nat.shiftRight M (y.W * (y.D + 1))))) c : ℕ) := by
  obtain ⟨f, g, D⟩ := (r.raw hT hN).dig h hc hBC hC (by rw [one_mul]; exact hC') (by rw [one_mul]; exact hR)
  rw [← hva, ← hvb, ← hwa, ← hwb] at D
  obtain ⟨h1, h2, h3, h4⟩ := h.h0
  have hW2 : 2 ^ y.W = 2 * 2 ^ (y.W - 1) := by rw [← pow_succ']; congr 1; have := hc.hW; omega
  have d0 : ∀ {f : ℕ → ℤ}, (∀ s < y.L, |f s| < 2 ^ (y.W - 1)) → ab1 (f 0) < 2 ^ y.W := fun {f} hf => by
    have h3 := hf 0 h1
    have h4 := ab1_le (f 0)
    rw [Int.abs_eq_natAbs] at h3
    have : (f 0).natAbs < 2 ^ (y.W - 1) := by exact_mod_cast h3
    omega
  have h23' : (23 : ℝ) * y.np ≤ c := by exact_mod_cast h23
  have e0 := D.err
  have n1 : ((2 : ℂ) ^ q).re = 2 ^ q ∧ ((2 : ℂ) ^ q).im = 0 := by
    have : ((2 : ℂ) ^ q) = (((2 : ℝ) ^ q : ℝ) : ℂ) := by push_cast; ring
    rw [this]; exact ⟨Complex.ofReal_re _, Complex.ofReal_im _⟩
  have eim : (z * 2 ^ q).im = z.im * 2 ^ q := by rw [Complex.mul_im, n1.1, n1.2]; ring
  have ere : (z * 2 ^ q).re = z.re * 2 ^ q := by rw [Complex.mul_re, n1.1, n1.2]; ring
  refine ⟨f 0, g 0, ?_, ?_, ?_, ?_, ?_⟩
  · have hf := abs_lt.mp (D.fs 0 h1)
    have p2 : (2 : ℤ) ^ y.W = 2 * 2 ^ (y.W - 1) := by exact_mod_cast hW2
    have e : Nat.land va X1 = (f 0 + ((2 ^ (y.W - 1) : ℕ) : ℤ)).toNat := by
      rw [D.va]
      refine low_digit h1 hX ?_
      have : ((f 0 + ((2 ^ (y.W - 1) : ℕ) : ℤ)).toNat : ℤ) < ((2 ^ y.W : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg (by push_cast; linarith)]; push_cast; rw [p2]; linarith
      exact_mod_cast this
    rw [e, Int.toNat_of_nonneg (by push_cast; linarith)]; push_cast; ring
  · rw [D.wa]; exact low_digit h1 hX (d0 D.fs)
  · rw [D.wb]; exact low_digit h1 hX (d0 D.gs)
  · have p1 := im_part h hpr f g
    have p2 := D.part hc hX hKR hKZ D.wb (fun s => ab_m16r _ _)
    have p3 : |(z * 2 ^ q).im - (val y μ (cx f g)).im| ≤ (Nat.shiftRight M (y.W * (y.D + 1)) : ℕ) := by
      rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans e0
    have p4 : |z.im * 2 ^ q - g 0| ≤ |(z * 2 ^ q).im - (val y μ (cx f g)).im| + |(val y μ (cx f g)).im - g 0| := by rw [eim]; exact abs_sub_le _ _ _
    show _ ≤ ((_ + 16 * _ + c : ℕ) : ℝ)
    push_cast
    linarith
  · have p1 := re_part h hpr f g
    have p2 := D.part hc hX hKR hKZ D.wa (fun s => ab_m16l _ _)
    have p3 : |(z * 2 ^ q).re - (val y μ (cx f g)).re| ≤ (Nat.shiftRight M (y.W * (y.D + 1)) : ℕ) := by
      rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans e0
    have p4 : |z.re * 2 ^ q - f 0| ≤ |(z * 2 ^ q).re - (val y μ (cx f g)).re| + |(val y μ (cx f g)).re - f 0| := by rw [ere]; exact abs_sub_le _ _ _
    show _ ≤ ((_ + 16 * _ + c : ℕ) : ℝ)
    push_cast
    linarith

/-! ## tests of a number that is real at the point: `z = r` -/

section Tests

variable {q : ℕ} {r : ℝ} {f0 g0 : ℤ} {S : ℕ}

/-- the imaginary part is not 0 -/
theorem im_ne (h : 16 * |(0 : ℝ) * 2 ^ q - g0| ≤ S) (ht : Nat.ble (Nat.succ S) (Nat.mul (nat_lit 16) (ab1 g0)) = true) : False := by
  have h1 : S + 1 ≤ 16 * ab1 g0 := Nat.le_of_ble_eq_true ht
  have h2 := ab1_le g0
  have h3 : (S : ℝ) + 1 ≤ 16 * ((g0.natAbs : ℕ) : ℝ) := by exact_mod_cast h1.trans (Nat.mul_le_mul_left 16 h2)
  rw [Nat.cast_natAbs, Int.cast_abs] at h3
  rw [zero_mul, zero_sub, abs_neg] at h
  linarith

/-- an upper bound of the number: `V + 16 B`, `B` the offset -/
theorem re_up {va B : ℕ} (h : 16 * |r * 2 ^ q - f0| ≤ S) (hv : (va : ℤ) = f0 + B) : 16 * (r * 2 ^ q) ≤ ((Nat.add (Nat.mul (nat_lit 16) va) S : ℕ) : ℝ) - 16 * B := by
  have h1 := (abs_le.mp ((le_div_iff₀' (by norm_num : (0 : ℝ) < 16)).mpr h)).2
  have h2 : (va : ℝ) = f0 + B := by exact_mod_cast hv
  show _ ≤ ((16 * va + S : ℕ) : ℝ) - _
  push_cast
  rw [h2]
  have : (S : ℝ) / 16 * 16 = S := by ring
  linarith

/-- the bounds of the absolute value -/
theorem abs_up (h : 16 * |r * 2 ^ q - f0| ≤ S) : 16 * (|r| * 2 ^ q) ≤ (Nat.add (Nat.mul (nat_lit 16) (Nat.succ (ab1 f0))) S : ℕ) := by
  have h1 := abs_sub_abs_le_abs_sub (r * 2 ^ q) f0
  have e : |r * 2 ^ q| = |r| * 2 ^ q := by rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ q)]
  have h3 : ((f0.natAbs : ℕ) : ℝ) ≤ (ab1 f0 : ℝ) + 1 := by exact_mod_cast le_ab1 f0
  rw [Nat.cast_natAbs, Int.cast_abs] at h3
  show _ ≤ ((16 * (ab1 f0 + 1) + S : ℕ) : ℝ)
  push_cast
  rw [e] at h1; linarith

theorem abs_lo (h : 16 * |r * 2 ^ q - f0| ≤ S) : ((Nat.sub (Nat.mul (nat_lit 16) (ab1 f0)) S : ℕ) : ℝ) ≤ 16 * (|r| * 2 ^ q) := by
  have h1 := abs_sub_abs_le_abs_sub (f0 : ℝ) (r * 2 ^ q)
  rw [abs_sub_comm] at h1
  have e : |r * 2 ^ q| = |r| * 2 ^ q := by rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ q)]
  have h3 : (ab1 f0 : ℝ) ≤ ((f0.natAbs : ℕ) : ℝ) := by exact_mod_cast ab1_le f0
  rw [Nat.cast_natAbs, Int.cast_abs] at h3
  rcases le_total S (16 * ab1 f0) with hle | hle
  · show ((16 * ab1 f0 - S : ℕ) : ℝ) ≤ _
    rw [Nat.cast_sub hle]; push_cast
    rw [e] at h1; linarith
  · have : Nat.sub (Nat.mul (nat_lit 16) (ab1 f0)) S = 0 := Nat.sub_eq_zero_of_le hle
    rw [this]; push_cast; positivity

end Tests

end PT
#print axioms PT.Rg.sgn
#print axioms PT.im_ne
#print axioms PT.re_up
#print axioms PT.abs_lo
