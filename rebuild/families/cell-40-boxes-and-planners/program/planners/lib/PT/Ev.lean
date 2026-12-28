import PT.Cst0
import PT.Sca

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option linter.deprecated false
set_option maxHeartbeats 1000000

/-! # PT.Ev (k40Tm4, 2026-12-23): packed Taylor evaluator, part 17: pieces of an evaluation function for a driver

* `fr`: a number is forced to a numeral and handed on (compiled code: just handed on); `orB`, `iteO`;
* `brc`: the test for the branch of the third letter; `lamS`: the constants in a state word; `cpW`: comparison of two state words (`0 < Re (new conj old)` for the three constants). -/

namespace PT

/-- hand on the VALUE of `n` -/
def frN {A : Type} (n : ℕ) (k : ℕ → A) : A := k n
@[implemented_by frN] def fr {A : Type} (n : ℕ) (k : ℕ → A) : A := @Nat.rec (fun _ => A) (k 0) (fun m _ => k m) (Nat.succ n)
theorem fr_eq {A : Type} (n : ℕ) (k : ℕ → A) : fr n k = k n := rfl

def orB (a b : Bool) : Bool := @Bool.rec (fun _ => Bool) b true a
theorem orB_t {a b : Bool} (h : orB a b = true) : a = true ∨ b = true := by cases a <;> cases b <;> simp_all [orB]
/-- `if c then t else e` -/
def iteO {A : Type} (c : Bool) (t e : A) : A := @Bool.rec (fun _ => A) e t c

theorem iteO_tt {A : Type} (t e : A) : iteO true t e = t := rfl
theorem iteO_ff {A : Type} (t e : A) : iteO false t e = e := rfl

/-! ## the branch of the third letter -/

def brc2 (A1 A2 B1 B2 : ℕ) : Bool :=
  Nat.ble (Nat.succ (Nat.mul (nat_lit 25) (Nat.mul (adf B1 B2) (adf B1 B2)))) (Nat.mul (nat_lit 39) (Nat.mul (Nat.sub A1 A2) (Nat.sub A1 A2)))
/-- `Re (lam Lc) ≥ 5/8 |lam Lc|`; offsets 2048 and 8192 -/
def brc (l1 l2 c1 c2 : ℕ) : Bool :=
  brc2 (Nat.add (Nat.add (Nat.mul l1 c1) (Nat.mul (nat_lit 8192) l2)) (Nat.mul (nat_lit 2048) c2)) (Nat.add (Nat.add (Nat.mul l2 c2) (Nat.mul (nat_lit 8192) l1)) (Nat.mul (nat_lit 2048) c1))
    (Nat.add (Nat.add (Nat.mul l1 c2) (Nat.mul l2 c1)) (nat_lit 33554432)) (Nat.add (Nat.mul (nat_lit 8192) (Nat.add l1 l2)) (Nat.mul (nat_lit 2048) (Nat.add c1 c2)))

theorem brc_le {l1 l2 c1 c2 : ℕ} (h : brc l1 l2 c1 c2 = true) :
    25 * (adf (l1 * c2 + l2 * c1 + 33554432) (8192 * (l1 + l2) + 2048 * (c1 + c2)) * adf (l1 * c2 + l2 * c1 + 33554432) (8192 * (l1 + l2) + 2048 * (c1 + c2))) + 1 ≤
      39 * ((l1 * c1 + 8192 * l2 + 2048 * c2 - (l2 * c2 + 8192 * l1 + 2048 * c1)) * (l1 * c1 + 8192 * l2 + 2048 * c2 - (l2 * c2 + 8192 * l1 + 2048 * c1))) := by
  unfold brc brc2 at h
  have h1 := Nat.le_of_ble_eq_true h
  simp only [Nat.succ_eq_add_one, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at h1
  exact h1

theorem aux58 {A B : ℝ} (h : 25 * B ^ 2 + 1 ≤ 39 * A ^ 2) : 5 ^ 2 * (A ^ 2 + B ^ 2) ≤ (8 * A) ^ 2 := by nlinarith

theorem brc_ok {l1 l2 c1 c2 : ℕ} (h : brc l1 l2 c1 c2 = true) {lam Lc : ℂ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hlam : lam = ((((l1 : ℤ) - 2048 : ℤ) : ℂ) + (((l2 : ℤ) - 2048 : ℤ) : ℂ) * Complex.I) / (s : ℂ))
    (hLc : Lc = ((((c1 : ℤ) - 8192 : ℤ) : ℂ) + (((c2 : ℤ) - 8192 : ℤ) : ℂ) * Complex.I) / (t : ℂ)) : 5 * ‖lam * Lc‖ ≤ 8 * (lam * Lc).re := by
  obtain ⟨X, hX⟩ : ∃ X : ℤ, X = (l1 : ℤ) - 2048 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℤ, Y = (l2 : ℤ) - 2048 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℤ, p = (c1 : ℤ) - 8192 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℤ, q = (c2 : ℤ) - 8192 := ⟨_, rfl⟩
  rw [← hX, ← hY] at hlam
  rw [← hp, ← hq] at hLc
  have h1 := brc_le h
  have eB : adf (l1 * c2 + l2 * c1 + 33554432) (8192 * (l1 + l2) + 2048 * (c1 + c2)) = (X * q + Y * p).natAbs := adf_eq (by push_cast; rw [hX, hY, hp, hq]; ring)
  rw [eB] at h1
  -- the real part is positive
  have hA : l2 * c2 + 8192 * l1 + 2048 * c1 < l1 * c1 + 8192 * l2 + 2048 * c2 := by
    by_contra hno
    rw [not_lt] at hno
    rw [Nat.sub_eq_zero_of_le hno] at h1
    omega
  have eA : ((l1 * c1 + 8192 * l2 + 2048 * c2 - (l2 * c2 + 8192 * l1 + 2048 * c1) : ℕ) : ℤ) = X * p - Y * q := by
    rw [Nat.cast_sub hA.le]; push_cast; rw [hX, hY, hp, hq]; ring
  have hA0 : 0 < X * p - Y * q := by rw [← eA]; have := Nat.sub_pos_of_lt hA; exact_mod_cast this
  have h2 : 25 * (X * q + Y * p) ^ 2 + 1 ≤ 39 * (X * p - Y * q) ^ 2 := by
    have h3 : ((25 * ((X * q + Y * p).natAbs * (X * q + Y * p).natAbs) + 1 : ℕ) : ℤ) ≤ ((39 * ((l1 * c1 + 8192 * l2 + 2048 * c2 - (l2 * c2 + 8192 * l1 + 2048 * c1)) * (l1 * c1 + 8192 * l2 + 2048 * c2 - (l2 * c2 + 8192 * l1 + 2048 * c1))) : ℕ) : ℤ) := by exact_mod_cast h1
    rw [Nat.cast_add, Nat.cast_mul 25, Nat.cast_mul (X * q + Y * p).natAbs, Int.natAbs_mul_self', Nat.cast_mul 39, Nat.cast_mul, eA] at h3
    push_cast at h3; nlinarith
  have hAr : (0 : ℝ) < X * p - Y * q := by exact_mod_cast hA0
  have h2r : 25 * ((X : ℝ) * q + Y * p) ^ 2 + 1 ≤ 39 * ((X : ℝ) * p - Y * q) ^ 2 := by exact_mod_cast h2
  have hst : (0 : ℝ) < s * t := mul_pos hs ht
  have e : lam * Lc = ((((X : ℝ) * p - Y * q : ℝ) : ℂ) + (((X : ℝ) * q + Y * p : ℝ) : ℂ) * Complex.I) / ((s * t : ℝ) : ℂ) := by
    rw [hlam, hLc]; push_cast
    have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    field_simp
    linear_combination ((Y : ℂ) * q) * Complex.I_sq
  rw [e, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hst, Complex.div_ofReal_re, mul_div_assoc', mul_div_assoc', div_le_div_iff_of_pos_right hst]
  have n0 : ‖(((X : ℝ) * p - Y * q : ℝ) : ℂ) + (((X : ℝ) * q + Y * p : ℝ) : ℂ) * Complex.I‖ ^ 2 = ((X : ℝ) * p - Y * q) ^ 2 + ((X : ℝ) * q + Y * p) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  have re0 : ((((X : ℝ) * p - Y * q : ℝ) : ℂ) + (((X : ℝ) * q + Y * p : ℝ) : ℂ) * Complex.I).re = (X : ℝ) * p - Y * q := by simp
  rw [re0]
  have h8 : 0 ≤ 8 * ((X : ℝ) * p - Y * q) := by linarith
  refine le_of_sq_le_sq ?_ h8
  rw [mul_pow, n0]; exact aux58 h2r

/-! ## state words -/

/-- six numbers of 14 bits and a rest -/
def stw (a1 a2 b1 b2 c1 c2 y : ℕ) : ℕ :=
  Nat.add a1 (Nat.shiftLeft (Nat.add a2 (Nat.shiftLeft (Nat.add b1 (Nat.shiftLeft (Nat.add b2 (Nat.shiftLeft (Nat.add c1 (Nat.shiftLeft (Nat.add c2 (Nat.shiftLeft y (nat_lit 14))) (nat_lit 14))) (nat_lit 14))) (nat_lit 14))) (nat_lit 14))) (nat_lit 14))

theorem stw_get {a1 a2 b1 b2 c1 c2 y : ℕ} (h1 : a1 ≤ 16383) (h2 : a2 ≤ 16383) (h3 : b1 ≤ 16383) (h4 : b2 ≤ 16383) (h5 : c1 ≤ 16383) (h6 : c2 ≤ 16383) :
    stw a1 a2 b1 b2 c1 c2 y % 16384 = a1 ∧ stw a1 a2 b1 b2 c1 c2 y / 16384 % 16384 = a2 ∧ stw a1 a2 b1 b2 c1 c2 y / 268435456 % 16384 = b1 ∧ stw a1 a2 b1 b2 c1 c2 y / 4398046511104 % 16384 = b2 ∧
      stw a1 a2 b1 b2 c1 c2 y / 72057594037927936 % 16384 = c1 ∧ stw a1 a2 b1 b2 c1 c2 y / 1180591620717411303424 % 16384 = c2 := by
  have e : stw a1 a2 b1 b2 c1 c2 y = a1 + (a2 + (b1 + (b2 + (c1 + (c2 + y * 16384) * 16384) * 16384) * 16384) * 16384) * 16384 := by
    unfold stw
    simp only [Nat.add_eq]
    have s : ∀ z : ℕ, Nat.shiftLeft z 14 = z * 16384 := fun z => by have e : Nat.shiftLeft z 14 = z * 2 ^ 14 := Nat.shiftLeft_eq _ _; rw [e]; norm_num
    simp only [s]
  rw [e]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- the constants in a state word: number `i = 0, 1, 2` -/
noncomputable def lamS (w i : ℕ) : ℂ := ((((w / 2 ^ (28 * i) % 16384 : ℕ) : ℤ) - ((8192 : ℕ) : ℤ) : ℤ) : ℂ) / 2 ^ 8 + (((((w / 2 ^ (28 * i + 14) % 16384 : ℕ) : ℤ) - ((8192 : ℕ) : ℤ) : ℤ) : ℂ)) * Complex.I / 2 ^ 8

def dot14 (l1 l2 o1 o2 : ℕ) : Bool := Nat.ble (Nat.succ (Nat.mul (nat_lit 8192) (Nat.add (Nat.add l1 l2) (Nat.add o1 o2)))) (Nat.add (Nat.add (Nat.mul l1 o1) (Nat.mul l2 o2)) (nat_lit 134217728))
def prt (w s : ℕ) : ℕ := Nat.land (Nat.shiftRight w s) (nat_lit 16383)
/-- **the comparison of two state words** -/
def cpW (o w : ℕ) : Bool :=
  an (dot14 (prt w (nat_lit 0)) (prt w (nat_lit 14)) (prt o (nat_lit 0)) (prt o (nat_lit 14))) (an (dot14 (prt w (nat_lit 28)) (prt w (nat_lit 42)) (prt o (nat_lit 28)) (prt o (nat_lit 42)))
    (dot14 (prt w (nat_lit 56)) (prt w (nat_lit 70)) (prt o (nat_lit 56)) (prt o (nat_lit 70))))

theorem dot14_le {a b c d : ℕ} (h : dot14 a b c d = true) : 8192 * (a + b + (c + d)) + 1 ≤ a * c + b * d + 134217728 := by
  unfold dot14 at h
  have h1 := Nat.le_of_ble_eq_true h
  simp only [Nat.succ_eq_add_one, Nat.add_eq, Nat.mul_eq] at h1
  exact h1

theorem dot14_ok {w o i s1 s2 : ℕ} (e1 : s1 = 28 * i) (e2 : s2 = 28 * i + 14) (h : dot14 (prt w s1) (prt w s2) (prt o s1) (prt o s2) = true) : 0 < (lamS w i * (starRingEnd ℂ) (lamS o i)).re := by
  have pe : ∀ v s : ℕ, prt v s = v / 2 ^ s % 16384 := fun v s => by
    show (v >>> s) &&& (2 ^ 14 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  rw [pe, pe, pe, pe, e1, e2] at h
  unfold lamS
  generalize w / 2 ^ (28 * i) % 16384 = a at h ⊢
  generalize w / 2 ^ (28 * i + 14) % 16384 = b at h ⊢
  generalize o / 2 ^ (28 * i) % 16384 = c at h ⊢
  generalize o / 2 ^ (28 * i + 14) % 16384 = d at h ⊢
  have h2 := dot14_le h
  have h3 : (0 : ℝ) < ((a : ℝ) - 8192) * (c - 8192) + (b - 8192) * (d - 8192) := by
    have : (8192 * ((a : ℝ) + b + (c + d)) + 1) ≤ a * c + b * d + 134217728 := by exact_mod_cast h2
    nlinarith
  have e : ∀ u v : ℕ, ((((u : ℤ) - ((8192 : ℕ) : ℤ) : ℤ) : ℂ) / 2 ^ 8 + (((v : ℤ) - ((8192 : ℕ) : ℤ) : ℤ) : ℂ) * Complex.I / 2 ^ 8) = (((((u : ℝ) - 8192) / 256 : ℝ) : ℂ) + ((((v : ℝ) - 8192) / 256 : ℝ) : ℂ) * Complex.I) := fun u v => by push_cast; ring
  rw [e a b, e c d]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im, Complex.neg_re, Complex.neg_im]
  nlinarith

theorem dot0 {o w : ℕ} (h : dot14 (prt w (nat_lit 0)) (prt w (nat_lit 14)) (prt o (nat_lit 0)) (prt o (nat_lit 14)) = true) : 0 < (lamS w 0 * (starRingEnd ℂ) (lamS o 0)).re := dot14_ok (i := 0) (s1 := 0) (s2 := 14) rfl rfl h
theorem dot1 {o w : ℕ} (h : dot14 (prt w (nat_lit 28)) (prt w (nat_lit 42)) (prt o (nat_lit 28)) (prt o (nat_lit 42)) = true) : 0 < (lamS w 1 * (starRingEnd ℂ) (lamS o 1)).re := dot14_ok (i := 1) (s1 := 28) (s2 := 42) rfl rfl h
theorem dot2 {o w : ℕ} (h : dot14 (prt w (nat_lit 56)) (prt w (nat_lit 70)) (prt o (nat_lit 56)) (prt o (nat_lit 70)) = true) : 0 < (lamS w 2 * (starRingEnd ℂ) (lamS o 2)).re := dot14_ok (i := 2) (s1 := 56) (s2 := 70) rfl rfl h
theorem cpW_ok {o w : ℕ} (h : cpW o w = true) : 0 < (lamS w 0 * (starRingEnd ℂ) (lamS o 0)).re ∧ 0 < (lamS w 1 * (starRingEnd ℂ) (lamS o 1)).re ∧ 0 < (lamS w 2 * (starRingEnd ℂ) (lamS o 2)).re :=
  have k := an_t h
  have k2 := an_t k.2
  ⟨dot0 k.1, dot1 k2.1, dot2 k2.2⟩

/-- a bit of the number of the dead pairs -/
def bits (a b c d : Bool) : ℕ := Nat.add (iteN a (nat_lit 1) (nat_lit 0)) (Nat.add (iteN b (nat_lit 2) (nat_lit 0)) (Nat.add (iteN c (nat_lit 4) (nat_lit 0)) (iteN d (nat_lit 8) (nat_lit 0))))
theorem bits_ok (a b c d : Bool) : (bits a b c d).testBit 0 = a ∧ (bits a b c d).testBit 1 = b ∧ (bits a b c d).testBit 2 = c ∧ (bits a b c d).testBit 3 = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

end PT
#print axioms PT.brc_ok
#print axioms PT.stw_get
#print axioms PT.cpW_ok
#print axioms PT.bits_ok
