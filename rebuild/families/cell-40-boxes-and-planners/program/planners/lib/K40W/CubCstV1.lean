import K40W.MassV1
import K40W.CubOrdV1

set_option autoImplicit false
set_option maxRecDepth 100000

/-!
# `K40W.CubCstV1` (k40Leaf1, 2026-12-23): the constants of the cubic chart from the registers of a mass box

* `fcF`: a register with numerals; `toF q x`: a register at the scale `q`;
* `rghF`: a rough value of a register as two numbers with offset, and its error;
* `cubF c w R`: the registers `G0 = - wP / wJ`, `G1 = - wQ / wJ` (scale 30), `Q1 .. Q6` (one common scale) and a rough value of `κ = wQ / wP` for the chart `c`; `QR.Ok`; **`cubF_ok`**.
-/

namespace K40W.Flt

open PT PT.L35 K40W

section Prg

variable {A : Type}

/-- hand on a register with numerals -/
def fcF (x : FR) (K : FR → Option A) : Option A := frc x.a fun a => frc x.b fun b => frc x.m fun m => frc x.q fun q => K ⟨a, b, m, q⟩
theorem fcF_eq (x : FR) (K : FR → Option A) : fcF x K = K x := rfl

/-- the register at the scale `q`: fewer digits with rounding, or more digits exactly -/
def toF (q : ℕ) (x : FR) (K : FR → Option A) : Option A :=
  bsel (Nat.ble q x.q) (bsel (Nat.beq q x.q) (K x) (dnF x (Nat.sub x.q q) K))
    (frc (Nat.sub q x.q) fun e => onlyIf (Nat.ble e (nat_lit 31)) (frc (Nat.shiftLeft x.m e) fun m => onlyIf (Nat.beq (Nat.land m WM) (nat_lit 0))
      (frc (Nat.land (Nat.shiftLeft x.a e) N1) fun a => frc (Nat.land (Nat.shiftLeft x.b e) N1) fun b => K ⟨a, b, m, q⟩)))

theorem toF_ok {q : ℕ} {x : FR} {K : FR → Option A} {r : A} (h : toF q x K = some r) : ∃ z : FR, K z = some r ∧ z.q = q ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ f : P → ℂ, HolF μ x f → HolF μ z f := by
  unfold toF at h
  cases c1 : Nat.ble q x.q with
  | true =>
    rw [c1, bsel_t] at h
    have hle : q ≤ x.q := Nat.le_of_ble_eq_true c1
    cases c : Nat.beq q x.q with
    | true => rw [c, bsel_t] at h; exact ⟨x, h, (Nat.eq_of_beq_eq_true c).symm, fun μ _ f hf => hf⟩
    | false =>
      rw [c, bsel_f] at h
      obtain ⟨z, hz, hq, hd, H⟩ := dnF_ok h
      have e : Nat.sub x.q q = x.q - q := rfl
      exact ⟨z, hz, by rw [hq, e]; omega, H⟩
  | false =>
    rw [c1, bsel_f, frc_eq] at h
    have hlt : ¬ q ≤ x.q := fun h' => by rw [Nat.ble_eq_true_of_le h'] at c1; exact Bool.noConfusion c1
    obtain ⟨e, he⟩ : ∃ e, e = Nat.sub q x.q := ⟨_, rfl⟩
    rw [← he] at h
    have he' : x.q + e = q := by have : Nat.sub q x.q = q - x.q := rfl; rw [he, this]; omega
    obtain ⟨c2, h⟩ := onlyIf_ok h
    rw [frc_eq] at h
    obtain ⟨c3, h⟩ := onlyIf_ok h
    rw [frc_eq, frc_eq] at h
    refine ⟨_, h, rfl, fun μ hμ f hf p => ⟨?_, Nat.eq_of_beq_eq_true c3⟩⟩
    have h1 := up_ok (e := e) (hf p).1 (by norm_num) (hf p).2 (Nat.le_of_ble_eq_true c2)
    rw [show Nat.add x.q e = q from he'] at h1
    exact h1

/-- a rough value: two numbers with offset `2 ^ 16` in units `2 ^ -10`, and the error in the same units -/
def rghF (x : FR) (K : ℕ → ℕ → ℕ → Option A) : Option A :=
  onlyIf (Nat.ble (nat_lit 10) x.q) (onlyIf (Nat.ble x.q (nat_lit 49)) (frc (Nat.sub x.q (nat_lit 10)) fun s => frc (Nat.shiftRight (cz x.a) s) fun u => frc (Nat.shiftRight (cz x.b) s) fun v =>
    frc (Nat.shiftLeft 1 (Nat.sub (nat_lit 39) s)) fun o => onlyIf (Nat.ble o (Nat.add u (nat_lit 65536))) (onlyIf (Nat.ble o (Nat.add v (nat_lit 65536)))
      (frc (Nat.sub (Nat.add u (nat_lit 65536)) o) fun k1 => frc (Nat.sub (Nat.add v (nat_lit 65536)) o) fun k2 => frc (Nat.add (Nat.shiftRight (oth 80 X1 x.m) s) (nat_lit 3)) fun d => K k1 k2 d))))

theorem hz0 : ∀ s < y.L, y.K s = true → y.cl s = 0 → s = 0 := by
  have h : allN 130 (fun s => imp (tK KT s) (imp (Nat.beq (tC CT s) 0) (Nat.beq s 0))) = true := by decide +kernel
  intro s hs hK hc
  have := allN_spec h s hs
  beta_reduce at this
  have hK' : tK KT s = true := hK
  have hc' : tC CT s = 0 := hc
  rw [hK', hc'] at this
  exact Nat.eq_of_beq_eq_true this

theorem rghF_ok {x : FR} {K : ℕ → ℕ → ℕ → Option A} {r : A} (h : rghF x K = some r) : ∃ k1 k2 d : ℕ, K k1 k2 d = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ f : P → ℂ, HolF μ x f →
      ∀ p, ‖f p * 2 ^ 10 - ((((k1 : ℤ) - 65536 : ℤ) : ℂ) + (((k2 : ℤ) - 65536 : ℤ) : ℂ) * Complex.I)‖ ≤ d := by
  unfold rghF at h
  obtain ⟨c1, h⟩ := onlyIf_ok h
  obtain ⟨c2, h⟩ := onlyIf_ok h
  have q1 : 10 ≤ x.q := Nat.le_of_ble_eq_true c1
  have q2 : x.q ≤ 49 := Nat.le_of_ble_eq_true c2
  obtain ⟨s, hs⟩ : ∃ s, s = Nat.sub x.q (nat_lit 10) := ⟨_, rfl⟩
  have hs' : x.q = s + 10 := by have : Nat.sub x.q 10 = x.q - 10 := rfl; rw [hs, this]; omega
  rw [← hs, frc_eq] at h
  obtain ⟨u, hu⟩ : ∃ u, u = Nat.shiftRight (cz x.a) s := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = Nat.shiftRight (cz x.b) s := ⟨_, rfl⟩
  obtain ⟨o, ho⟩ : ∃ o, o = Nat.shiftLeft 1 (Nat.sub (nat_lit 39) s) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = Nat.add (Nat.shiftRight (oth 80 X1 x.m) s) (nat_lit 3) := ⟨_, rfl⟩
  rw [← hu, ← hv, ← ho, ← hd, frc_eq, frc_eq, frc_eq] at h
  obtain ⟨c3, h⟩ := onlyIf_ok h
  obtain ⟨c4, h⟩ := onlyIf_ok h
  rw [frc_eq, frc_eq, frc_eq] at h
  have o1 : o ≤ u + 65536 := Nat.le_of_ble_eq_true c3
  have o2 : o ≤ v + 65536 := Nat.le_of_ble_eq_true c4
  refine ⟨_, _, d, h, fun μ hμ f hf p => ?_⟩
  obtain ⟨X, Y, e1, e2, e3⟩ := Rg.con0 (hμ p) lc.hWM lc.hk (by decide) (by decide) (hf p).1 (juW (by norm_num)) (hf p).2 (by decide +kernel) hz0 rfl
  have ho' : o = 2 ^ (39 - s) := by rw [ho, Nat.shiftLeft_eq', Nat.shiftLeft_eq, one_mul]; rfl
  have h2s : (2 : ℤ) ^ 39 = 2 ^ (39 - s) * 2 ^ s := by rw [← pow_add]; congr 1; omega
  -- the floors
  have fl {c w : ℕ} {Z : ℤ} (e : (c : ℤ) = 2 ^ 39 + Z) (hw : w = Nat.shiftRight c s) (ow : o ≤ w + 65536) :
      ∃ ε : ℝ, 0 ≤ ε ∧ ε < 1 ∧ ((((Nat.sub (Nat.add w 65536) o : ℕ) : ℤ) - 65536 : ℤ) : ℝ) = (Z : ℝ) / 2 ^ s - ε := by
    have hw' : w = c / 2 ^ s := by rw [hw, Nat.shiftRight_eq', Nat.shiftRight_eq_div_pow]
    have e4 : ((Nat.sub (Nat.add w 65536) o : ℕ) : ℤ) = w + 65536 - o := by
      have : Nat.sub (Nat.add w 65536) o = w + 65536 - o := rfl
      rw [this, Nat.cast_sub ow]; push_cast; ring
    have m1 := Nat.div_add_mod c (2 ^ s)
    have m2 := Nat.mod_lt c (Nat.two_pow_pos s)
    rw [← hw'] at m1
    obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = c % 2 ^ s := ⟨_, rfl⟩
    rw [← hρ] at m1 m2
    refine ⟨(ρ : ℝ) / 2 ^ s, by positivity, ?_, ?_⟩
    · rw [div_lt_one (by positivity)]; exact_mod_cast m2
    · rw [e4, ho']
      have m3 : (2 : ℝ) ^ s * (w : ℝ) + (ρ : ℝ) = c := by exact_mod_cast m1
      have m4 : (c : ℝ) = 2 ^ 39 + Z := by exact_mod_cast e
      have m5 : (2 : ℝ) ^ 39 = 2 ^ (39 - s) * 2 ^ s := by exact_mod_cast h2s
      have m6 : (2 : ℝ) ^ s ≠ 0 := by positivity
      have m7 : (Z : ℝ) / 2 ^ s - (ρ : ℝ) / 2 ^ s = (w : ℝ) - 2 ^ (39 - s) := by
        rw [← sub_div, div_eq_iff m6]
        linarith
      rw [m7]
      push_cast
      ring
  obtain ⟨ε1, a1, a2, a3⟩ := fl e1 hu o1
  obtain ⟨ε2, b1, b2, b3⟩ := fl e2 hv o2
  have hd' : ((oth 80 X1 x.m : ℕ) : ℝ) / 2 ^ s + 2 ≤ d := by
    have := shr_ge (oth 80 X1 x.m) s
    rw [hd]
    have e5 : ((Nat.add (Nat.shiftRight (oth 80 X1 x.m) s) 3 : ℕ) : ℝ) = ((Nat.add (Nat.shiftRight (oth 80 X1 x.m) s) 1 : ℕ) : ℝ) + 2 := by
      show ((Nat.shiftRight (oth 80 X1 x.m) s + 3 : ℕ) : ℝ) = ((Nat.shiftRight (oth 80 X1 x.m) s + 1 : ℕ) : ℝ) + 2
      push_cast; ring
    rw [e5]; linarith
  refine le_trans ?_ hd'
  have h2 : (2 : ℂ) ^ s ≠ 0 := pow_ne_zero _ two_ne_zero
  have e6 : f p * 2 ^ 10 - ((((Nat.sub (Nat.add u 65536) o : ℕ) : ℤ) - 65536 : ℤ) + (((Nat.sub (Nat.add v 65536) o : ℕ) : ℤ) - 65536 : ℤ) * Complex.I : ℂ) =
      (f p * 2 ^ x.q - ((X : ℂ) + (Y : ℂ) * Complex.I)) / 2 ^ s + ((ε1 : ℂ) + (ε2 : ℂ) * Complex.I) := by
    have a3' : ((((Nat.sub (Nat.add u 65536) o : ℕ) : ℤ) - 65536 : ℤ) : ℂ) = (X : ℂ) / 2 ^ s - ε1 := by exact_mod_cast congrArg (fun z : ℝ => (z : ℂ)) a3
    have b3' : ((((Nat.sub (Nat.add v 65536) o : ℕ) : ℤ) - 65536 : ℤ) : ℂ) = (Y : ℂ) / 2 ^ s - ε2 := by exact_mod_cast congrArg (fun z : ℝ => (z : ℂ)) b3
    rw [a3', b3', hs', pow_add]
    field_simp; ring
  rw [e6]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div, norm_pow, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right e3 (by positivity)
  · refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg a1, Real.norm_of_nonneg b1]
    linarith

end Prg

end K40W.Flt
