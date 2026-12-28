import KES1
import KPRel
import KR

set_option autoImplicit false

/-!
# KES2.lean: soundness of the real models, part 2: roots, square root interval, all operations together

`Rl z X x`: if all guards of `X` passed, then `X` holds `x` at `z`. `numRM_rl`: the operations `numRM` follow `numR` in this relation.
-/

namespace KS

open PTM PT Finset

variable {z : Fin 3 → ℝ}

/-- `X` holds `x` at `z` if its guards passed -/
def Rl (z : Fin 3 → ℝ) (X : RM) (x : ℝ) : Prop := X.ok = true → Hd z X x

theorem and_t {a b : Bool} (h : (and a b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all

theorem Rl.add {A B : RM} {x y : ℝ} (ha : Rl z A x) (hb : Rl z B y) : Rl z (RM.add A B) (x + y) := fun h =>
  (ha (and_t h).1).add (hb (and_t h).2)
theorem Rl.sub {A B : RM} {x y : ℝ} (ha : Rl z A x) (hb : Rl z B y) : Rl z (RM.sub A B) (x - y) := fun h =>
  (ha (and_t h).1).sub (hb (and_t h).2)
theorem Rl.neg {A : RM} {x : ℝ} (ha : Rl z A x) : Rl z (RM.neg A) (-x) := fun h => (ha h).neg
theorem Rl.smul {A : RM} {x : ℝ} (n : ℤ) (ha : Rl z A x) : Rl z (RM.smul n A) ((n : ℝ) * x) := fun h => (ha h).smul n
theorem Rl.mul (hz : ∀ i, |z i| ≤ 1) {A B : RM} {x y : ℝ} (ha : Rl z A x) (hb : Rl z B y) : Rl z (RM.mul A B) (x * y) := fun h =>
  have h' : (and (and A.ok B.ok) (Nat.blt (Nat.mul (Nat.succ A.L) (Nat.succ B.L)) LY.HALF)) = true := h
  (ha (and_t (and_t h').1).1).mul hz (hb (and_t (and_t h').1).2) h
theorem Rl.nrm {A : RM} {x : ℝ} (ha : Rl z A x) : Rl z (RM.nrm A) x := fun h =>
  have h' : (and A.ok (Nat.blt A.L LY.HALF)) = true := h
  (ha (and_t h').1).nrm h
theorem Rl.num (n : ℤ) (k : ℕ) : Rl z (RM.num n k) ((n : ℝ) / 2 ^ k) := fun h => Hd.num n k h
theorem Rl.cst (c : ℤ) : Rl z (RM.cst c) ((c : ℝ) / 2 ^ 40) := fun _ => Hd.cst z c
theorem Rl.one : Rl z RM.one 1 := fun _ => Hd.one z

/-! ## Approximations: models without a claim -/

/-- a model of some number, without remainder -/
def Ap (z : Fin 3 → ℝ) (X : RM) : Prop := X.e = 0 ∧ (X.ok = true → ∃ x, Hd z X x)

theorem Ap.cst (c : ℤ) : Ap z (RM.cst c) := ⟨rfl, fun _ => ⟨_, Hd.cst z c⟩⟩

theorem Ap.co (s : ℕ) (sg : Bool) (nu de : ℕ) : Ap z (RM.co s sg nu de) := by
  cases sg
  · exact Ap.cst _
  · exact Ap.cst _

theorem Ap.hor (hz : ∀ i, |z i| ≤ 1) {g y c : RM} (hg : g.ok = true → ∃ x, Hd z g x) (hy : Ap z y) (hc : Ap z c) : Ap z (RM.hor g y c) := by
  refine ⟨?_, fun h => ?_⟩
  · show Nat.add 0 c.e = 0
    rw [hc.1]
  · have h1 : (RM.mul y g).ok = true := (and_t h).1
    have h2 : c.ok = true := (and_t h).2
    have h3 : (and (and y.ok g.ok) (Nat.blt (Nat.mul (Nat.succ y.L) (Nat.succ g.L)) LY.HALF)) = true := h1
    obtain ⟨u, hu⟩ := hy.2 (and_t (and_t h3).1).1
    obtain ⟨v, hv⟩ := hg (and_t (and_t h3).1).2
    obtain ⟨w, hw⟩ := (hu.mul hz hv h1).drop
    obtain ⟨t, ht⟩ := hc.2 h2
    exact ⟨w + t, hw.add ht⟩

theorem Ap.ser (hz : ∀ i, |z i| ≤ 1) (k s : ℕ) (sg : Bool) {g : RM} (hg : g.ok = true → ∃ x, Hd z g x) : Ap z (RM.ser k s sg g) := by
  unfold RM.ser
  cases Nat.beq k 1
  · cases Nat.beq k 2
    · exact Ap.hor hz hg (Ap.hor hz hg (Ap.hor hz hg (Ap.hor hz hg (Ap.co _ _ _ _) (Ap.co _ _ _ _)) (Ap.co _ _ _ _)) (Ap.co _ _ _ _)) (Ap.co _ _ _ _)
    · exact Ap.hor hz hg (Ap.hor hz hg (Ap.hor hz hg (Ap.hor hz hg (Ap.co _ _ _ _) (Ap.co _ _ _ _)) (Ap.co _ _ _ _)) (Ap.co _ _ _ _)) (Ap.co _ _ _ _)
  · exact Ap.hor hz hg (Ap.hor hz hg (Ap.hor hz hg (Ap.hor hz hg (Ap.co _ _ _ _) (Ap.co _ _ _ _)) (Ap.co _ _ _ _)) (Ap.co _ _ _ _)) (Ap.co _ _ _ _)

theorem Ap.app (hz : ∀ i, |z i| ≤ 1) (k : ℕ) {f : RM} (hf : f.ok = true → ∃ x, Hd z f x) (x : ℤ) : Ap z (RM.app k f x) := by
  unfold RM.app
  refine Ap.ser hz _ _ _ (fun h => ?_)
  have h' : (and (RM.sub (RM.drop (RM.mul (RM.cst (cond (ile 0 x) (Int.ofNat (Nat.div (Nat.shiftLeft 1 80) (natAbsI x)))
    (ineg (Int.ofNat (Nat.div (Nat.shiftLeft 1 80) (natAbsI x)))))) f)) RM.one).ok
    (Nat.blt (RM.sub (RM.drop (RM.mul (RM.cst (cond (ile 0 x) (Int.ofNat (Nat.div (Nat.shiftLeft 1 80) (natAbsI x)))
    (ineg (Int.ofNat (Nat.div (Nat.shiftLeft 1 80) (natAbsI x)))))) f)) RM.one).L LY.HALF)) = true := h
  have h1 := (and_t (and_t h').1).1
  have h2 : (RM.mul (RM.cst (cond (ile 0 x) (Int.ofNat (Nat.div (Nat.shiftLeft 1 80) (natAbsI x)))
    (ineg (Int.ofNat (Nat.div (Nat.shiftLeft 1 80) (natAbsI x)))))) f).ok = true := h1
  have h3 : (and (and true f.ok) (Nat.blt _ LY.HALF)) = true := h2
  obtain ⟨u, hu⟩ := hf (and_t (and_t h3).1).2
  obtain ⟨w, hw⟩ := ((Hd.cst z _).mul hz hu h2).drop
  exact ⟨_, (hw.sub (Hd.one z)).nrm h⟩

/-! ## Roots -/

/-- the order of a root -/
def ord (k : ℕ) : ℕ := if k = 1 then 1 else if k = 2 then 2 else 3

theorem beq_iff (k n : ℕ) : Nat.beq k n = decide (k = n) := by
  by_cases h : k = n
  · subst h; simp
  · have : Nat.beq k n = false := by
      cases hb : Nat.beq k n
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hb) h
    simp [h, this]

theorem Rl.pk (hz : ∀ i, |z i| ≤ 1) (k : ℕ) {y f : RM} {v x : ℝ} (hy : Rl z y v) (hf : Rl z f x) : Rl z (RM.pk k y f) (v ^ ord k * x) := by
  unfold RM.pk ord
  rw [beq_iff, beq_iff]
  by_cases h1 : k = 1
  · simp only [h1, decide_true, cond_true, if_true, pow_one]
    exact hy.mul hz hf
  · by_cases h2 : k = 2
    · simp only [h1, h2, decide_true, decide_false, cond_true, cond_false, if_true, if_false, OfNat.ofNat_ne_one, pow_two]
      exact (hy.mul hz hy).mul hz hf
    · simp only [h1, h2, decide_false, cond_false, if_false]
      have : v ^ 3 * x = v * v * v * x := by ring
      rw [this]
      exact ((hy.mul hz hy).mul hz hy).mul hz hf

/-- a root of a number near 1 is near 1 -/
theorem inv_near {w s σ : ℝ} (hσ : σ < 1) (hs0 : 0 < s) (h1 : w ≤ 1 → w ≤ s ∧ s ≤ 1) (h2 : 1 ≤ w → 1 ≤ s ∧ s ≤ w) (hw : |1 - w| ≤ σ) :
    |s⁻¹ - 1| ≤ σ / (1 - σ) := by
  have h3 := abs_le.mp hw
  have h4 : 0 < 1 - σ := by linarith
  have h5 : 1 - σ ≤ s ∧ s ≤ 1 + σ := by
    rcases le_total w 1 with h | h
    · obtain ⟨h6, h7⟩ := h1 h; constructor <;> linarith
    · obtain ⟨h6, h7⟩ := h2 h; constructor <;> linarith
  have h0 : 0 ≤ σ := (abs_nonneg _).trans hw
  have e : s⁻¹ - 1 = (1 - s) / s := by field_simp
  rw [e, abs_div, abs_of_pos hs0, div_le_div_iff₀ hs0 h4]
  have h6 : |1 - s| ≤ σ := abs_le.mpr ⟨by linarith, by linarith⟩
  calc |1 - s| * (1 - σ) ≤ σ * (1 - σ) := mul_le_mul_of_nonneg_right h6 h4.le
    _ ≤ σ * s := mul_le_mul_of_nonneg_left h5.1 h0

theorem rroot_near {k : ℕ} {v x σ : ℝ} (hv : k = 1 ∨ 0 < v) (hσ : σ < 1) (h : |1 - v ^ ord k * x| ≤ σ) :
    |rroot k x - v| ≤ |v| * (σ / (1 - σ)) := by
  have hw : 0 < v ^ ord k * x := by have := abs_le.mp h; linarith
  unfold ord at h hw
  unfold rroot
  by_cases h1 : k = 1
  · simp only [h1, if_true, pow_one] at h hw ⊢
    have hv0 : v ≠ 0 := by rintro rfl; simp at hw
    have hx0 : x ≠ 0 := by rintro rfl; simp at hw
    have h3 := inv_near hσ hw (fun h => ⟨le_refl _, h⟩) (fun h => ⟨h, le_refl _⟩) h
    have e : x⁻¹ - v = v * ((v * x)⁻¹ - 1) := by field_simp
    rw [e, abs_mul]
    exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
  · have hv0 : 0 < v := hv.resolve_left h1
    by_cases h2 : k = 2
    · simp only [h2, OfNat.ofNat_ne_one, if_true, if_false] at h hw ⊢
      have hx : 0 < x := (mul_pos_iff_of_pos_left (by positivity)).mp hw
      have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
      have e1 : Real.sqrt (v ^ 2 * x) = v * Real.sqrt x := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hv0.le]
      have h3 := inv_near hσ (Real.sqrt_pos.mpr hw) (fun h => ?_) (fun h => ?_) h
      · rw [e1] at h3
        have e : (Real.sqrt x)⁻¹ - v = v * ((v * Real.sqrt x)⁻¹ - 1) := by field_simp
        rw [e, abs_mul]
        exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      · constructor
        · exact Real.le_sqrt_of_sq_le (by nlinarith)
        · exact Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa using h⟩
      · constructor
        · rw [Real.one_le_sqrt]; exact h
        · rw [Real.sqrt_le_left hw.le]; nlinarith
    · simp only [h1, h2, if_false] at h hw ⊢
      have hx : 0 < x := (mul_pos_iff_of_pos_left (by positivity)).mp hw
      have hs : 0 < x ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hx _
      have e1 : (v ^ 3 * x) ^ (1 / 3 : ℝ) = v * x ^ (1 / 3 : ℝ) := by
        rw [Real.mul_rpow (by positivity) hx.le, ← Real.rpow_natCast v 3, ← Real.rpow_mul hv0.le]
        norm_num
      have h3 := inv_near hσ (Real.rpow_pos_of_pos hw (1 / 3 : ℝ)) (fun h => ?_) (fun h => ?_) h
      · rw [e1] at h3
        have e : (x ^ (1 / 3 : ℝ))⁻¹ - v = v * ((v * x ^ (1 / 3 : ℝ))⁻¹ - 1) := by field_simp
        rw [e, abs_mul]
        exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      · constructor
        · have := Real.rpow_le_rpow_of_exponent_ge hw h (by norm_num : (1 / 3 : ℝ) ≤ 1)
          rwa [Real.rpow_one] at this
        · exact Real.rpow_le_one hw.le h (by norm_num)
      · constructor
        · exact Real.one_le_rpow h (by norm_num)
        · have := Real.rpow_le_rpow_of_exponent_le h (by norm_num : (1 / 3 : ℝ) ≤ 1)
          rwa [Real.rpow_one] at this

theorem or_t {a b : Bool} (h : (or a b) = true) : a = true ∨ b = true := by
  cases a <;> cases b <;> simp_all

/-- the certificate of a root -/
theorem rt1_sound (hz : ∀ i, |z i| ≤ 1) (k : ℕ) {y f : RM} {x : ℝ} (hy : Ap z y) (hf : Rl z f x) (h : (RM.rt1 k y f).ok = true) :
    Hd z (RM.rt1 k y f) (rroot k x) ∧ (k ≠ 1 → 0 < x) := by
  obtain ⟨r, hr⟩ : ∃ r, r = RM.nrm (RM.sub RM.one (RM.pk k y f)) := ⟨_, rfl⟩
  have h0 : RM.rt1 k y f = RM.fin k y r := by rw [hr]; rfl
  rw [h0] at h ⊢
  have h1 : (and (and r.ok (Nat.blt (Nat.add r.L r.e) LY.ONE)) (or (Nat.beq k 1) (RM.pos y))) = true := h
  have hrok := (and_t (and_t h1).1).1
  have hsg : r.L + r.e < LY.ONE := by simpa using (and_t (and_t h1).1).2
  have hk := or_t (and_t h1).2
  -- the approximation is a model
  have hsub : (RM.sub RM.one (RM.pk k y f)).ok = true := by
    have h2 : (RM.nrm (RM.sub RM.one (RM.pk k y f))).ok = true := hr ▸ hrok
    exact (and_t h2).1
  have hpk : (RM.pk k y f).ok = true := hsub
  have hyok : y.ok = true := by
    unfold RM.pk at hpk
    cases h5 : Nat.beq k 1 <;> rw [h5] at hpk
    · cases h6 : Nat.beq k 2 <;> rw [h6] at hpk
      · exact (and_t (and_t (and_t (and_t (and_t (and_t hpk).1).1).1).1).1).1
      · exact (and_t (and_t (and_t (and_t hpk).1).1).1).1
    · exact (and_t (and_t hpk).1).1
  obtain ⟨v, hv⟩ := hy.2 hyok
  have hvl : |v| ≤ (y.L : ℝ) / 2 ^ 40 := by
    have := hv.abs_le hz
    rw [hy.1] at this
    simpa using this
  have hrv : Hd z r (1 - v ^ ord k * x) := by
    rw [hr]
    exact (Rl.nrm (Rl.sub Rl.one (Rl.pk hz k (fun _ => hv) hf))) (hr ▸ hrok)
  have hb := hrv.abs_le hz
  rw [LY_ONE] at hsg
  set sg : ℕ := r.L + r.e with hsgd
  have hσ : ((sg : ℝ) / 2 ^ 40) < 1 := by
    rw [div_lt_one (by positivity)]
    exact_mod_cast hsg
  have hb' : |1 - v ^ ord k * x| ≤ (sg : ℝ) / 2 ^ 40 := by
    refine hb.trans (le_of_eq ?_)
    rw [hsgd]; push_cast; rfl
  have hvpos : k = 1 ∨ 0 < v := by
    rcases hk with h2 | h2
    · exact Or.inl (Nat.eq_of_beq_eq_true h2)
    · exact Or.inr (pos_sound hz (fun _ => hv) h2)
  have hn := rroot_near hvpos hσ hb'
  have hden : 0 < 2 ^ 40 - sg := by omega
  constructor
  · refine hv.widen rfl (le_refl _) ?_
    show |rroot k x - v| + (y.e : ℝ) / 2 ^ 40 ≤
      ((Nat.div (Nat.sub (Nat.add (Nat.mul y.L (Nat.add r.L r.e)) (Nat.sub LY.ONE (Nat.add r.L r.e))) 1) (Nat.sub LY.ONE (Nat.add r.L r.e)) : ℕ) : ℝ) / 2 ^ 40
    have hc := ceil_div_spec (y.L * sg) (2 ^ 40 - sg) hden
    have e : Nat.div (Nat.sub (Nat.add (Nat.mul y.L (Nat.add r.L r.e)) (Nat.sub LY.ONE (Nat.add r.L r.e))) 1) (Nat.sub LY.ONE (Nat.add r.L r.e)) =
        (y.L * sg + (2 ^ 40 - sg) - 1) / (2 ^ 40 - sg) := by rw [LY_ONE]; rfl
    rw [e, hy.1]
    set q := (y.L * sg + (2 ^ 40 - sg) - 1) / (2 ^ 40 - sg)
    have hc' : (y.L : ℝ) * sg ≤ ((2 : ℝ) ^ 40 - sg) * q := by
      have h7 : ((y.L * sg : ℕ) : ℝ) ≤ (((2 ^ 40 - sg) * q : ℕ) : ℝ) := by exact_mod_cast hc
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hsg.le] at h7
      push_cast at h7
      have e40 : (2 : ℝ) ^ 40 = 1099511627776 := by norm_num
      rw [e40]
      exact h7
    have hden' : (0 : ℝ) < 2 ^ 40 - sg := by
      have : (sg : ℝ) < 2 ^ 40 := by exact_mod_cast hsg
      linarith
    have e2 : (sg : ℝ) / 2 ^ 40 / (1 - (sg : ℝ) / 2 ^ 40) = sg / (2 ^ 40 - sg) := by
      field_simp
    rw [e2] at hn
    have h8 : (0 : ℝ) ≤ sg / (2 ^ 40 - sg) := div_nonneg (Nat.cast_nonneg _) hden'.le
    calc |rroot k x - v| + ((0 : ℕ) : ℝ) / 2 ^ 40 ≤ |v| * (sg / (2 ^ 40 - sg)) := by simpa using hn
      _ ≤ (y.L : ℝ) / 2 ^ 40 * (sg / (2 ^ 40 - sg)) := mul_le_mul_of_nonneg_right hvl h8
      _ = ((y.L : ℝ) * sg / (2 ^ 40 - sg)) / 2 ^ 40 := by ring
      _ ≤ (q : ℝ) / 2 ^ 40 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        rw [div_le_iff₀ hden']
        linarith
  · intro hk1
    have hv0 := hvpos.resolve_left hk1
    have hw : 0 < v ^ ord k * x := by have := abs_le.mp hb'; linarith
    exact (mul_pos_iff_of_pos_left (by positivity)).mp hw

theorem root_sound (hz : ∀ i, |z i| ≤ 1) (k : ℕ) {f : RM} {x : ℝ} (hf : Rl z f x) (h : (RM.root k f).ok = true) :
    Hd z (RM.root k f) (rroot k x) ∧ (k ≠ 1 → 0 < x) :=
  rt1_sound hz k (Ap.app hz k (fun ho => ⟨x, hf ho⟩) _) hf h

/-! ## The interval of a square root -/

theorem sqDn_le (n : ℕ) : RM.sqDn n * RM.sqDn n ≤ n := by
  have e : RM.sqDn n = min (RM.isq n) (n / RM.isq n) := by
    show cond (Nat.ble (RM.isq n) (Nat.div n (RM.isq n))) (RM.isq n) (Nat.div n (RM.isq n)) = _
    cases h : Nat.ble (RM.isq n) (Nat.div n (RM.isq n))
    · have : ¬ RM.isq n ≤ n / RM.isq n := Nat.not_le_of_not_ble_eq_true (by rw [show n / RM.isq n = Nat.div n (RM.isq n) from rfl, h]; exact Bool.false_ne_true)
      simp only [cond_false]
      rw [min_eq_right (by omega)]; rfl
    · have : RM.isq n ≤ n / RM.isq n := Nat.le_of_ble_eq_true h
      simp only [cond_true]
      rw [min_eq_left this]
  rw [e]
  calc min (RM.isq n) (n / RM.isq n) * min (RM.isq n) (n / RM.isq n) ≤ RM.isq n * (n / RM.isq n) :=
        Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)
    _ ≤ n := Nat.mul_div_le n _

theorem le_sqUp (n : ℕ) : n ≤ RM.sqUp n * RM.sqUp n := by
  have e : RM.sqUp n = if RM.isq n = 0 then n + 1 else max (RM.isq n) (n / RM.isq n + 1) := by
    show cond (Nat.beq (RM.isq n) 0) (Nat.succ n) (cond (Nat.ble (RM.isq n) (Nat.succ (Nat.div n (RM.isq n)))) (Nat.succ (Nat.div n (RM.isq n))) (RM.isq n)) = _
    rw [beq_iff]
    by_cases h0 : RM.isq n = 0
    · simp [h0]
    · simp only [h0, decide_false, cond_false, if_false]
      cases h : Nat.ble (RM.isq n) (Nat.succ (Nat.div n (RM.isq n)))
      · have : ¬ RM.isq n ≤ n / RM.isq n + 1 :=
          Nat.not_le_of_not_ble_eq_true (by rw [show n / RM.isq n + 1 = Nat.succ (Nat.div n (RM.isq n)) from rfl, h]; exact Bool.false_ne_true)
        simp only [cond_false]
        rw [max_eq_left (by omega)]
      · have : RM.isq n ≤ n / RM.isq n + 1 := Nat.le_of_ble_eq_true h
        simp only [cond_true]
        rw [max_eq_right this]; rfl
  rw [e]
  by_cases h0 : RM.isq n = 0
  · rw [if_pos h0]; nlinarith
  · rw [if_neg h0]
    have h1 : n < RM.isq n * (n / RM.isq n + 1) := Nat.lt_mul_div_succ n (Nat.pos_of_ne_zero h0)
    calc n ≤ RM.isq n * (n / RM.isq n + 1) := h1.le
      _ ≤ _ := Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)

theorem ival_sound {ml mh : ℕ} {b : Bool} {y : ℝ} (h1 : (ml : ℝ) ≤ y * 2 ^ 40) (h2 : y * 2 ^ 40 ≤ mh) : Hd z (RM.ival ml mh b) y := by
  have h3 : ml ≤ mh := by exact_mod_cast h1.trans h2
  have h := Hd.cst z (Int.ofNat ((mh + ml) / 2))
  refine h.widen rfl ?_ ?_
  · show natAbsI (Int.ofNat ((mh + ml) / 2)) ≤ (mh + ml) / 2
    rw [natAbsI_eq]; exact le_refl _
  · show |y - ((Int.ofNat ((mh + ml) / 2) : ℤ) : ℝ) / 2 ^ 40| + ((0 : ℕ) : ℝ) / 2 ^ 40 ≤ ((Nat.succ (Nat.div (Nat.sub mh ml) 2) : ℕ) : ℝ) / 2 ^ 40
    have e : Nat.succ (Nat.div (Nat.sub mh ml) 2) = (mh - ml) / 2 + 1 := rfl
    rw [e]
    set c := (mh + ml) / 2 with hc
    set d := (mh - ml) / 2 with hd
    have h4 : mh ≤ c + d + 1 := by omega
    have h5 : c ≤ ml + d := by omega
    have h4' : (mh : ℝ) ≤ c + d + 1 := by exact_mod_cast h4
    have h5' : (c : ℝ) ≤ ml + d := by exact_mod_cast h5
    have e2 : y - ((Int.ofNat c : ℤ) : ℝ) / 2 ^ 40 = (y * 2 ^ 40 - c) / 2 ^ 40 := by
      rw [Int.ofNat_eq_natCast, Int.cast_natCast]; field_simp
    rw [e2, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 40), Nat.cast_zero, zero_div, add_zero]
    apply div_le_div_of_nonneg_right _ (by positivity)
    push_cast
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem sqi_sound (hz : ∀ i, |z i| ≤ 1) {f : RM} {x : ℝ} (hf : Rl z f x) (h : (RM.sqi f).ok = true) : Hd z (RM.sqi f) (Real.sqrt x) := by
  have h' : (and f.ok (Nat.blt f.L LY.HALF)) = true := h
  have hn := (hf (and_t h').1).near hz (by simpa using (and_t h').2)
  set c0 := dig0 LY f.P with hc0
  have habs : |(c0 : ℝ)| = ((natAbsI c0 : ℕ) : ℝ) := by rw [natAbsI_eq, Nat.cast_natAbs, Int.cast_abs]
  -- the bound of `|f - c0|`
  have hle : (natAbsI c0 : ℝ) ≤ (f.L : ℝ) + f.e := by rw [← habs]; linarith [abs_nonneg (x * 2 ^ 40 - (c0 : ℝ))]
  have hdv : |x * 2 ^ 40 - (c0 : ℝ)| ≤ (((f.L - natAbsI c0) + f.e : ℕ) : ℝ) := by
    rw [habs] at hn
    push_cast
    have h1 : (f.L : ℝ) - natAbsI c0 ≤ ((f.L - natAbsI c0 : ℕ) : ℝ) := by
      rcases le_total (natAbsI c0) f.L with h2 | h2
      · rw [Nat.cast_sub h2]
      · rw [Nat.sub_eq_zero_of_le h2]
        have : (f.L : ℝ) ≤ natAbsI c0 := by exact_mod_cast h2
        push_cast; linarith
    linarith
  obtain ⟨dv, hdv0⟩ : ∃ dv : ℕ, dv = (f.L - natAbsI c0) + f.e := ⟨_, rfl⟩
  rw [← hdv0] at hdv
  have hdv' := abs_le.mp hdv
  show Hd z (RM.ival (RM.sqDn (Nat.shiftLeft (toN (isub c0 (Int.ofNat ((f.L - natAbsI c0) + f.e)))) 40))
    (RM.sqUp (Nat.shiftLeft (toN (iadd c0 (Int.ofNat ((f.L - natAbsI c0) + f.e)))) 40)) _) _
  rw [← hdv0, isub_eq, iadd_eq, toN_eq, toN_eq, Int.ofNat_eq_natCast]
  simp only [show ∀ n : ℕ, Nat.shiftLeft n 40 = n * 2 ^ 40 from fun n => Nat.shiftLeft_eq n 40]
  have hp : (0 : ℝ) < 2 ^ 40 := by positivity
  have hsq : Real.sqrt x * 2 ^ 40 = Real.sqrt ((x * 2 ^ 40) * 2 ^ 40) := by
    rw [mul_assoc, Real.sqrt_mul' _ (by positivity), Real.sqrt_mul_self hp.le]
  refine ival_sound ?_ ?_
  · rw [hsq]
    have h1 := sqDn_le ((c0 - (dv : ℤ)).toNat * 2 ^ 40)
    by_cases h3 : 0 ≤ c0 - (dv : ℤ)
    · apply Real.le_sqrt_of_sq_le
      have h2 : ((RM.sqDn ((c0 - (dv : ℤ)).toNat * 2 ^ 40) : ℕ) : ℝ) ^ 2 ≤ ((c0 - (dv : ℤ)).toNat : ℝ) * 2 ^ 40 := by
        rw [pow_two]; exact_mod_cast h1
      refine h2.trans ?_
      have h4 : (((c0 - (dv : ℤ)).toNat : ℤ) : ℝ) = (c0 : ℝ) - dv := by rw [Int.toNat_of_nonneg h3]; push_cast; ring
      rw [Int.cast_natCast] at h4
      rw [h4]
      exact mul_le_mul_of_nonneg_right (by linarith) hp.le
    · rw [Int.toNat_of_nonpos (by omega)] at h1 ⊢
      have h5 : RM.sqDn (0 * 2 ^ 40) = 0 := by
        rw [zero_mul] at h1 ⊢
        by_contra h6
        have h7 := Nat.mul_pos (Nat.pos_of_ne_zero h6) (Nat.pos_of_ne_zero h6)
        omega
      rw [h5, Nat.cast_zero]
      exact Real.sqrt_nonneg _
  · rw [hsq]
    have h4 : (c0 : ℝ) + dv ≤ ((c0 + (dv : ℤ)).toNat : ℝ) := by
      have := Int.self_le_toNat (c0 + (dv : ℤ))
      have h5 : ((c0 + (dv : ℤ) : ℤ) : ℝ) ≤ (((c0 + (dv : ℤ)).toNat : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at h5
      exact h5
    generalize (c0 + (dv : ℤ)).toNat = N at h4 ⊢
    have h1 := le_sqUp (N * 2 ^ 40)
    generalize RM.sqUp (N * 2 ^ 40) = U at h1 ⊢
    have h2 : (N : ℝ) * 2 ^ 40 ≤ (U : ℝ) ^ 2 := by
      have h6 : ((N * 2 ^ 40 : ℕ) : ℝ) ≤ ((U * U : ℕ) : ℝ) := Nat.cast_le.mpr h1
      push_cast at h6
      have e40 : (2 : ℝ) ^ 40 = 1099511627776 := by norm_num
      rw [pow_two, e40]
      exact h6
    refine Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, le_trans ?_ h2⟩
    exact mul_le_mul_of_nonneg_right (by linarith) hp.le

theorem sqrt_sound (hz : ∀ i, |z i| ≤ 1) {f : RM} {x : ℝ} (hf : Rl z f x) : Rl z (RM.sqrt f) (Real.sqrt x) := by
  intro h
  have h' : (cond (and (RM.pos f) (and (RM.mul f (RM.root 2 f)).ok (Nat.blt (RM.mul f (RM.root 2 f)).e (RM.sqi f).e)))
    (RM.mul f (RM.root 2 f)) (RM.sqi f)).ok = true := h
  show Hd z (cond (and (RM.pos f) (and (RM.mul f (RM.root 2 f)).ok (Nat.blt (RM.mul f (RM.root 2 f)).e (RM.sqi f).e)))
    (RM.mul f (RM.root 2 f)) (RM.sqi f)) (Real.sqrt x)
  cases hc : (and (RM.pos f) (and (RM.mul f (RM.root 2 f)).ok (Nat.blt (RM.mul f (RM.root 2 f)).e (RM.sqi f).e)))
  · rw [hc] at h'
    exact sqi_sound hz hf h'
  · have h1 := and_t hc
    have h2 := (and_t h1.2).1
    have hx := pos_sound hz hf h1.1
    have h3 : (and (and f.ok (RM.root 2 f).ok) (Nat.blt (Nat.mul (Nat.succ f.L) (Nat.succ (RM.root 2 f).L)) LY.HALF)) = true := h2
    have h4 := (hf (and_t (and_t h3).1).1).mul hz (root_sound hz 2 hf (and_t (and_t h3).1).2).1 h2
    refine h4.congr ?_
    have hs := Real.sqrt_pos.mpr hx
    have e : rroot 2 x = (Real.sqrt x)⁻¹ := by simp [rroot]
    rw [e, ← div_eq_mul_inv, div_eq_iff hs.ne', Real.mul_self_sqrt hx.le]

/-! ## All operations together -/

/-- a passed test is a true statement -/
def Tr (b : Bool) (p : Prop) : Prop := b = true → p

theorem numRM_rl (hz : ∀ i, |z i| ≤ 1) : Num.Rl numRM numR (Rl z) Tr where
  num n k := Rl.num n k
  add h1 h2 := h1.add h2
  sub h1 h2 := h1.sub h2
  neg h := h.neg
  smul n _ _ h := h.smul n
  mul h1 h2 := h1.mul hz h2
  nrm h := h.nrm
  root k _ _ h := fun ho => (root_sound hz k h ho).1
  sqrt h := sqrt_sound hz h
  pos h := fun hb => pos_sound hz h hb
  ng h := fun hb => ng_sound hz h hb
  bor h1 h2 := fun hb => (or_t hb).imp h1 h2
  band h1 h2 := fun hb => ⟨h1 (and_t hb).1, h2 (and_t hb).2⟩

end KS
