import K40W.WideV2

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
set_option linter.unusedVariables false

/-!
# `K40W.WideV3` (k40Leaf1, 2026-12-23): a square of one chart is dead because its image in another chart lies in a dead hull

* `inH`, `inB`: the number of a register lies in the hull round `± 1`, near a rough value; **`inH_ok`**, **`inB_ok`**;
* `kdA`, `kdB`, `kdC`: the charts `(q, j, p)`, `(j, q, p)`, `(p, j, q)` for the chart `(p, q, j)`; **`cubAt_A`** (`u' = v / u`, `v' = 1 / u`), **`cubAt_B`** (`u' = u / v`, `v' = 1 / v`), **`cubAt_C`** (`u' = v`, `v' = u`);
* `Hul`: a case (chart, rough value of `v'`) with a hull; `HulOk`: no datum there; **`hulOk_of`**: from the four trees;
* `mapT`: the test of a source square; **`mapT_ok`**.
-/

namespace K40W

open K40F K40COV PT PT.L35 K40W.Flt Finset

/-! ## 1. tests on a register -/

/-- the number lies in the square round `± 1` with the half side `1 / 2 ^ m` -/
def inH (g : Bool) (m : ℕ) (W : FR) : Bool :=
  frc (oth (nat_lit 80) X1 W.m) fun o => frc (Nat.shiftLeft (nat_lit 1) W.q) fun e =>
    Nat.ble (Nat.shiftLeft (Nat.add (bif g then adf (Nat.add (cz W.a) e) OF else adf (cz W.a) (Nat.add OF e)) o) m) e && Nat.ble (Nat.shiftLeft (Nat.add (adf (cz W.b) OF) o) m) e

/-- the constant digits of a register -/
theorem con_of {P : Type} {μ : P → ℕ → ℂ} (hμ : ∀ p, Mo L35.y (μ p)) {W : FR} {f : P → ℂ} (hf : HolF μ W f) (p : P) :
    ∃ X Y : ℤ, ((cz W.a : ℕ) : ℤ) = OF + X ∧ ((cz W.b : ℕ) : ℤ) = OF + Y ∧ |(f p).re * 2 ^ W.q - X| ≤ (oth 80 X1 W.m : ℕ) ∧ |(f p).im * 2 ^ W.q - Y| ≤ (oth 80 X1 W.m : ℕ) ∧
      ‖f p * 2 ^ W.q - ((X : ℂ) + (Y : ℂ) * Complex.I)‖ ≤ (oth 80 X1 W.m : ℕ) := by
  obtain ⟨X, Y, e1, e2, e3⟩ := Rg.con0 (hμ p) lc.hWM lc.hk (by decide) (by decide) (hf p).1 (juW (by norm_num)) (hf p).2 (by decide +kernel) hz0 rfl
  have eX1 : 2 ^ L35.y.W - 1 = X1 := by decide +kernel
  have eo : oth L35.y.W X1 W.m = oth 80 X1 W.m := rfl
  rw [eX1, eo] at e3
  have ep : (2 : ℂ) ^ W.q = ((2 ^ W.q : ℝ) : ℂ) := by push_cast; rfl
  have r1 := (Complex.abs_re_le_norm _).trans e3
  have r2 := (Complex.abs_im_le_norm _).trans e3
  refine ⟨X, Y, by rw [e1]; rfl, by rw [e2]; rfl, ?_, ?_, e3⟩
  · rw [ep, Complex.sub_re, Complex.re_mul_ofReal] at r1; simpa using r1
  · rw [ep, Complex.sub_im, Complex.im_mul_ofReal] at r2; simpa using r2

theorem inH_ok {g : Bool} {m : ℕ} {W : FR} (h : inH g m W = true) {P : Type} {μ : P → ℕ → ℂ} (hμ : ∀ p, Mo L35.y (μ p)) {f : P → ℂ} (hf : HolF μ W f) (p : P) : InHul g m (f p) := by
  obtain ⟨X, Y, e1, e2, r1, r2, -⟩ := con_of hμ hf p
  unfold inH at h
  rw [frc_eq, frc_eq, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have h1 := Nat.le_of_ble_eq_true h1
  have h2 := Nat.le_of_ble_eq_true h2
  have sh (a : ℕ) : Nat.shiftLeft a m = a * 2 ^ m := by rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq]
  rw [sh] at h1 h2
  obtain ⟨e, he⟩ : ∃ e, e = Nat.shiftLeft (nat_lit 1) W.q := ⟨_, rfl⟩
  have he' : e = 2 ^ W.q := by rw [he, Nat.shiftLeft_eq', Nat.shiftLeft_eq]; exact Nat.one_mul _
  have ee : (2 : ℝ) ^ W.q = e := by rw [he']; push_cast; rfl
  obtain ⟨o, ho⟩ : ∃ o, o = oth (nat_lit 80) X1 W.m := ⟨_, rfl⟩
  have r1' : |(f p).re * e - X| ≤ o := by rw [ho, ← ee]; exact r1
  have r2' : |(f p).im * e - Y| ≤ o := by rw [ho, ← ee]; exact r2
  rw [← he, ← ho] at h1 h2
  have q0 : (0 : ℝ) < e := by rw [← ee]; positivity
  clear r1 r2 he he' ho ee sh
  have m0 : (0 : ℝ) < 2 ^ m := by positivity
  have fin (R a : ℝ) (Z : ℤ) (A : ℕ) (hA : (A : ℝ) = |(Z : ℝ) - a * e|) (hR : |R * e - Z| ≤ o) (hh : (A + o) * 2 ^ m ≤ e) : |R - a| * 2 ^ m ≤ 1 := by
    have h3 : ((A : ℝ) + o) * 2 ^ m ≤ e := by exact_mod_cast hh
    have k : |R - a| * e ≤ A + o := by
      have e' : (R - a) * e = (Z - a * e) + (R * e - Z) := by ring
      calc |R - a| * e = |(R - a) * e| := by rw [abs_mul, abs_of_pos q0]
        _ ≤ |Z - a * e| + |R * e - Z| := by rw [e']; exact abs_add_le _ _
        _ ≤ A + o := by rw [hA]; linarith
    have k2 : |R - a| * e * 2 ^ m ≤ e := (mul_le_mul_of_nonneg_right k m0.le).trans h3
    have k3 : (|R - a| * 2 ^ m) * e ≤ 1 * e := by linarith
    exact le_of_mul_le_mul_right k3 q0
  have hY : adf (cz W.b) OF = Y.natAbs := adf_eq e2
  rw [hY] at h2
  refine ⟨?_, ?_⟩
  · cases g with
    | false =>
      rw [Bool.cond_false] at h1 ⊢
      have hX : adf (cz W.a) (Nat.add OF e) = (X - e).natAbs := adf_eq (by
        have : ((Nat.add OF e : ℕ) : ℤ) = OF + e := Nat.cast_add OF e
        rw [this, e1]; ring)
      rw [hX] at h1
      have h1' : ((X - e).natAbs + o) * 2 ^ m ≤ e := h1
      exact fin _ 1 X _ (by rw [Nat.cast_natAbs, Int.cast_abs]; push_cast; rw [one_mul]) r1' h1'
    | true =>
      rw [Bool.cond_true] at h1 ⊢
      have hX : adf (Nat.add (cz W.a) e) OF = (X + e).natAbs := adf_eq (by
        have : ((Nat.add (cz W.a) e : ℕ) : ℤ) = (cz W.a : ℕ) + e := Nat.cast_add (cz W.a) e
        rw [this, e1]; ring)
      rw [hX] at h1
      have h1' : ((X + e).natAbs + o) * 2 ^ m ≤ e := h1
      exact fin _ (-1) X _ (by rw [Nat.cast_natAbs, Int.cast_abs]; push_cast; congr 1; ring) r1' h1'
  · have := fin (f p).im 0 Y _ (by rw [Nat.cast_natAbs, Int.cast_abs, zero_mul, sub_zero]) r2' h2
    rwa [sub_zero] at this

/-- the number lies within half the modulus of the rough value `lcV l1 l2` -/
def inB (l1 l2 : ℕ) (W : FR) : Bool :=
  frc (oth (nat_lit 80) X1 W.m) fun o => frc (Nat.shiftLeft (nat_lit 1) W.q) fun e =>
    Nat.ble (Nat.mul (nat_lit 2) (Nat.add (Nat.add (adf (Nat.add (Nat.mul (cz W.a) (nat_lit 1024)) (Nat.mul (nat_lit 8192) e)) (Nat.add (Nat.mul l1 e) (Nat.mul OF (nat_lit 1024))))
      (adf (Nat.add (Nat.mul (cz W.b) (nat_lit 1024)) (Nat.mul (nat_lit 8192) e)) (Nat.add (Nat.mul l2 e) (Nat.mul OF (nat_lit 1024))))) (Nat.mul o (nat_lit 1024))))
      (Nat.mul (Nat.max (adf l1 (nat_lit 8192)) (adf l2 (nat_lit 8192))) e)

theorem inB_ok {l1 l2 : ℕ} {W : FR} (h : inB l1 l2 W = true) {P : Type} {μ : P → ℕ → ℂ} (hμ : ∀ p, Mo L35.y (μ p)) {f : P → ℂ} (hf : HolF μ W f) (p : P) : ‖f p - lcV l1 l2‖ ≤ ‖lcV l1 l2‖ / 2 := by
  obtain ⟨X, Y, e1, e2, -, -, r⟩ := con_of hμ hf p
  unfold inB at h
  rw [frc_eq, frc_eq] at h
  have h := Nat.le_of_ble_eq_true h
  obtain ⟨e, he⟩ : ∃ e, e = Nat.shiftLeft (nat_lit 1) W.q := ⟨_, rfl⟩
  have he' : e = 2 ^ W.q := by rw [he, Nat.shiftLeft_eq', Nat.shiftLeft_eq]; exact Nat.one_mul _
  have ee : (2 : ℂ) ^ W.q = e := by rw [he']; push_cast; rfl
  have ee' : (2 : ℝ) ^ W.q = e := by rw [he']; push_cast; rfl
  obtain ⟨o, ho⟩ : ∃ o, o = oth (nat_lit 80) X1 W.m := ⟨_, rfl⟩
  have r' : ‖f p * e - ((X : ℂ) + (Y : ℂ) * Complex.I)‖ ≤ o := by rw [ho, ← ee]; exact r
  rw [← he, ← ho] at h
  have q0 : (0 : ℝ) < e := by rw [← ee']; positivity
  clear r he he' ho ee ee'
  obtain ⟨b1, hb1⟩ : ∃ b1 : ℤ, b1 = (l1 : ℤ) - 8192 := ⟨_, rfl⟩
  obtain ⟨b2, hb2⟩ : ∃ b2 : ℤ, b2 = (l2 : ℤ) - 8192 := ⟨_, rfl⟩
  have a1 : adf l1 (nat_lit 8192) = b1.natAbs := adf_eq (by rw [hb1]; show (l1 : ℤ) = 8192 + ((l1 : ℤ) - 8192); ring)
  have a2 : adf l2 (nat_lit 8192) = b2.natAbs := adf_eq (by rw [hb2]; show (l2 : ℤ) = 8192 + ((l2 : ℤ) - 8192); ring)
  have big (a b l : ℕ) (Z bb : ℤ) (h1 : (a : ℤ) = OF + Z) (h2 : bb = (l : ℤ) - 8192) :
      adf (Nat.add (Nat.mul a (nat_lit 1024)) (Nat.mul (nat_lit 8192) e)) (Nat.add (Nat.mul l e) (Nat.mul OF (nat_lit 1024))) = (Z * 1024 - bb * e).natAbs := adf_eq (by
    have k1 : ((Nat.add (Nat.mul a (nat_lit 1024)) (Nat.mul (nat_lit 8192) e) : ℕ) : ℤ) = a * 1024 + 8192 * e := by
      show ((a * 1024 + 8192 * e : ℕ) : ℤ) = _; push_cast; ring
    have k2 : ((Nat.add (Nat.mul l e) (Nat.mul OF (nat_lit 1024)) : ℕ) : ℤ) = l * e + OF * 1024 := by
      show ((l * e + OF * 1024 : ℕ) : ℤ) = _; push_cast; ring
    rw [k1, k2, h1, h2]; ring)
  rw [big _ 0 _ X b1 e1 hb1, big _ 0 _ Y b2 e2 hb2, a1, a2] at h
  have h' : 2 * ((X * 1024 - b1 * e).natAbs + (Y * 1024 - b2 * e).natAbs + o * 1024) ≤ max b1.natAbs b2.natAbs * e := h
  have h3 : 2 * (|(X : ℝ) * 1024 - b1 * e| + |(Y : ℝ) * 1024 - b2 * e| + o * 1024) ≤ max |(b1 : ℝ)| |(b2 : ℝ)| * e := by
    have : ((2 * ((X * 1024 - b1 * e).natAbs + (Y * 1024 - b2 * e).natAbs + o * 1024) : ℕ) : ℝ) ≤ ((max b1.natAbs b2.natAbs * e : ℕ) : ℝ) := by exact_mod_cast h'
    push_cast [Nat.cast_natAbs, Int.cast_abs] at this
    simpa using this
  -- the rough value
  have hl : lcV l1 l2 = ((b1 : ℂ) + (b2 : ℂ) * Complex.I) / 2 ^ 10 := by unfold lcV; rw [hb1, hb2]
  have n1 : max |(b1 : ℝ)| |(b2 : ℝ)| ≤ ‖(b1 : ℂ) + (b2 : ℂ) * Complex.I‖ := by
    refine max_le ?_ ?_
    · have := Complex.abs_re_le_norm ((b1 : ℂ) + (b2 : ℂ) * Complex.I); simpa using this
    · have := Complex.abs_im_le_norm ((b1 : ℂ) + (b2 : ℂ) * Complex.I); simpa using this
  have n2 : ‖lcV l1 l2‖ * 1024 = ‖(b1 : ℂ) + (b2 : ℂ) * Complex.I‖ := by
    rw [hl, norm_div, norm_pow, Complex.norm_ofNat]; norm_num
  have eq2 : ‖(e : ℂ)‖ = e := Complex.norm_natCast e
  have n3 : ‖f p - lcV l1 l2‖ * (e * 1024) ≤ o * 1024 + (|(X : ℝ) * 1024 - b1 * e| + |(Y : ℝ) * 1024 - b2 * e|) := by
    have e' : (f p - lcV l1 l2) * (e * 1024) = (f p * e - ((X : ℂ) + (Y : ℂ) * Complex.I)) * 1024 + ((((X : ℝ) * 1024 - b1 * e : ℝ) : ℂ) + (((Y : ℝ) * 1024 - b2 * e : ℝ) : ℂ) * Complex.I) := by
      rw [hl]; push_cast; ring
    have k1 : ‖(((X : ℝ) * 1024 - b1 * e : ℝ) : ℂ) + (((Y : ℝ) * 1024 - b2 * e : ℝ) : ℂ) * Complex.I‖ ≤ |(X : ℝ) * 1024 - b1 * e| + |(Y : ℝ) * 1024 - b2 * e| := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have k2 : ‖(1024 : ℂ)‖ = 1024 := by norm_num
    calc ‖f p - lcV l1 l2‖ * (e * 1024) = ‖(f p - lcV l1 l2) * (e * 1024)‖ := by rw [norm_mul, norm_mul, eq2, k2]
      _ ≤ ‖(f p * e - ((X : ℂ) + (Y : ℂ) * Complex.I)) * 1024‖ + ‖(((X : ℝ) * 1024 - b1 * e : ℝ) : ℂ) + (((Y : ℝ) * 1024 - b2 * e : ℝ) : ℂ) * Complex.I‖ := by rw [e']; exact norm_add_le _ _
      _ ≤ _ := by rw [norm_mul, k2]; exact add_le_add (mul_le_mul_of_nonneg_right r' (by norm_num)) k1
  have n4 : max |(b1 : ℝ)| |(b2 : ℝ)| * e ≤ ‖lcV l1 l2‖ * 1024 * e := by rw [n2]; exact mul_le_mul_of_nonneg_right n1 q0.le
  have n5 : (2 * ‖f p - lcV l1 l2‖) * (e * 1024) ≤ ‖lcV l1 l2‖ * (e * 1024) := by linarith
  have n6 := le_of_mul_le_mul_right n5 (by positivity)
  linarith

/-! ## 2. the charts -/

/-- chart `(q, j, p)` of the chart `(p, q, j)` -/
def kdA : Fin 6 → Fin 6 := ![4, 3, 0, 5, 2, 1]
/-- chart `(j, q, p)` -/
def kdB : Fin 6 → Fin 6 := ![3, 4, 5, 0, 1, 2]
/-- chart `(p, j, q)` -/
def kdC : Fin 6 → Fin 6 := ![1, 0, 3, 2, 5, 4]

section Cx

variable {c : Fin 6} {x y s g : ℝ} {b2 b3 : Bool} {A2 A3 w2 w3 z2 z3 L α1 α2 α3 u v : ℂ} {φ V : ℝ}

theorem cubAt_of {c c' : Fin 6} {u v u' v' σ : ℂ} (P : CubAt c x y A2 A3 w2 w3 u v φ V) (hσ : σ ≠ 0) (e1 : σ * cX1 c u v = cX1 c' u' v') (e2 : σ * cX2 c u v = cX2 c' u' v') (e3 : σ * cX3 c u v = cX3 c' u' v') :
    CubAt c' x y A2 A3 w2 w3 u' v' φ V := by
  have S := CubPt.scale P hσ
  rw [e1, e2, e3] at S
  exact S

/-- **`X_q` as the unit** -/
theorem cubAt_A (P : CubAt c x y A2 A3 w2 w3 u v φ V) (hu : u ≠ 0) : CubAt (kdA c) x y A2 A3 w2 w3 (v * u⁻¹) (u⁻¹) φ V := by
  have k1 : u⁻¹ * 1 = u⁻¹ := mul_one _
  have k2 : u⁻¹ * u = 1 := inv_mul_cancel₀ hu
  have k3 : u⁻¹ * v = v * u⁻¹ := mul_comm _ _
  have h := inv_ne_zero hu
  fin_cases c
  · exact cubAt_of P h k1 k3 k2
  · exact cubAt_of P h k1 k2 k3
  · exact cubAt_of P h k2 k1 k3
  · exact cubAt_of P h k3 k1 k2
  · exact cubAt_of P h k3 k2 k1
  · exact cubAt_of P h k2 k3 k1

/-- **`X_j` as the unit** -/
theorem cubAt_B (P : CubAt c x y A2 A3 w2 w3 u v φ V) (hv : v ≠ 0) : CubAt (kdB c) x y A2 A3 w2 w3 (u * v⁻¹) (v⁻¹) φ V := by
  have k1 : v⁻¹ * 1 = v⁻¹ := mul_one _
  have k2 : v⁻¹ * v = 1 := inv_mul_cancel₀ hv
  have k3 : v⁻¹ * u = u * v⁻¹ := mul_comm _ _
  have h := inv_ne_zero hv
  fin_cases c
  · exact cubAt_of P h k1 k2 k3
  · exact cubAt_of P h k1 k3 k2
  · exact cubAt_of P h k3 k1 k2
  · exact cubAt_of P h k2 k1 k3
  · exact cubAt_of P h k2 k3 k1
  · exact cubAt_of P h k3 k2 k1

/-- **the other two exchanged** -/
theorem cubAt_C (P : CubAt c x y A2 A3 w2 w3 u v φ V) : CubAt (kdC c) x y A2 A3 w2 w3 v u φ V := by
  have k (z : ℂ) : 1 * z = z := one_mul z
  fin_cases c
  · exact cubAt_of P one_ne_zero (k 1) (k v) (k u)
  · exact cubAt_of P one_ne_zero (k 1) (k u) (k v)
  · exact cubAt_of P one_ne_zero (k u) (k 1) (k v)
  · exact cubAt_of P one_ne_zero (k v) (k 1) (k u)
  · exact cubAt_of P one_ne_zero (k v) (k u) (k 1)
  · exact cubAt_of P one_ne_zero (k u) (k v) (k 1)

/-- the cubic of a chart -/
theorem CubAt.cubW (P : CubAt c x y A2 A3 w2 w3 u v φ V) : wP c w2 w3 + wQ c w2 w3 * u ^ 3 + wJ c w2 w3 * v ^ 3 = 0 := by
  have h := P.cub
  fin_cases c
  · have h : (1 : ℂ) ^ 3 + w2 * v ^ 3 + w3 * u ^ 3 = 0 := h
    show (1 : ℂ) + w3 * u ^ 3 + w2 * v ^ 3 = 0; linear_combination h
  · have h : (1 : ℂ) ^ 3 + w2 * u ^ 3 + w3 * v ^ 3 = 0 := h
    show (1 : ℂ) + w2 * u ^ 3 + w3 * v ^ 3 = 0; linear_combination h
  · have h : u ^ 3 + w2 * (1 : ℂ) ^ 3 + w3 * v ^ 3 = 0 := h
    show w2 + 1 * u ^ 3 + w3 * v ^ 3 = 0; linear_combination h
  · have h : v ^ 3 + w2 * (1 : ℂ) ^ 3 + w3 * u ^ 3 = 0 := h
    show w2 + w3 * u ^ 3 + 1 * v ^ 3 = 0; linear_combination h
  · have h : v ^ 3 + w2 * u ^ 3 + w3 * (1 : ℂ) ^ 3 = 0 := h
    show w3 + w2 * u ^ 3 + 1 * v ^ 3 = 0; linear_combination h
  · have h : u ^ 3 + w2 * v ^ 3 + w3 * (1 : ℂ) ^ 3 = 0 := h
    show w3 + 1 * u ^ 3 + w2 * v ^ 3 = 0; linear_combination h

theorem CubAt.v_ne (P : CubAt c x y A2 A3 w2 w3 u v φ V) : v ≠ 0 := by
  have n1 := P.n1; have n2 := P.n2; have n3 := P.n3
  fin_cases c
  · exact n2
  · exact n3
  · exact n3
  · exact n1
  · exact n1
  · exact n2

/-! ## 3. hulls -/

/-- a chart with a rough value of `v` and the square round `u = ± 1` -/
structure Hul where
  a : Cas
  g : Bool
  m : ℕ

/-- **no datum in the hull** near the rough value of `v` -/
def HulOk (x y s : ℝ) (b2 b3 : Bool) (A2 A3 w2 w3 : ℂ) (h : Hul) : Prop :=
  ∀ (u v : ℂ) (φ V t : ℝ), RealNum x y s b2 b3 φ V t → CubAt h.a.c x y A2 A3 w2 w3 u v φ V → InHul h.g h.m u → ‖v - lcV h.a.l1 h.a.l2‖ ≤ ‖lcV h.a.l1 h.a.l2‖ / 2 → False

/-- **a hull whose four trees are dead with the constants of a box** -/
theorem hulOk_of {h : Hul} {R : MR2} {fl : ℕ → ℕ → NR → Option ℕ} {T : ℂ → ℂ → ℂ → ℂ → ℂ → Prop} {M : T1b.MB1} {N : T2c.MB2} {q : ℂ} {κ' : T2c.Scl} (hx : 0 < x) (hy : 0 < y) (hz2 : (x : ℂ) * z2 = w2) (hz3 : (y : ℂ) * z3 = w3) (hg : GLow b2 b3 s g)
    (a1 : α1 ^ 2 * (A2 - A3) ^ 3 = 1) (a2 : α2 ^ 2 * (A3 - 1) ^ 3 = 1) (a3 : α3 ^ 2 * (1 - A2) ^ 3 = 1)
    {t1 t2 t3 : ℝ} (h1 : |t1| ≤ 1) (h2 : |t2| ≤ 1) (h3 : |t3| ≤ 1) (l1 : M.lc1 = h.a.l1) (l2 : M.lc2 = h.a.l2) (hM : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → CubOk h.a.c M q (L35.mu t1 t2 t3 ζ) A2 A3 w2 w3 α1 α2 α3)
    (hN : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → T2c.InB2 N (L35.mu t1 t2 t3 ζ) (ccOf h.a.c x y w2 w3 z2 z3 A2 A3) (oI h.a.c * oP h.a.c α1 α2 α3) (oI h.a.c * oQ h.a.c α1 α2 α3) (oI h.a.c * oJ h.a.c α1 α2 α3) κ' (x + y + x * y) (1 + x + y) g)
    (hR : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → R.Vl (fun _ : Unit => L35.mu t1 t2 t3 ζ) (x : ℂ) (y : ℂ) w2 w3 z2 z3 A2 A3 α1 α2 α3) (hK : KilW h.a.c x y s b2 b3 A2 A3 w2 w3 α1 α2 α3 T)
    (hF : ∀ z, ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → FlOk (L35.mu t1 t2 t3 ζ) (fl z) T) {t : Tr × Tr × Tr × Tr} (ht : allH (fun z => killT h.a.c R (fl z) M N) h.g h.m t = true) : HulOk x y s b2 b3 A2 A3 w2 w3 h := by
  intro u v φ V t' hN' P hu hb
  refine allH_ok (P := fun u => ∀ v, CubAt h.a.c x y A2 A3 w2 w3 u v φ V → ‖v - lcV h.a.l1 h.a.l2‖ ≤ ‖lcV h.a.l1 h.a.l2‖ / 2 → False) (fun z n hk u hu v P hb => ?_) ht hu v P hb
  obtain ⟨l, he⟩ := killT_out hk
  obtain ⟨σ1, σ2, σ3, f, hf, G⟩ := P.good hN'.φ_pos hx hy a1 a2 a3
  have hσ : DatO h.a.c x y s b2 b3 A2 A3 w2 w3 α1 α2 α3 u v ⟨oI h.a.c * oP h.a.c σ1 σ2 σ3, oI h.a.c * oQ h.a.c σ1 σ2 σ3, oI h.a.c * oJ h.a.c σ1 σ2 σ3, f, φ, V, t'⟩ := ⟨G.ord, hN', hf, P.u_ne, σ1, σ2, σ3, rfl, rfl, rfl, G⟩
  have k := evT_ok hx hy hz2 hz3 hg h1 h2 h3 hM hN hR hK (hF z) he hu P.cubW P.v_ne (by rw [l1, l2]; exact hb) hσ
  rw [bit15] at k
  exact absurd k (by simp)

/-! ## 4. the test of a source square -/

/-- the image of a square lies in a hull, from its registers -/
def srcF (x : T1b.T1I) (c : Fin 6) (h : Hul) : Option Bool := onlyIf (T1b.ck0 x)
  (bsel (Nat.beq h.a.c.val (kdA c).val) (invF ⟨T1b.T1I.ua x, T1b.T1I.ub x, T1b.T1I.um x, 30⟩ fun I => mulF ⟨T1b.va x, T1b.vb x, T1b.vm x, 30⟩ I fun W => some (inH h.g h.m W && inB h.a.l1 h.a.l2 I))
    (bsel (Nat.beq h.a.c.val (kdB c).val) (invF ⟨T1b.va x, T1b.vb x, T1b.vm x, 30⟩ fun I => mulF ⟨T1b.T1I.ua x, T1b.T1I.ub x, T1b.T1I.um x, 30⟩ I fun W => some (inH h.g h.m W && inB h.a.l1 h.a.l2 I))
      (bsel (Nat.beq h.a.c.val (kdC c).val) (some (inH h.g h.m ⟨T1b.va x, T1b.vb x, T1b.vm x, 30⟩ && inB h.a.l1 h.a.l2 ⟨T1b.T1I.ua x, T1b.T1I.ub x, T1b.T1I.um x, 30⟩)) none)))

/-- **the image of a square of the chart `c` lies in the hull** -/
def mapT (M : T1b.MB1) (c : Fin 6) (h : Hul) (n : Nk) : Bool :=
  match onlyIf (Nat.ble n.k (nat_lit 30)) (fnat (kM n) fun um => onlyIf (Nat.beq (Nat.land um WM) (nat_lit 0)) (fnat (kA n) fun ua => fnat (kB n) fun ub => srcF ⟨M, ua, ub, um, (nat_lit 0)⟩ c h)) with
  | some true => true
  | _ => false

/-- **a square whose image lies in a dead hull is dead** -/
theorem mapT_ok {M : T1b.MB1} {q : ℂ} {h : Hul} {n : Nk} (hm : mapT M c h n = true) {t1 t2 t3 : ℝ} (h1 : |t1| ≤ 1) (h2 : |t2| ≤ 1) (h3 : |t3| ≤ 1) (hM : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → CubOk c M q (L35.mu t1 t2 t3 ζ) A2 A3 w2 w3 α1 α2 α3)
    (hL : L ^ 3 * wJ c w2 w3 = -wP c w2 w3) (hLc : ‖L - lcV M.lc1 M.lc2‖ ≤ ‖L‖ / 16) (H : HulOk x y s b2 b3 A2 A3 w2 w3 h) : NoUQ c x y s b2 b3 A2 A3 w2 w3 L (fun _ _ => True) {u | InL [n] u} := by
  intro u hu κ r hR _ φ V t hN P
  obtain ⟨n', hn, hr⟩ := hu
  rw [List.mem_singleton] at hn
  subst hn
  unfold mapT at hm
  split at hm
  · rename_i heq
    obtain ⟨c1, heq⟩ := onlyIf_ok heq
    rw [fnat_eq] at heq
    obtain ⟨c2, heq⟩ := onlyIf_ok heq
    rw [fnat_eq, fnat_eq] at heq
    obtain ⟨ζ, hζ, ru⟩ := nk_point1 h1 h2 h3 hr (Nat.le_of_ble_eq_true c1) (Nat.eq_of_beq_eq_true c2)
    obtain ⟨iB, nJ, nP, -⟩ := hM ζ hζ
    have eG0 : -wP c w2 w3 * (wJ c w2 w3)⁻¹ = L ^ 3 := by rw [← hL]; field_simp
    have eG1 : -wQ c w2 w3 * (wJ c w2 w3)⁻¹ = L ^ 3 * κ := by rw [← hR.hκ, neg_mul_eq_neg_mul, ← hL]; field_simp
    have hμ := L35.mo h1 h2 h3 hζ
    unfold srcF at heq
    obtain ⟨c0, heq⟩ := onlyIf_ok heq
    have HP := Miss.pre_of c0 hμ iB ru eG0 eG1 hLc hR.g_re hR.hr hR.r_re
    have hU : ∀ _ : Unit, Mo L35.y ((fun _ : Unit => L35.mu t1 t2 t3 ζ) ()) := fun _ => hμ
    have kU : HolF (fun _ : Unit => L35.mu t1 t2 t3 ζ) ⟨kA n', kB n', kM n', 30⟩ (fun _ => u) := fun _ => ⟨HP.hu, HP.wu⟩
    have kV : HolF (fun _ : Unit => L35.mu t1 t2 t3 ζ) ⟨T1b.va ⟨M, kA n', kB n', kM n', 0⟩, T1b.vb ⟨M, kA n', kB n', kM n', 0⟩, T1b.vm ⟨M, kA n', kB n', kM n', 0⟩, 30⟩ (fun _ => L * r) := fun _ => ⟨HP.hv, HP.wv⟩
    cases a : Nat.beq h.a.c.val (kdA c).val with
    | true =>
      rw [a, bsel_t] at heq
      obtain ⟨I, heq, HI⟩ := invF_ok heq
      obtain ⟨W, heq, HW⟩ := mulF_ok heq
      rw [Option.some.injEq, Bool.and_eq_true] at heq
      obtain ⟨n0, i1⟩ := HI _ hU _ kU
      have w1 := HW _ hU _ _ kV i1
      have e : h.a.c = kdA c := Fin.ext (Nat.eq_of_beq_eq_true a)
      exact H _ _ φ V t hN (by rw [e]; exact cubAt_A P (n0 ())) (inH_ok heq.1 hU w1 ()) (inB_ok heq.2 hU i1 ())
    | false =>
      rw [a, bsel_f] at heq
      cases b : Nat.beq h.a.c.val (kdB c).val with
      | true =>
        rw [b, bsel_t] at heq
        obtain ⟨I, heq, HI⟩ := invF_ok heq
        obtain ⟨W, heq, HW⟩ := mulF_ok heq
        rw [Option.some.injEq, Bool.and_eq_true] at heq
        obtain ⟨n0, i1⟩ := HI _ hU _ kV
        have w1 := HW _ hU _ _ kU i1
        have e : h.a.c = kdB c := Fin.ext (Nat.eq_of_beq_eq_true b)
        exact H _ _ φ V t hN (by rw [e]; exact cubAt_B P (n0 ())) (inH_ok heq.1 hU w1 ()) (inB_ok heq.2 hU i1 ())
      | false =>
        rw [b, bsel_f] at heq
        cases d : Nat.beq h.a.c.val (kdC c).val with
        | true =>
          rw [d, bsel_t, Option.some.injEq, Bool.and_eq_true] at heq
          have e : h.a.c = kdC c := Fin.ext (Nat.eq_of_beq_eq_true d)
          exact H _ _ φ V t hN (by rw [e]; exact cubAt_C P) (inH_ok heq.1 hU kV ()) (inB_ok heq.2 hU kU ())
        | false => rw [d, bsel_f] at heq; exact absurd heq (by simp)
  · exact absurd hm (by simp)

end Cx

end K40W

#print axioms K40W.hulOk_of
#print axioms K40W.mapT_ok
