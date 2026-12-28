import K40W.SizeV1

set_option autoImplicit false

/-!
# `K40W.SignV1` (k40Leaf1, 2026-12-23): test T2 as plain sign tests

A living pair has three numbers at a point: `T` (the relation), `F` (`1 / m5 ^ 2`), `E` (`V / m5 ^ 2`). For letters of a datum `T = 0`, `F = q ^ 2 > 0`, `E = e > 0` and the Hoelder inequality holds.
* `HoelG S M g q e`: the Hoelder inequality for a value `g` of `t + 1 / t`; **`hoelG_mono`**: it stays true for every smaller `g`; `g_ge`, `g_ge_two`: lower bounds of `t + 1 / t` from an upper bound of `s`;
* **`Pos2 S M g T F E`**: the three numbers can not belong to a datum; from single tests on `F' = F - μ T`, `E' = E - μ' T`:
  `pos2_imF`, `pos2_reF`, `pos2_imE`, `pos2_reE`, `pos2_crude` (crude Hoelder with bounds), `pos2_hoel` (the Hoelder number with the root `f` of `F'`);
* **`dead2S`**, **`dead2C`**: such a pair is dead (shape chart, cubic chart).
-/

namespace K40W

open K40F K40COV

/-! ## 1. Hoelder with a lower bound of `g` -/

/-- the Hoelder inequality for a value `g` of `t + 1 / t`; `S = x + y + x y`, `M = 1 + x + y` -/
def HoelG (S M g q e : ℝ) : Prop := (S * q ^ 2 + (1 + g ^ 3) * M * q + (g ^ 4 + g ^ 3)) ^ 3 ≤ (M * q + (1 + g ^ 3)) * q ^ 3 * e

/-- **the test gets stronger with `g`**, so a lower bound of `g` is enough -/
theorem hoelG_mono {S M g0 g q e : ℝ} (hS0 : 0 ≤ S) (hM : 0 ≤ M) (hS : S ≤ 3 * M ^ 2) (h0 : 0 ≤ g0) (hg : g0 ≤ g) (hq : 0 ≤ q) (h : HoelG S M g q e) : HoelG S M g0 q e := by
  unfold HoelG at h ⊢
  have hg' : 0 ≤ g := h0.trans hg
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = q ^ 3 * e := ⟨_, rfl⟩
  obtain ⟨A0, hA0⟩ : ∃ A0, A0 = S * q ^ 2 + (1 + g0 ^ 3) * M * q + (g0 ^ 4 + g0 ^ 3) := ⟨_, rfl⟩
  obtain ⟨B0, hB0⟩ : ∃ B0, B0 = M * q + (1 + g0 ^ 3) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = g ^ 3 - g0 ^ 3 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = E * (M * q) + (g ^ 4 - g0 ^ 4) + E := ⟨_, rfl⟩
  have eA : S * q ^ 2 + (1 + g ^ 3) * M * q + (g ^ 4 + g ^ 3) = A0 + D := by rw [hA0, hD, hE]; ring
  have eB : M * q + (1 + g ^ 3) = B0 + E := by rw [hB0, hE]; ring
  have eZ : (B0 + E) * q ^ 3 * e = (B0 + E) * Z := by rw [hZ]; ring
  have eZ0 : B0 * q ^ 3 * e = B0 * Z := by rw [hZ]; ring
  rw [eA, eB, eZ] at h
  rw [← hA0, ← hB0, eZ0]
  have hMq : 0 ≤ M * q := mul_nonneg hM hq
  have g3 : 0 ≤ g0 ^ 3 := by positivity
  have hE0 : 0 ≤ E := by rw [hE]; exact sub_nonneg.mpr (pow_le_pow_left₀ h0 hg 3)
  have hA00 : 0 ≤ A0 := by rw [hA0]; positivity
  have hB00 : 1 ≤ B0 := by rw [hB0]; linarith
  -- the fourth powers
  have k4 : 4 / 3 * g0 * E ≤ g ^ 4 - g0 ^ 4 := by
    have : 0 ≤ (g - g0) ^ 2 * (3 * g ^ 2 + 2 * g * g0 + g0 ^ 2) := by positivity
    rw [hE]; nlinarith
  have hD1 : E * (M * q + 1 + 4 / 3 * g0) ≤ D := by rw [hD]; nlinarith
  have hD0 : 0 ≤ D := le_trans (by positivity) hD1
  have k5 : A0 ≤ 3 * (M * q + 1 + 4 / 3 * g0) * B0 := by
    have s1 : S * q ^ 2 ≤ 3 * M ^ 2 * q ^ 2 := mul_le_mul_of_nonneg_right hS (sq_nonneg q)
    have s2 : 0 ≤ g0 * (M * q) := mul_nonneg h0 hMq
    have s3 : 0 ≤ g0 ^ 3 * (M * q) := mul_nonneg g3 hMq
    have s4 : 0 ≤ g0 ^ 4 := by positivity
    rw [hA0, hB0]; nlinarith
  have k6 : A0 * E ≤ 3 * D * B0 := by
    calc A0 * E ≤ 3 * (M * q + 1 + 4 / 3 * g0) * B0 * E := mul_le_mul_of_nonneg_right k5 hE0
      _ = 3 * (E * (M * q + 1 + 4 / 3 * g0)) * B0 := by ring
      _ ≤ 3 * D * B0 := by
        refine mul_le_mul_of_nonneg_right ?_ (by linarith)
        linarith
  have k7 : A0 ^ 3 * (B0 + E) ≤ (A0 + D) ^ 3 * B0 := by
    have p1 : 0 ≤ A0 ^ 2 * (3 * D * B0 - A0 * E) := mul_nonneg (sq_nonneg _) (by linarith)
    have p2 : 0 ≤ (3 * A0 * D ^ 2 + D ^ 3) * B0 := by positivity
    nlinarith
  have k8 : A0 ^ 3 * (B0 + E) ≤ B0 * Z * (B0 + E) := by
    calc A0 ^ 3 * (B0 + E) ≤ (A0 + D) ^ 3 * B0 := k7
      _ ≤ (B0 + E) * Z * B0 := mul_le_mul_of_nonneg_right h (by linarith)
      _ = B0 * Z * (B0 + E) := by ring
  exact le_of_mul_le_mul_right k8 (by linarith)

theorem g_ge_two {t : ℝ} (ht : 1 < t) : 2 ≤ t + 1 / t := by
  have h0 : 0 < t := by linarith
  rw [← sub_nonneg]
  have : t + 1 / t - 2 = (t - 1) ^ 2 / t := by field_simp; ring
  rw [this]; positivity

/-- **a lower bound of `t + 1 / t` from an upper bound of `s`** -/
theorem g_ge {s t s1 t0 g0 : ℝ} {b2 b3 : Bool} (h : SLink s t b2 b3) (ht : 1 < t) (hs : 0 ≤ s) (hs1 : s ≤ s1) (t1 : 1 ≤ t0) (h2 : t0 ^ 3 * (2 * s1) ≤ 1 - s1 ^ 2) (h3 : g0 * t0 ≤ t0 ^ 2 + 1)
    (hb : b2 = true ∨ b3 = true ∨ 0 < s) : g0 ≤ t + 1 / t := by
  have h0 : 0 < t := by linarith
  have h00 : 0 < t0 := by linarith
  have hl : t ^ 3 * (2 * s) = 1 - s ^ 2 := by
    rcases h with h | ⟨a, b, c⟩
    · exact h
    · rcases hb with hb | hb | hb
      · rw [b] at hb; exact absurd hb Bool.false_ne_true
      · rw [c] at hb; exact absurd hb Bool.false_ne_true
      · rw [a] at hb; exact absurd hb (lt_irrefl _)
  have hs0 : 0 < s := by
    rcases hs.lt_or_eq with h | h
    · exact h
    · rw [← h] at hl; norm_num at hl
  have hle : t0 ≤ t := by
    refine le_of_not_gt fun hlt => ?_
    have a1 : t ^ 3 < t0 ^ 3 := pow_lt_pow_left₀ hlt h0.le (by norm_num)
    have a2 : t ^ 3 * (2 * s) < t0 ^ 3 * (2 * s) := mul_lt_mul_of_pos_right a1 (by linarith)
    have a3 : t0 ^ 3 * (2 * s) ≤ t0 ^ 3 * (2 * s1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have a4 : s ^ 2 ≤ s1 ^ 2 := pow_le_pow_left₀ hs hs1 2
    linarith
  have h4 : g0 ≤ t0 + 1 / t0 := by
    have : t0 + 1 / t0 = (t0 ^ 2 + 1) / t0 := by field_simp
    rw [this, le_div_iff₀ h00]; exact h3
  refine h4.trans ?_
  have : t + 1 / t - (t0 + 1 / t0) = (t - t0) * (t * t0 - 1) / (t * t0) := by field_simp; ring
  rw [← sub_nonneg, this]
  have h5 : 1 ≤ t * t0 := by nlinarith
  exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)

/-! ## 2. the three numbers of a pair -/

/-- **the three numbers do not belong to a datum** -/
def Pos2 (S M g : ℝ) (T F E : ℂ) : Prop := ∀ q e : ℝ, 0 < q → 0 < e → T = 0 → F = ((q ^ 2 : ℝ) : ℂ) → E = (e : ℂ) → HoelG S M g q e → False

section Tests

variable {S M g : ℝ} {T F E μ μ' : ℂ}

theorem pos2_rel (h : T ≠ 0) : Pos2 S M g T F E := fun _ _ _ _ hT _ _ _ => h hT

theorem pos2_imF (h : (F - μ * T).im ≠ 0) : Pos2 S M g T F E := fun q _ _ _ hT hF _ _ => h (by rw [hT, hF, mul_zero, sub_zero, Complex.ofReal_im])

theorem pos2_reF (h : (F - μ * T).re ≤ 0) : Pos2 S M g T F E := fun q _ hq _ hT hF _ _ => by
  rw [hT, hF, mul_zero, sub_zero, Complex.ofReal_re] at h
  exact absurd h (not_le.mpr (pow_pos hq 2))

theorem pos2_imE (h : (E - μ' * T).im ≠ 0) : Pos2 S M g T F E := fun _ e _ _ hT _ hE _ => h (by rw [hT, hE, mul_zero, sub_zero, Complex.ofReal_im])

theorem pos2_reE (h : (E - μ' * T).re ≤ 0) : Pos2 S M g T F E := fun _ e _ he hT _ hE _ => by
  rw [hT, hE, mul_zero, sub_zero, Complex.ofReal_re] at h
  exact absurd h (not_le.mpr he)

/-- **the crude Hoelder test**: bounds of the numbers only -/
theorem pos2_crude {q0 q1 e1 S0 M0 M1 : ℝ} (hg : 0 ≤ g) (h0 : 0 ≤ q0) (h1 : 0 ≤ q1) (a0 : q0 ^ 2 ≤ ‖F - μ * T‖) (a1 : ‖F - μ * T‖ ≤ q1 ^ 2) (hE : ‖E - μ' * T‖ ≤ e1) (s0 : 0 ≤ S0) (hS : S0 ≤ S)
    (m0 : 0 ≤ M0) (hM0 : M0 ≤ M) (hM1 : M ≤ M1) (h : (M1 * q1 + (1 + g ^ 3)) * q1 ^ 3 * e1 < (S0 * q0 ^ 2 + (1 + g ^ 3) * M0 * q0 + (g ^ 4 + g ^ 3)) ^ 3) : Pos2 S M g T F E := by
  intro q e hq he hT hF hEe hH
  have nF : ‖F - μ * T‖ = q ^ 2 := by rw [hT, hF, mul_zero, sub_zero, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have nE : ‖E - μ' * T‖ = e := by rw [hT, hEe, mul_zero, sub_zero, Complex.norm_real, Real.norm_of_nonneg he.le]
  rw [nF] at a0 a1
  rw [nE] at hE
  have b0 : q0 ≤ q := le_of_sq_le_sq a0 hq.le
  have b1 : q ≤ q1 := le_of_sq_le_sq a1 h1
  have g3 : 0 ≤ g ^ 3 := by positivity
  have g4 : 0 ≤ g ^ 4 := by positivity
  unfold HoelG at hH
  have hSn : 0 ≤ S := s0.trans hS
  have hMn : 0 ≤ (1 + g ^ 3) * M := mul_nonneg (by positivity) (m0.trans hM0)
  have c1 : S0 * q0 ^ 2 + (1 + g ^ 3) * M0 * q0 + (g ^ 4 + g ^ 3) ≤ S * q ^ 2 + (1 + g ^ 3) * M * q + (g ^ 4 + g ^ 3) := by gcongr
  have c2 : (S0 * q0 ^ 2 + (1 + g ^ 3) * M0 * q0 + (g ^ 4 + g ^ 3)) ^ 3 ≤ (S * q ^ 2 + (1 + g ^ 3) * M * q + (g ^ 4 + g ^ 3)) ^ 3 := pow_le_pow_left₀ (by positivity) c1 3
  have c3 : (M * q + (1 + g ^ 3)) * q ^ 3 * e ≤ (M1 * q1 + (1 + g ^ 3)) * q1 ^ 3 * e1 := by
    have : 0 ≤ M := m0.trans hM0
    have : 0 ≤ M1 := this.trans hM1
    gcongr
  linarith

/-- **the Hoelder number** with the root `f` of `F' = F - μ T` that has a positive real part -/
theorem pos2_hoel {f : ℂ} (hf : f ^ 2 = F - μ * T) (hr : 0 < f.re)
    (h : (((M : ℂ) * f + (1 + (g : ℂ) ^ 3)) * f * (F - μ * T) * (E - μ' * T) - ((S : ℂ) * (F - μ * T) + (1 + (g : ℂ) ^ 3) * M * f + ((g : ℂ) ^ 4 + (g : ℂ) ^ 3)) ^ 3).re < 0) : Pos2 S M g T F E := by
  intro q e hq he hT hF hEe hH
  have e1 : F - μ * T = ((q ^ 2 : ℝ) : ℂ) := by rw [hT, hF, mul_zero, sub_zero]
  have e2 : E - μ' * T = (e : ℂ) := by rw [hT, hEe, mul_zero, sub_zero]
  have hfq : f = (q : ℂ) := by
    have h2 : f ^ 2 = (q : ℂ) ^ 2 := by rw [hf, e1]; push_cast; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h3 | h3
    · exact h3
    · rw [h3, Complex.neg_re, Complex.ofReal_re] at hr; linarith
  rw [e1, e2, hfq] at h
  have e3 : ((M : ℂ) * q + (1 + (g : ℂ) ^ 3)) * q * ((q ^ 2 : ℝ) : ℂ) * (e : ℂ) - ((S : ℂ) * ((q ^ 2 : ℝ) : ℂ) + (1 + (g : ℂ) ^ 3) * M * q + ((g : ℂ) ^ 4 + (g : ℂ) ^ 3)) ^ 3 =
      (((M * q + (1 + g ^ 3)) * q ^ 3 * e - (S * q ^ 2 + (1 + g ^ 3) * M * q + (g ^ 4 + g ^ 3)) ^ 3 : ℝ) : ℂ) := by push_cast; ring
  rw [e3, Complex.ofReal_re] at h
  unfold HoelG at hH
  linarith

end Tests

/-! ## 3. dead pairs -/

theorem hoelG_of_real {x y s φ V t g : ℝ} {b2 b3 : Bool} (hx : 0 < x) (hy : 0 < y) (hN : RealNum x y s b2 b3 φ V t) (h0 : 0 ≤ g) (hg : g ≤ t + 1 / t) :
    HoelG (x + y + x * y) (1 + x + y) g (1 / φ) (V / φ ^ 2) :=
  hoelG_mono (by positivity) (by positivity) (by nlinarith [mul_pos hx hy, sq_nonneg (x - y), sq_nonneg (x + y)]) h0 hg (one_div_pos.mpr hN.φ_pos).le (hoel_of_datum hN)

section Cx

variable {x y s : ℝ} {b2 b3 : Bool}

/-- **a pair with numbers that do not belong to a datum is dead**, shape chart -/
theorem dead2S {j : Fin 3} {sg : Bool} {A2 A3 α1 α2 α3 i2 i3 iM k W ρp ρq ρj : ℂ} {σ : Sig} {l : Lam} {g : ℝ} (hx : 0 < x) (hy : 0 < y) (hN : RealNum x y s b2 b3 σ.φ σ.V σ.t) (h0 : 0 ≤ g)
    (hg : g ≤ σ.t + 1 / σ.t) (G : GoodS j sg x y A2 A3 α1 α2 α3 i2 i3 iM k W σ.σ1 σ.σ2 σ.σ3 (1 / σ.φ) (σ.V / σ.φ ^ 2)) (r1 : RootOf l.l1 (kXp j sg A2 A3 α1 α2 α3 k W) ρp)
    (r2 : RootOf l.l2 (kXq j sg A2 A3 α1 α2 α3 k W) ρq) (r3 : RootOf l.l3 (kXj j sg A2 A3 α1 α2 α3 k W) ρj) {i : Fin 4}
    (h : Pos2 (x + y + x * y) (1 + x + y) g (kp j x y i2 i3 * ρp + kq j x y i2 i3 * (sgn (e2of i) * ρq) + kj j x y i2 i3 k * (sgn (e3of i) * ρj))
      (sF j sg x y A2 A3 α1 α2 α3 iM k W (kp j x y i2 i3 * ρp) (kq j x y i2 i3 * (sgn (e2of i) * ρq)))
      (sE j sg x y A2 A3 α1 α2 α3 i2 i3 iM k W (kp j x y i2 i3 * ρp) (kq j x y i2 i3 * (sgn (e2of i) * ρq)) (sgn (e3of i) * ρj))) : pairOf l σ ≠ i :=
  dead_of_valsS (φ := σ.φ) (V := σ.V) (t := σ.t) (f := σ.f) G r1 r2 r3 fun a b c =>
    h _ _ (one_div_pos.mpr hN.φ_pos) (div_pos hN.V_pos (pow_pos hN.φ_pos 2)) a b c (hoelG_of_real hx hy hN h0 hg)

end Cx

end K40W
