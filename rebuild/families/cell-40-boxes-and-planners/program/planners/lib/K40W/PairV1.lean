import K40W.DriveCubV1

set_option autoImplicit false

/-!
# `K40W.PairV1` (k40Leaf1, 2026-12-23): tests for one named sign pair

For the evaluation of a node (cell 40, cubic chart). Good letters with the name `i` may be taken with `σ1 ^ 3 = ρ1`, `σ2 ^ 3 = e2 ρ2`, `σ3 ^ 3 = e3 ρ3`, where `ρk` are the letters of positive sign of
the evaluator and `(e2, e3)` the signs of the pair `i`:
* **`Good.named`**: the master lemma for all tests of a named pair (T1, T2, T3);
* `hc1, hc2, hc3`: the signed cubes of the pair; **`dead_of_vals`**: a pair is dead if the row, the values of T2 (`Vals` for the signed cubes, one real `f = ± m5`) and the real numbers of a datum contradict
  each other;
* **`dead_of_T2A`**: the combined test, form A (first form of `D`, row 1): `τ1 F ^ 2 + τ2 E + τ3 H + μ R` with `Re τ <= 0`, positive real part;
* `cru_of_datum`: the crude Hoelder test without a root: with `q = 1 / m5`, `L <= S3 q ^ 2 + K M3 q + P` and `U >= (M3 q + K) q ^ 3 E` a datum needs `L ^ 3 <= U`.
-/

namespace K40W

open K40F K40COV

section Cx

variable {c : Fin 6} {x y : ℝ} {A2 A3 w2 w3 u v α1 α2 α3 ρ1 ρ2 ρ3 : ℂ} {l : Lam} {σ : Sig} {V : ℝ}

/-- the name does not change with the common sign -/
theorem pairOf_neg (n1 : near l.l1 (cX3 c u v ^ 2 - cX2 c u v ^ 2)) (n2 : near l.l2 (cX1 c u v ^ 2 - cX3 c u v ^ 2)) (n3 : near l.l3 (cX2 c u v ^ 2 - cX1 c u v ^ 2))
    (d1 : σ.σ1 ^ 2 * (cX3 c u v ^ 2 - cX2 c u v ^ 2) = 1) (d2 : σ.σ2 ^ 2 * (cX1 c u v ^ 2 - cX3 c u v ^ 2) = 1) (d3 : σ.σ3 ^ 2 * (cX2 c u v ^ 2 - cX1 c u v ^ 2) = 1) {f : ℝ} :
    pairOf l ⟨-σ.σ1, -σ.σ2, -σ.σ3, f, σ.φ, σ.V, σ.t⟩ = pairOf l σ := by
  unfold pairOf
  rw [sb_neg d1 n1, sb_neg d2 n2, sb_neg d3 n3]
  cases sb l.l1 σ.σ1 <;> cases sb l.l2 σ.σ2 <;> cases sb l.l3 σ.σ3 <;> rfl

/-- **good letters with a name**: the common sign can be chosen so that the first letter is positive; then the cubes of the letters are `ρ1`, `e2 ρ2`, `e3 ρ3` with the signs of the name -/
theorem Good.named (g : Good c x y A2 A3 w2 w3 u v α1 α2 α3 σ.σ1 σ.σ2 σ.σ3 σ.f V) (n1 : near l.l1 (cX3 c u v ^ 2 - cX2 c u v ^ 2)) (r1 : RootOf l.l1 (cX3 c u v ^ 2 - cX2 c u v ^ 2) ρ1)
    (r2 : RootOf l.l2 (cX1 c u v ^ 2 - cX3 c u v ^ 2) ρ2) (r3 : RootOf l.l3 (cX2 c u v ^ 2 - cX1 c u v ^ 2) ρ3) :
    ∃ (τ1 τ2 τ3 : ℂ) (f : ℝ), (f = σ.f ∨ f = -σ.f) ∧ Good c x y A2 A3 w2 w3 u v α1 α2 α3 τ1 τ2 τ3 f V ∧ τ1 ^ 3 = ρ1 ∧ τ2 ^ 3 = sgn (e2of (pairOf l σ)) * ρ2 ∧
      τ3 ^ 3 = sgn (e3of (pairOf l σ)) * ρ3 := by
  have k1 := r1 _ g.d1; have k2 := r2 _ g.d2; have k3 := r3 _ g.d3
  rw [e2_pairOf, e3_pairOf]
  cases hb : sb l.l1 σ.σ1 with
  | true =>
    refine ⟨σ.σ1, σ.σ2, σ.σ3, σ.f, Or.inl rfl, g, ?_, ?_, ?_⟩
    · rw [k1, hb]; simp [sgn]
    · rw [k2]; cases sb l.l2 σ.σ2 <;> rfl
    · rw [k3]; cases sb l.l3 σ.σ3 <;> rfl
  | false =>
    refine ⟨-σ.σ1, -σ.σ2, -σ.σ3, -σ.f, Or.inr rfl, g.neg, ?_, ?_, ?_⟩
    · have e : (-σ.σ1) ^ 3 = -(σ.σ1 ^ 3) := by ring
      rw [e, k1, hb]; simp [sgn]
    · have e : (-σ.σ2) ^ 3 = -(σ.σ2 ^ 3) := by ring
      rw [e, k2]; cases sb l.l2 σ.σ2 <;> simp [sgn]
    · have e : (-σ.σ3) ^ 3 = -(σ.σ3 ^ 3) := by ring
      rw [e, k3]; cases sb l.l3 σ.σ3 <;> simp [sgn]

/-- the signed cubes of a pair -/
def hc1 (X2 X3 α1 ρ1 : ℂ) : ℂ := (X2 * X3) ^ 3 * (α1 * ρ1)
def hc2 (X3 X1 α2 ρ2 : ℂ) (e2 : Bool) : ℂ := (X3 * X1) ^ 3 * (α2 * (sgn e2 * ρ2))
def hc3 (X1 X2 α3 ρ3 : ℂ) (e3 : Bool) : ℂ := (X1 * X2) ^ 3 * (α3 * (sgn e3 * ρ3))

/-- **a pair is dead if the facts of a datum contradict each other**: the row, the values of T2 for the signed cubes with one real `f = ± m5`, and the real numbers -/
theorem dead_of_vals {s : ℝ} {b2 b3 : Bool} (g : Good c x y A2 A3 w2 w3 u v α1 α2 α3 σ.σ1 σ.σ2 σ.σ3 σ.f σ.V) (hN : RealNum x y s b2 b3 σ.φ σ.V σ.t) (hf : σ.f = σ.φ ∨ σ.f = -σ.φ)
    (n1 : near l.l1 (cX3 c u v ^ 2 - cX2 c u v ^ 2)) (r1 : RootOf l.l1 (cX3 c u v ^ 2 - cX2 c u v ^ 2) ρ1) (r2 : RootOf l.l2 (cX1 c u v ^ 2 - cX3 c u v ^ 2) ρ2)
    (r3 : RootOf l.l3 (cX2 c u v ^ 2 - cX1 c u v ^ 2) ρ3) {i : Fin 4}
    (h : ∀ φ V t f : ℝ, RealNum x y s b2 b3 φ V t → (f = φ ∨ f = -φ) → T1h A2 A3 (cX1 c u v) (cX2 c u v) (cX3 c u v) α1 α2 α3 ρ1 ρ2 ρ3 (e2of i) (e3of i) = 0 →
      Vals (x : ℂ) (y : ℂ) A2 A3 w2 w3 (cX1 c u v) (cX2 c u v) (cX3 c u v) (hc1 (cX2 c u v) (cX3 c u v) α1 ρ1) (hc2 (cX3 c u v) (cX1 c u v) α2 ρ2 (e2of i))
        (hc3 (cX1 c u v) (cX2 c u v) α3 ρ3 (e3of i)) f V → False) : pairOf l σ ≠ i := by
  intro hi
  obtain ⟨τ1, τ2, τ3, f, hf', g', q1, q2, q3⟩ := g.named n1 r1 r2 r3
  rw [hi] at q2 q3
  refine h σ.φ σ.V σ.t f hN ?_ ?_ ?_
  · rcases hf with a | a <;> rcases hf' with b | b
    · exact Or.inl (b.trans a)
    · exact Or.inr (b.trans (by rw [a]))
    · exact Or.inr (b.trans a)
    · exact Or.inl (b.trans (by rw [a, neg_neg]))
  · have k := g'.row
    rw [q1, q2, q3] at k
    unfold RRr at k
    unfold T1h
    linear_combination k
  · have k := g'.vals
    unfold gg at k
    rw [q1, q2, q3] at k
    exact k

end Cx

/-! ## the combined test T2, form A -/

section T2

variable {x y s : ℝ} {b2 b3 : Bool} {A2 A3 w2 w3 X1 X2 X3 g1 g2 g3 : ℂ} {φ V t f : ℝ}

theorem f_ne (hN : RealNum x y s b2 b3 φ V t) (hf : f = φ ∨ f = -φ) : f ≠ 0 := by
  have := hN.φ_pos.ne'
  rcases hf with h | h <;> rw [h]
  · exact this
  · exact neg_ne_zero.mpr this

/-- the real numbers of form A: `F = 1 / f`, `F ^ 2 = q ^ 2`, `E = V / φ ^ 2` with `q = 1 / φ` -/
theorem formA {F EE : ℂ} (hf : f = φ ∨ f = -φ) (hF : F = ((1 / f : ℝ) : ℂ)) (hE : EE = ((V / f ^ 2 : ℝ) : ℂ)) :
    F ^ 2 = (((1 / φ) ^ 2 : ℝ) : ℂ) ∧ EE = ((V / φ ^ 2 : ℝ) : ℂ) := by
  have e : f ^ 2 = φ ^ 2 := by rcases hf with h | h <;> rw [h] <;> ring
  constructor
  · rw [hF, ← Complex.ofReal_pow, div_pow, div_pow, e]
  · rw [hE, e]

/-- `q = 1 / m5` from `F = ± q` with the sign that the evaluator has checked -/
theorem q_of_F {F : ℂ} (hN : RealNum x y s b2 b3 φ V t) (hf : f = φ ∨ f = -φ) (hF : F = ((1 / f : ℝ) : ℂ)) {e : Bool} (he : 0 < (sgn e * F).re) : sgn e * F = ((1 / φ : ℝ) : ℂ) := by
  have h0 := hN.φ_pos
  have hq : 0 < 1 / φ := one_div_pos.mpr h0
  rcases hf with h | h <;> rw [hF, h] at he ⊢ <;> cases e
  · exfalso
    simp only [sgn, Bool.cond_false, neg_one_mul, Complex.neg_re, Complex.ofReal_re] at he; linarith
  · simp only [sgn, Bool.cond_true, one_mul]
  · simp only [sgn, Bool.cond_false, neg_one_mul]; push_cast; ring
  · exfalso
    simp only [sgn, Bool.cond_true, one_mul, Complex.ofReal_re, div_neg] at he; linarith

/-- **the combined test T2** for the numbers `F = ± 1 / m5`, `E = E ^ 3 / m5 ^ 2`, the Hoelder number `H` and the row `R`: a combination with `Re τ <= 0` is not positive at a datum -/
theorem T2_le {F EE H R τ0 τ1 τ2 τ3 μ : ℂ} {p : ℝ} (hN : RealNum x y s b2 b3 φ V t) (hf : f = φ ∨ f = -φ) (hF : F = ((1 / f : ℝ) : ℂ)) (hE : EE = ((V / f ^ 2 : ℝ) : ℂ))
    (hH : H = (p : ℂ)) (hp : 0 ≤ p) (hR : R = 0) (t0 : τ0.re = 0) (t1 : τ1.re ≤ 0) (t2 : τ2.re ≤ 0) (t3 : τ3.re ≤ 0) :
    (τ0 * F + τ1 * F ^ 2 + τ2 * EE + τ3 * H + μ * R).re ≤ 0 := by
  obtain ⟨a, b⟩ := formA hf hF hE
  have h0 := re_zero (τ := τ0) hF t0
  have h1 := re_le (τ := τ1) a (by positivity) t1
  have h2 := re_le (τ := τ2) b (div_nonneg hN.V_pos.le (by positivity)) t2
  have h3 := re_le (τ := τ3) hH hp t3
  have h4 := re_null (τ := μ) hR
  rw [Complex.add_re, Complex.add_re, Complex.add_re, Complex.add_re]
  linarith

/-- **the crude Hoelder test**, without a root and without complex numbers: bounds `q0 <= q <= q1` for `q = 1 / m5` and `E <= e1` give `L <= U` at a datum -/
theorem crude_hoelder {q E K P q0 q1 e1 K0 K1 P0 M S : ℝ} (h : (S * q ^ 2 + K * M * q + P) ^ 3 ≤ (M * q + K) * q ^ 3 * E) (h0 : 0 ≤ q0) (a0 : q0 ≤ q) (a1 : q ≤ q1) (hE0 : 0 ≤ E) (hE : E ≤ e1)
    (k0 : 0 ≤ K0) (hK0 : K0 ≤ K) (hK1 : K ≤ K1) (p0 : 0 ≤ P0) (hP : P0 ≤ P) (hM : 0 ≤ M) (hS : 0 ≤ S) :
    (S * q0 ^ 2 + K0 * M * q0 + P0) ^ 3 ≤ (M * q1 + K1) * q1 ^ 3 * e1 := by
  have hq : 0 ≤ q := h0.trans a0
  have hq1 : 0 ≤ q1 := hq.trans a1
  have l1 : S * q0 ^ 2 + K0 * M * q0 + P0 ≤ S * q ^ 2 + K * M * q + P := by
    have b1 : S * q0 ^ 2 ≤ S * q ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 a0 2) hS
    have b2 : K0 * M * q0 ≤ K * M * q := mul_le_mul (mul_le_mul_of_nonneg_right hK0 hM) a0 h0 (mul_nonneg (k0.trans hK0) hM)
    linarith
  have l0 : 0 ≤ S * q0 ^ 2 + K0 * M * q0 + P0 := by positivity
  have r1 : (M * q + K) * q ^ 3 * E ≤ (M * q1 + K1) * q1 ^ 3 * e1 := by
    have b1 : M * q + K ≤ M * q1 + K1 := add_le_add (mul_le_mul_of_nonneg_left a1 hM) hK1
    have b0 : 0 ≤ M * q + K := add_nonneg (mul_nonneg hM hq) (k0.trans hK0)
    have b2 : q ^ 3 ≤ q1 ^ 3 := pow_le_pow_left₀ hq a1 3
    exact mul_le_mul (mul_le_mul b1 b2 (by positivity) (b0.trans b1)) hE hE0 (mul_nonneg (b0.trans b1) (by positivity))
  exact ((pow_le_pow_left₀ l0 l1 3).trans h).trans r1

/-- the full Hoelder inequality of a datum in the form of `crude_hoelder`: `K = 1 + sg ^ 3`, `P = sg ^ 4 + sg ^ 3` -/
theorem hoel_of_datum (hN : RealNum x y s b2 b3 φ V t) : ((x + y + x * y) * (1 / φ) ^ 2 + (1 + (t + 1 / t) ^ 3) * (1 + x + y) * (1 / φ) + ((t + 1 / t) ^ 4 + (t + 1 / t) ^ 3)) ^ 3 ≤
    ((1 + x + y) * (1 / φ) + (1 + (t + 1 / t) ^ 3)) * (1 / φ) ^ 3 * (V / φ ^ 2) := hoelQ_of_V hN.φ_pos hN.hoel

end T2

end K40W
