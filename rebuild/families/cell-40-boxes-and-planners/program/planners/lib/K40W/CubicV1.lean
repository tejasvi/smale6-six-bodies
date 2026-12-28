import K40W.CubAlgV1
import K40W.ShapeV1
import K40W.FoldRelV1

set_option autoImplicit false

/-!
# `K40W.CubicV1` (k40Leaf1, 2026-12-23): every datum in the cubic chart

Step 3 of the Lean side of a leaf (cell 40), second chart, over the complex numbers. Conventions of the count program ke1 (cell40lead3).
* `CubTests`: what holds at a datum for the signed cubes `g1, g2, g3` made of root letters: the row `RR = 0`, and with one real number `f = ± m5` the three forms of the light mass, the three
  forms of the multiplier `th` and the energy `V = th ^ 2 Q ^ 3`. (The common sign of the cubes is not fixed, so `f` has either sign.)
* **`Cub.tests`**: `g1 = α1 (X2 X3) ^ 3 ρ1`, `g2 = e2 α2 (X3 X1) ^ 3 ρ2`, `g3 = e3 α3 (X1 X2) ^ 3 ρ3` for one of the four sign pairs `e2, e3` and every choice of the root letters;
* `exists_cub`: the letters `X` of relations of any scale;
* `CubPt`: a datum over masses `1, x, y` at a point `X1 : X2 : X3` of the cubic `X1 ^ 3 + w2 X2 ^ 3 + w3 X3 ^ 3 = 0`;
  field `fold`: the relations of the datum and its first order over the dual numbers (`CubDual`), for the fold test T3;
* **`WDat.cubic`**: every `WDat` gives such a point, with every scale;
* **`WDat.cubic_chart`**: the six charts of ke1 (largest `|X|` at `p`, cube root at `j`, unknown `u = X_q`, `‖u‖ <= 1`).
-/

namespace K40W

open K40F K40COV RGC.K40B.Chart

theorem sgn_mul (a b : Bool) : sgn a * sgn b = sgn (a == b) := by cases a <;> cases b <;> simp [sgn]

/-! ## 1. the tests at a point of the cubic -/

/-- **what holds at a datum** for the signed cubes `g1, g2, g3` and a real number `f = ± m5` -/
structure CubTests (m1 m2 m3 A1 A2 A3 w1 w2 w3 X1 X2 X3 g1 g2 g3 : ℂ) (f V : ℝ) : Prop where
  R : RR A1 A2 A3 X1 X2 X3 g1 g2 g3 = 0
  F1 : (f : ℂ) * (m3 * A3 * (w2 * X2 ^ 3) - m2 * A2 * (w3 * X3 ^ 3)) = m1 * m2 * m3 * NN A1 A2 A3 g1 g2 g3
  F2 : (f : ℂ) * (m1 * A1 * (w3 * X3 ^ 3) - m3 * A3 * (w1 * X1 ^ 3)) = m1 * m2 * m3 * NN A1 A2 A3 g1 g2 g3
  F3 : (f : ℂ) * (m2 * A2 * (w1 * X1 ^ 3) - m1 * A1 * (w2 * X2 ^ 3)) = m1 * m2 * m3 * NN A1 A2 A3 g1 g2 g3
  E : ∃ th : ℂ, m1 * (A1 * th) = m1 * (m2 * g3 * (A1 - A2) - m3 * g2 * (A3 - A1)) + (f : ℂ) * (w1 * X1 ^ 3) ∧
    m2 * (A2 * th) = m2 * (m3 * g1 * (A2 - A3) - m1 * g3 * (A1 - A2)) + (f : ℂ) * (w2 * X2 ^ 3) ∧
    m3 * (A3 * th) = m3 * (m1 * g2 * (A3 - A1) - m2 * g1 * (A2 - A3)) + (f : ℂ) * (w3 * X3 ^ 3) ∧
    ∀ c1 c2 c3 : ℂ, X1 ^ 2 * c1 = 1 → X2 ^ 2 * c2 = 1 → X3 ^ 2 * c3 = 1 → (V : ℂ) = th ^ 2 * (m1 * A1 * c1 + m2 * A2 * c2 + m3 * A3 * c3) ^ 3

section Cx

variable {m1 m2 m3 A1 A2 A3 w1 w2 w3 X1 X2 X3 c1 c2 c3 G1 G2 G3 t1 t2 t3 th : ℂ} {φ V : ℝ}

theorem inv_unique {X c d : ℂ} (h : X ^ 2 * c = 1) (h' : X ^ 2 * d = 1) : d = c := by linear_combination c * h' - d * h

/-- **the relations at a point of the cubic give the tests**, for every choice of the root letters -/
theorem Cub.tests (h : Cub m1 m2 m3 A1 A2 A3 w1 w2 w3 X1 X2 X3 c1 c2 c3 G1 G2 G3 t1 t2 t3 (φ : ℂ) th (V : ℂ)) {α1 α2 α3 ρ1 ρ2 ρ3 : ℂ}
    (a1 : α1 ^ 2 * (A2 - A3) ^ 3 = 1) (a2 : α2 ^ 2 * (A3 - A1) ^ 3 = 1) (a3 : α3 ^ 2 * (A1 - A2) ^ 3 = 1) (r1 : ρ1 ^ 2 * (X3 ^ 2 - X2 ^ 2) ^ 3 = 1)
    (r2 : ρ2 ^ 2 * (X1 ^ 2 - X3 ^ 2) ^ 3 = 1) (r3 : ρ3 ^ 2 * (X2 ^ 2 - X1 ^ 2) ^ 3 = 1) :
    ∃ (e2 e3 : Bool) (f : ℝ), (f = φ ∨ f = -φ) ∧
      CubTests m1 m2 m3 A1 A2 A3 w1 w2 w3 X1 X2 X3 (α1 * (X2 * X3) ^ 3 * ρ1) (sgn e2 * (α2 * (X3 * X1) ^ 3 * ρ2)) (sgn e3 * (α3 * (X1 * X2) ^ 3 * ρ3)) f V := by
  obtain ⟨s1, h1⟩ := eq_sgn_of_sq (G_letters h.g1' a1 r1)
  obtain ⟨s2, h2⟩ := eq_sgn_of_sq (G_letters h.g2' a2 r2)
  obtain ⟨s3, h3⟩ := eq_sgn_of_sq (G_letters h.g3' a3 r3)
  -- the common sign
  have k1 : sgn s1 * G1 = α1 * (X2 * X3) ^ 3 * ρ1 := by rw [h1]; linear_combination (α1 * (X2 * X3) ^ 3 * ρ1) * sgn_sq s1
  have k2 : sgn s1 * G2 = sgn (s1 == s2) * (α2 * (X3 * X1) ^ 3 * ρ2) := by rw [h2, ← sgn_mul]; ring
  have k3 : sgn s1 * G3 = sgn (s1 == s3) * (α3 * (X1 * X2) ^ 3 * ρ3) := by rw [h3, ← sgn_mul]; ring
  obtain ⟨f, hf, hf'⟩ : ∃ f : ℝ, (f = φ ∨ f = -φ) ∧ (f : ℂ) = sgn s1 * (φ : ℂ) := by
    cases s1
    · exact ⟨-φ, Or.inr rfl, by simp [sgn]⟩
    · exact ⟨φ, Or.inl rfl, by simp [sgn]⟩
  refine ⟨s1 == s2, s1 == s3, f, hf, ?_⟩
  rw [← k1, ← k2, ← k3]
  have hs := sgn_sq s1
  have F1 := h.rel.F1; have F2 := h.rel.F2; have F3 := h.rel.F3
  have h1' := h.rel.th1; have h2' := h.rel.th2; have h3' := h.rel.th3
  rw [h.e2, h.e3] at F1; rw [h.e1, h.e3] at F2; rw [h.e1, h.e2] at F3
  rw [h.e1] at h1'; rw [h.e2] at h2'; rw [h.e3] at h3'
  unfold NN at F1 F2 F3
  refine ⟨?_, ?_, ?_, ?_, sgn s1 * th, ?_, ?_, ?_, fun d1 d2 d3 i1 i2 i3 => ?_⟩
  · have := h.RR0; unfold RR at this ⊢; linear_combination sgn s1 * this
  · rw [hf']; unfold NN; linear_combination sgn s1 * F1
  · rw [hf']; unfold NN; linear_combination sgn s1 * F2
  · rw [hf']; unfold NN; linear_combination sgn s1 * F3
  · rw [hf']; linear_combination sgn s1 * h1'
  · rw [hf']; linear_combination sgn s1 * h2'
  · rw [hf']; linear_combination sgn s1 * h3'
  · rw [inv_unique h.x1 i1, inv_unique h.x2 i2, inv_unique h.x3 i3, h.rel.E, mul_pow, hs, one_mul]

/-- **the letters `X`** of relations of any scale: `Xi ^ 2 ci = 1`, `ti = wi Xi ^ 3` -/
theorem exists_cub (r : Rel m1 m2 m3 A1 A2 A3 c1 c2 c3 G1 G2 G3 t1 t2 t3 (φ : ℂ) th (V : ℂ)) (h1 : m1 ≠ 0) (h2 : m2 ≠ 0) (h3 : m3 ≠ 0) (k1 : A1 * w1 ^ 2 = m1 ^ 2)
    (k2 : A2 * w2 ^ 2 = m2 ^ 2) (k3 : A3 * w3 ^ 2 = m3 ^ 2) :
    ∃ X1 X2 X3 : ℂ, X1 ≠ 0 ∧ X2 ≠ 0 ∧ X3 ≠ 0 ∧ Cub m1 m2 m3 A1 A2 A3 w1 w2 w3 X1 X2 X3 c1 c2 c3 G1 G2 G3 t1 t2 t3 (φ : ℂ) th (V : ℂ) := by
  have one {m A w c t : ℂ} (hm : m ≠ 0) (k : A * w ^ 2 = m ^ 2) (s : t ^ 2 * (A * c ^ 3) = m ^ 2) : ∃ X : ℂ, X ≠ 0 ∧ X ^ 2 * c = 1 ∧ t = w * X ^ 3 := by
    have hc := c_ne s hm
    have hA : A ≠ 0 := fun h0 => by rw [h0, zero_mul] at k; exact pow_ne_zero 2 hm k.symm
    obtain ⟨Y, hY⟩ := IsAlgClosed.exists_pow_nat_eq (c⁻¹) (n := 2) (by norm_num)
    have hYc : Y ^ 2 * c = 1 := by rw [hY, inv_mul_cancel₀ hc]
    have hY0 : Y ≠ 0 := fun h0 => by rw [h0] at hYc; norm_num at hYc
    obtain ⟨u, hu⟩ := eq_sgn_of_sq (a := t) (b := w * Y ^ 3) (by
      refine mul_left_cancel₀ hA ?_
      have e : (Y ^ 2 * c) ^ 3 = 1 := by rw [hYc, one_pow]
      linear_combination (Y ^ 6) * s - (A * t ^ 2) * e - Y ^ 6 * k)
    have hu3 : sgn u ^ 3 = sgn u := by linear_combination sgn u * sgn_sq u
    have hun : sgn u ≠ 0 := fun h0 => by have := sgn_sq u; rw [h0] at this; norm_num at this
    refine ⟨sgn u * Y, mul_ne_zero hun hY0, ?_, ?_⟩
    · rw [mul_pow, sgn_sq, one_mul, hYc]
    · rw [mul_pow, hu3, hu]; ring
  obtain ⟨X1, n1, x1, e1⟩ := one h1 k1 r.s1
  obtain ⟨X2, n2, x2, e2⟩ := one h2 k2 r.s2
  obtain ⟨X3, n3, x3, e3⟩ := one h3 k3 r.s3
  exact ⟨X1, X2, X3, n1, n2, n3, r, x1, x2, x3, e1, e2, e3⟩

end Cx

/-! ## 2. a datum at a point of the cubic -/

/-- **a datum over the masses `1, x, y`** at the point `X1 : X2 : X3` of the cubic -/
structure CubPt (x y : ℝ) (A2 A3 w2 w3 X1 X2 X3 : ℂ) (φ V : ℝ) : Prop where
  n1 : X1 ≠ 0
  n2 : X2 ≠ 0
  n3 : X3 ≠ 0
  cub : X1 ^ 3 + w2 * X2 ^ 3 + w3 * X3 ^ 3 = 0
  d1 : X3 ^ 2 - X2 ^ 2 ≠ 0
  d2 : X1 ^ 2 - X3 ^ 2 ≠ 0
  d3 : X2 ^ 2 - X1 ^ 2 ≠ 0
  tests : ∀ α1 α2 α3 ρ1 ρ2 ρ3 : ℂ, α1 ^ 2 * (A2 - A3) ^ 3 = 1 → α2 ^ 2 * (A3 - 1) ^ 3 = 1 → α3 ^ 2 * (1 - A2) ^ 3 = 1 → ρ1 ^ 2 * (X3 ^ 2 - X2 ^ 2) ^ 3 = 1 →
    ρ2 ^ 2 * (X1 ^ 2 - X3 ^ 2) ^ 3 = 1 → ρ3 ^ 2 * (X2 ^ 2 - X1 ^ 2) ^ 3 = 1 → ∃ (e2 e3 : Bool) (f : ℝ), (f = φ ∨ f = -φ) ∧
      CubTests 1 (x : ℂ) (y : ℂ) 1 A2 A3 1 w2 w3 X1 X2 X3 (α1 * (X2 * X3) ^ 3 * ρ1) (sgn e2 * (α2 * (X3 * X1) ^ 3 * ρ2)) (sgn e3 * (α3 * (X1 * X2) ^ 3 * ρ3)) f V
  fold : ∃ (c1 c2 c3 G1 G2 G3 t1 t2 t3 th : ℂ), Cub 1 (x : ℂ) (y : ℂ) 1 A2 A3 1 w2 w3 X1 X2 X3 c1 c2 c3 G1 G2 G3 t1 t2 t3 (φ : ℂ) th (V : ℂ) ∧
    ∃ (A2' A3' w2' w3' X1' X2' X3' c1' c2' c3' G1' G2' G3' t1' t2' t3' th' V' : DualNumber ℂ),
      CubDual x y φ A2 A3 w2 w3 X1 X2 X3 G1 G2 G3 A2' A3' w2' w3' X1' X2' X3' c1' c2' c3' G1' G2' G3' t1' t2' t3' th' V'

/-- a cube of an edge is not 0 in the letters `X` -/
theorem d_ne {G a X Y : ℂ} (h : G ^ 2 * (a * (Y ^ 2 - X ^ 2)) ^ 3 = ((X * Y) ^ 3) ^ 2) (hX : X ≠ 0) (hY : Y ≠ 0) : Y ^ 2 - X ^ 2 ≠ 0 := fun h0 => by
  rw [h0] at h
  exact pow_ne_zero 2 (pow_ne_zero 3 (mul_ne_zero hX hY)) (by rw [← h]; ring)

/-- **every datum gives a point of the cubic**, with every scale -/
theorem WDat.cubic {x y s : ℝ} {b2 b3 : Bool} {w2 w3 : ℂ} {r : RedN ℂ} (h : WDat x y s b2 b3 w2 w3 r) (hx : 0 < x) (hy : 0 < y) :
    ∃ φ V t : ℝ, 0 < φ ∧ 0 < V ∧ 1 < t ∧ SLink s t b2 b3 ∧ HoelV x y φ V t ∧
      ∃ X1 X2 X3 : ℂ, X1 ≠ 0 ∧ X2 ≠ 0 ∧ X3 ≠ 0 ∧ ∀ σ : ℂ, σ ≠ 0 → CubPt x y r.N r.F w2 w3 (σ * X1) (σ * X2) (σ * X3) φ V := by
  obtain ⟨φ, V, t, c1, c2, c3, G1, G2, G3, t1, t2, t3, th, hφ, hV, ht, hl, hH, R, -, A2', A3', c1', c2', c3', G1', G2', G3', t1', t2', t3', th', V', D⟩ := h.rel_dual hx hy
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hy' : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have k2 : r.N * w2 ^ 2 = (x : ℂ) ^ 2 := by rw [h.hN, div_mul_cancel₀ _ (pow_ne_zero 2 h.rows.w2_ne)]
  have k3 : r.F * w3 ^ 2 = (y : ℂ) ^ 2 := by rw [h.hF, div_mul_cancel₀ _ (pow_ne_zero 2 h.rows.w3_ne)]
  obtain ⟨X1, X2, X3, n1, n2, n3, C⟩ := exists_cub (w1 := 1) R one_ne_zero hx' hy' (by ring) k2 k3
  obtain ⟨w2', w3', X1', X2', X3', E⟩ := cub_dual hx' hy' C k2 k3 D
  refine ⟨φ, V, t, hφ, hV, ht, hl, hH, X1, X2, X3, n1, n2, n3, fun σ hσ => ?_⟩
  have S := C.scale (ρ := σ⁻¹) (σ := σ) (inv_mul_cancel₀ hσ)
  have m1 := mul_ne_zero hσ n1; have m2 := mul_ne_zero hσ n2; have m3 := mul_ne_zero hσ n3
  refine ⟨m1, m2, m3, by linear_combination S.cub, d_ne S.g1' m2 m3, d_ne S.g2' m3 m1, d_ne S.g3' m1 m2, ?_, ?_⟩
  · intro α1 α2 α3 ρ1 ρ2 ρ3 a1 a2 a3 r1 r2 r3
    exact S.tests a1 a2 a3 r1 r2 r3
  · obtain ⟨X1'', X2'', X3'', c1'', c2'', c3'', G1'', G2'', G3'', t1'', t2'', t3'', th'', F⟩ := E.scale hσ
    exact ⟨_, _, _, _, _, _, _, _, _, _, S, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, F⟩

/-! ## 3. the six charts -/

theorem norm_om : ‖om‖ = 1 := by
  have h := congrArg norm om_cube
  rw [norm_pow, norm_one] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp h

/-- **one chart**: the largest `|X|` is 1 (at `p`), the unknown is `u = X_q`, `v = X_j` comes from the cube root letter `c`, `c ^ 3 = 1 + κ u ^ 3`; `L` is any cube root of `- wp / wj` -/
def CChart (Q : ℂ → ℂ → Prop) (wp wq wj : ℂ) : Prop :=
  ∀ L κ : ℂ, L ^ 3 * wj = -wp → wp * κ = wq → ∃ (u c : ℂ) (m : Fin 3), ‖u‖ ≤ 1 ∧ c ^ 3 = 1 + κ * u ^ 3 ∧ 0 < c.re ∧ 1 / 2 ≤ (1 + κ * u ^ 3).re ∧ ‖L * c‖ ≤ 1 ∧
    Q u (om ^ (m : ℕ) * (L * c))

theorem cchart_of {Q : ℂ → ℂ → Prop} {wp wq wj u v : ℂ} (h : wp + wq * u ^ 3 + wj * v ^ 3 = 0) (hp : wp ≠ 0) (hj : wj ≠ 0) (hn : ‖wq * u ^ 3‖ ≤ ‖wj * v ^ 3‖) (hu : ‖u‖ ≤ 1)
    (hv : ‖v‖ ≤ 1) (hQ : Q u v) : CChart Q wp wq wj := by
  intro L κ hL hκ
  obtain ⟨c, m, h1, h2, h3, h4⟩ := cubic_letter h hp hj hκ hL hn
  refine ⟨u, c, m, hu, h1, h2, h3, ?_, ?_⟩
  · rw [h4, norm_mul, norm_pow, norm_om, one_pow, one_mul] at hv; exact hv
  · rw [← h4]; exact hQ

/-- `‖a / b‖ <= 1` -/
theorem ratio_le {a b : ℂ} (hb : b ≠ 0) (h : ‖a‖ ≤ ‖b‖) : ‖b⁻¹ * a‖ ≤ 1 := by
  rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr hb), mul_one]; exact h

/-- **every datum is in one of the six cubic charts** -/
theorem WDat.cubic_chart {x y s : ℝ} {b2 b3 : Bool} {w2 w3 : ℂ} {r : RedN ℂ} (h : WDat x y s b2 b3 w2 w3 r) (hx : 0 < x) (hy : 0 < y) :
    ∃ φ V t : ℝ, 0 < φ ∧ 0 < V ∧ 1 < t ∧ SLink s t b2 b3 ∧ HoelV x y φ V t ∧
      ((CChart (fun u v => CubPt x y r.N r.F w2 w3 1 v u φ V) 1 w3 w2 ∨ CChart (fun u v => CubPt x y r.N r.F w2 w3 1 u v φ V) 1 w2 w3) ∨
        (CChart (fun u v => CubPt x y r.N r.F w2 w3 u 1 v φ V) w2 1 w3 ∨ CChart (fun u v => CubPt x y r.N r.F w2 w3 v 1 u φ V) w2 w3 1) ∨
        (CChart (fun u v => CubPt x y r.N r.F w2 w3 v u 1 φ V) w3 w2 1 ∨ CChart (fun u v => CubPt x y r.N r.F w2 w3 u v 1 φ V) w3 1 w2)) := by
  obtain ⟨φ, V, t, hφ, hV, ht, hl, hH, X1, X2, X3, n1, n2, n3, hP⟩ := h.cubic hx hy
  have q2 := h.rows.w2_ne
  have q3 := h.rows.w3_ne
  refine ⟨φ, V, t, hφ, hV, ht, hl, hH, ?_⟩
  -- the largest `X`
  have big : (‖X2‖ ≤ ‖X1‖ ∧ ‖X3‖ ≤ ‖X1‖) ∨ (‖X1‖ ≤ ‖X2‖ ∧ ‖X3‖ ≤ ‖X2‖) ∨ (‖X1‖ ≤ ‖X3‖ ∧ ‖X2‖ ≤ ‖X3‖) := by
    rcases le_total ‖X1‖ ‖X2‖ with a | a
    · rcases le_total ‖X2‖ ‖X3‖ with b | b
      · exact Or.inr (Or.inr ⟨a.trans b, b⟩)
      · exact Or.inr (Or.inl ⟨a, b⟩)
    · rcases le_total ‖X1‖ ‖X3‖ with b | b
      · exact Or.inr (Or.inr ⟨b, a.trans b⟩)
      · exact Or.inl ⟨a, b⟩
  rcases big with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · have P := hP X1⁻¹ (inv_ne_zero n1)
    rw [inv_mul_cancel₀ n1] at P
    have k := P.cub
    rcases le_total ‖w2 * (X1⁻¹ * X2) ^ 3‖ ‖w3 * (X1⁻¹ * X3) ^ 3‖ with c | c
    · exact Or.inl (Or.inr (cchart_of (Q := fun u v => CubPt x y r.N r.F w2 w3 1 u v φ V) (by linear_combination k) one_ne_zero q3 c (ratio_le n1 a) (ratio_le n1 b) P))
    · exact Or.inl (Or.inl (cchart_of (Q := fun u v => CubPt x y r.N r.F w2 w3 1 v u φ V) (by linear_combination k) one_ne_zero q2 c (ratio_le n1 b) (ratio_le n1 a) P))
  · have P := hP X2⁻¹ (inv_ne_zero n2)
    rw [inv_mul_cancel₀ n2] at P
    have k := P.cub
    rcases le_total ‖1 * (X2⁻¹ * X1) ^ 3‖ ‖w3 * (X2⁻¹ * X3) ^ 3‖ with c | c
    · exact Or.inr (Or.inl (Or.inl (cchart_of (Q := fun u v => CubPt x y r.N r.F w2 w3 u 1 v φ V) (by linear_combination k) q2 q3 c (ratio_le n2 a) (ratio_le n2 b) P)))
    · exact Or.inr (Or.inl (Or.inr (cchart_of (Q := fun u v => CubPt x y r.N r.F w2 w3 v 1 u φ V) (by linear_combination k) q2 one_ne_zero c (ratio_le n2 b) (ratio_le n2 a) P)))
  · have P := hP X3⁻¹ (inv_ne_zero n3)
    rw [inv_mul_cancel₀ n3] at P
    have k := P.cub
    rcases le_total ‖w2 * (X3⁻¹ * X2) ^ 3‖ ‖1 * (X3⁻¹ * X1) ^ 3‖ with c | c
    · exact Or.inr (Or.inr (Or.inl (cchart_of (Q := fun u v => CubPt x y r.N r.F w2 w3 v u 1 φ V) (by linear_combination k) q3 one_ne_zero c (ratio_le n3 b) (ratio_le n3 a) P)))
    · exact Or.inr (Or.inr (Or.inr (cchart_of (Q := fun u v => CubPt x y r.N r.F w2 w3 u v 1 φ V) (by linear_combination k) q3 q2 c (ratio_le n3 a) (ratio_le n3 b) P)))

end K40W
