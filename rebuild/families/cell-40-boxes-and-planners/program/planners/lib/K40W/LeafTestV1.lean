import K40W.LeafV1

set_option autoImplicit false

/-!
# `K40W.LeafTestV1` (k40Leaf1, 2026-12-23): the tests of a leaf

Step 4 of the Lean side of a leaf (cell 40), cubic chart. Every test is a statement about all points of the disc and ALL root letters that satisfy their equations (the evaluator proves such statements);
that the letters exist at a datum is proved here.
* `noU_of_region`, **`noU_of_T1`**, **`noU_of_B1`, `noU_of_B2`, `noU_of_B3`**: from the test to `NoU`;
* `d1v, d2v, d3v` (`D`), `s1v, s2v, s3v` (`S`), `qv` (`Q`): the quantities of ke1 for the signed cubes `g1, g2, g3` (`m1 = A1 = w1 = 1`);
* **`CubPt.vals`**: at a datum, for one sign pair, the last equation and a real `f = ± m5` with `Vals`: `D = x y N / f`, the rows of `lam` and the energy;
* form A (`1 / N`): `Vals.fA`, `Vals.EA1`, `EA2`, `EA3`; form B (`1 / D`): `Vals.fB`, `Vals.EB1`, `EB2`, `EB3`;
* `hoel_nonneg`: the Hoelder number in `q = ± 1 / f > 0`;
* `re_le`, `re_zero`: the terms of the combination of a test T2 at a datum.
-/

namespace K40W

open K40F K40COV

/-! ## 1. from the tests to `NoU` -/

section Tests

variable {c : Fin 6} {x y s : ℝ} {b2 b3 : Bool} {A2 A3 w2 w3 L α1 α2 α3 : ℂ} {D : Set ℂ}

/-- the region of the chart `c` at the unknown `u`, with the letters `κ, r` -/
structure Reg (c : Fin 6) (w2 w3 L u κ r : ℂ) : Prop where
  u_le : ‖u‖ ≤ 1
  hκ : wP c w2 w3 * κ = wQ c w2 w3
  hr : r ^ 3 = 1 + κ * u ^ 3
  r_re : 0 < r.re
  g_re : 1 / 2 ≤ (1 + κ * u ^ 3).re
  v_le : ‖L * r‖ ≤ 1

theorem noU_of_region (h : ∀ u ∈ D, ∀ κ r : ℂ, Reg c w2 w3 L u κ r → False) : NoU c x y s b2 b3 A2 A3 w2 w3 L D :=
  fun u hu κ r h1 h2 h3 h4 h5 h6 _ _ _ _ _ => h u hu κ r ⟨h1, h2, h3, h4, h5, h6⟩

/-- **test T1**: the last equation has no zero in the disc, for the four sign pairs -/
theorem noU_of_T1 (a1 : α1 ^ 2 * (A2 - A3) ^ 3 = 1) (a2 : α2 ^ 2 * (A3 - 1) ^ 3 = 1) (a3 : α3 ^ 2 * (1 - A2) ^ 3 = 1)
    (h : ∀ u ∈ D, ∀ κ r ρ1 ρ2 ρ3 : ℂ, Reg c w2 w3 L u κ r → ρ1 ^ 2 * (cX3 c u (L * r) ^ 2 - cX2 c u (L * r) ^ 2) ^ 3 = 1 →
      ρ2 ^ 2 * (cX1 c u (L * r) ^ 2 - cX3 c u (L * r) ^ 2) ^ 3 = 1 → ρ3 ^ 2 * (cX2 c u (L * r) ^ 2 - cX1 c u (L * r) ^ 2) ^ 3 = 1 →
      ∀ e2 e3 : Bool, T1val A2 A3 (cX1 c u (L * r)) (cX2 c u (L * r)) (cX3 c u (L * r)) α1 α2 α3 ρ1 ρ2 ρ3 e2 e3 ≠ 0) : NoU c x y s b2 b3 A2 A3 w2 w3 L D := by
  intro u hu κ r h1 h2 h3 h4 h5 h6 φ V t _ P
  obtain ⟨ρ1, ρ2, ρ3, r1, r2, r3⟩ := P.exists_rho
  obtain ⟨e2, e3, h0⟩ := P.T1 ⟨a1, a2, a3, r1, r2, r3⟩
  exact h u hu κ r ρ1 ρ2 ρ3 ⟨h1, h2, h3, h4, h5, h6⟩ r1 r2 r3 e2 e3 h0

/-- **test B1**: a branch point `X2 ^ 2 = X3 ^ 2` may lie in the disc -/
theorem noU_of_B1 (a1 : α1 ^ 2 * (A2 - A3) ^ 3 = 1) (a2 : α2 ^ 2 * (A3 - 1) ^ 3 = 1) (a3 : α3 ^ 2 * (1 - A2) ^ 3 = 1)
    (h : ∀ u ∈ D, ∀ κ r ρ2 ρ3 : ℂ, Reg c w2 w3 L u κ r → ρ2 ^ 2 * (cX1 c u (L * r) ^ 2 - cX3 c u (L * r) ^ 2) ^ 3 = 1 → ρ3 ^ 2 * (cX2 c u (L * r) ^ 2 - cX1 c u (L * r) ^ 2) ^ 3 = 1 →
      ∀ e : Bool, co1 A2 A3 (cX1 c u (L * r)) (cX2 c u (L * r)) (cX3 c u (L * r)) α1 ^ 2 - (co2 A2 A3 (cX1 c u (L * r)) (cX2 c u (L * r)) (cX3 c u (L * r)) α2 * ρ2 +
        sgn e * (co3 A2 A3 (cX1 c u (L * r)) (cX2 c u (L * r)) (cX3 c u (L * r)) α3 * ρ3)) ^ 2 * (cX3 c u (L * r) ^ 2 - cX2 c u (L * r) ^ 2) ^ 3 ≠ 0) :
    NoU c x y s b2 b3 A2 A3 w2 w3 L D := by
  intro u hu κ r h1 h2 h3 h4 h5 h6 φ V t _ P
  obtain ⟨-, ρ2, ρ3, -, r2, r3⟩ := P.exists_rho
  obtain ⟨e, h0⟩ := P.B1 a1 a2 a3 r2 r3
  exact h u hu κ r ρ2 ρ3 ⟨h1, h2, h3, h4, h5, h6⟩ r2 r3 e (sub_eq_zero.mpr h0)

/-- **test B2**: a branch point `X3 ^ 2 = X1 ^ 2` may lie in the disc -/
theorem noU_of_B2 (a1 : α1 ^ 2 * (A2 - A3) ^ 3 = 1) (a2 : α2 ^ 2 * (A3 - 1) ^ 3 = 1) (a3 : α3 ^ 2 * (1 - A2) ^ 3 = 1)
    (h : ∀ u ∈ D, ∀ κ r ρ1 ρ3 : ℂ, Reg c w2 w3 L u κ r → ρ1 ^ 2 * (cX3 c u (L * r) ^ 2 - cX2 c u (L * r) ^ 2) ^ 3 = 1 → ρ3 ^ 2 * (cX2 c u (L * r) ^ 2 - cX1 c u (L * r) ^ 2) ^ 3 = 1 →
      ∀ e : Bool, co2 A2 A3 (cX1 c u (L * r)) (cX2 c u (L * r)) (cX3 c u (L * r)) α2 ^ 2 - (co1 A2 A3 (cX1 c u (L * r)) (cX2 c u (L * r)) (cX3 c u (L * r)) α1 * ρ1 +
        sgn e * (co3 A2 A3 (cX1 c u (L * r)) (cX2 c u (L * r)) (cX3 c u (L * r)) α3 * ρ3)) ^ 2 * (cX1 c u (L * r) ^ 2 - cX3 c u (L * r) ^ 2) ^ 3 ≠ 0) :
    NoU c x y s b2 b3 A2 A3 w2 w3 L D := by
  intro u hu κ r h1 h2 h3 h4 h5 h6 φ V t _ P
  obtain ⟨ρ1, -, ρ3, r1, -, r3⟩ := P.exists_rho
  obtain ⟨e, h0⟩ := P.B2 a1 a2 a3 r1 r3
  exact h u hu κ r ρ1 ρ3 ⟨h1, h2, h3, h4, h5, h6⟩ r1 r3 e (sub_eq_zero.mpr h0)

/-- **test B3**: a branch point `X1 ^ 2 = X2 ^ 2` may lie in the disc -/
theorem noU_of_B3 (a1 : α1 ^ 2 * (A2 - A3) ^ 3 = 1) (a2 : α2 ^ 2 * (A3 - 1) ^ 3 = 1) (a3 : α3 ^ 2 * (1 - A2) ^ 3 = 1)
    (h : ∀ u ∈ D, ∀ κ r ρ1 ρ2 : ℂ, Reg c w2 w3 L u κ r → ρ1 ^ 2 * (cX3 c u (L * r) ^ 2 - cX2 c u (L * r) ^ 2) ^ 3 = 1 → ρ2 ^ 2 * (cX1 c u (L * r) ^ 2 - cX3 c u (L * r) ^ 2) ^ 3 = 1 →
      ∀ e : Bool, co3 A2 A3 (cX1 c u (L * r)) (cX2 c u (L * r)) (cX3 c u (L * r)) α3 ^ 2 - (co1 A2 A3 (cX1 c u (L * r)) (cX2 c u (L * r)) (cX3 c u (L * r)) α1 * ρ1 +
        sgn e * (co2 A2 A3 (cX1 c u (L * r)) (cX2 c u (L * r)) (cX3 c u (L * r)) α2 * ρ2)) ^ 2 * (cX2 c u (L * r) ^ 2 - cX1 c u (L * r) ^ 2) ^ 3 ≠ 0) :
    NoU c x y s b2 b3 A2 A3 w2 w3 L D := by
  intro u hu κ r h1 h2 h3 h4 h5 h6 φ V t _ P
  obtain ⟨ρ1, ρ2, -, r1, r2, -⟩ := P.exists_rho
  obtain ⟨e, h0⟩ := P.B3 a1 a2 a3 r1 r2
  exact h u hu κ r ρ1 ρ2 ⟨h1, h2, h3, h4, h5, h6⟩ r1 r2 e (sub_eq_zero.mpr h0)

end Tests

/-! ## 2. the values for the test T2 -/

/-- `D`, first form: `n3 t2 - n2 t3` -/
def d1v (x y A2 A3 w2 w3 X2 X3 : ℂ) : ℂ := y * A3 * (w2 * X2 ^ 3) - x * A2 * (w3 * X3 ^ 3)
/-- `D`, second form: `n1 t3 - n3 t1` -/
def d2v (y A3 w3 X1 X3 : ℂ) : ℂ := w3 * X3 ^ 3 - y * A3 * X1 ^ 3
/-- `D`, third form: `n2 t1 - n1 t2` -/
def d3v (x A2 w2 X1 X2 : ℂ) : ℂ := x * A2 * X1 ^ 3 - w2 * X2 ^ 3
/-- `S1 = m2 a3 G3 - m3 a2 G2` -/
def s1v (x y A2 A3 g2 g3 : ℂ) : ℂ := x * g3 * (1 - A2) - y * g2 * (A3 - 1)
/-- `S2 = m3 a1 G1 - m1 a3 G3` -/
def s2v (y A2 A3 g1 g3 : ℂ) : ℂ := y * g1 * (A2 - A3) - g3 * (1 - A2)
/-- `S3 = m1 a2 G2 - m2 a1 G1` -/
def s3v (x A2 A3 g1 g2 : ℂ) : ℂ := g2 * (A3 - 1) - x * g1 * (A2 - A3)
/-- `Q = sum ni ci` -/
def qv (x y A2 A3 c1 c2 c3 : ℂ) : ℂ := c1 + x * A2 * c2 + y * A3 * c3

/-- **what holds at a datum** for the signed cubes `g1, g2, g3` and the real number `f = ± m5` -/
structure Vals (x y A2 A3 w2 w3 X1 X2 X3 g1 g2 g3 : ℂ) (f V : ℝ) : Prop where
  D1 : (f : ℂ) * d1v x y A2 A3 w2 w3 X2 X3 = x * y * NN 1 A2 A3 g1 g2 g3
  D2 : (f : ℂ) * d2v y A3 w3 X1 X3 = x * y * NN 1 A2 A3 g1 g2 g3
  D3 : (f : ℂ) * d3v x A2 w2 X1 X2 = x * y * NN 1 A2 A3 g1 g2 g3
  E : ∃ th : ℂ, th = s1v x y A2 A3 g2 g3 + (f : ℂ) * X1 ^ 3 ∧ x * (A2 * th) = x * s2v y A2 A3 g1 g3 + (f : ℂ) * (w2 * X2 ^ 3) ∧
    y * (A3 * th) = y * s3v x A2 A3 g1 g2 + (f : ℂ) * (w3 * X3 ^ 3) ∧
    ∀ c1 c2 c3 : ℂ, X1 ^ 2 * c1 = 1 → X2 ^ 2 * c2 = 1 → X3 ^ 2 * c3 = 1 → (V : ℂ) = th ^ 2 * qv x y A2 A3 c1 c2 c3 ^ 3

/-- **the values at a datum**, for one sign pair and every choice of the root letters -/
theorem CubPt.vals {x y : ℝ} {A2 A3 w2 w3 X1 X2 X3 α1 α2 α3 ρ1 ρ2 ρ3 : ℂ} {φ V : ℝ} (P : CubPt x y A2 A3 w2 w3 X1 X2 X3 φ V) (Z : Roots A2 A3 X1 X2 X3 α1 α2 α3 ρ1 ρ2 ρ3) :
    ∃ (e2 e3 : Bool) (f : ℝ), (f = φ ∨ f = -φ) ∧ T1val A2 A3 X1 X2 X3 α1 α2 α3 ρ1 ρ2 ρ3 e2 e3 = 0 ∧
      Vals (x : ℂ) (y : ℂ) A2 A3 w2 w3 X1 X2 X3 (α1 * (X2 * X3) ^ 3 * ρ1) (sgn e2 * (α2 * (X3 * X1) ^ 3 * ρ2)) (sgn e3 * (α3 * (X1 * X2) ^ 3 * ρ3)) f V := by
  obtain ⟨e2, e3, f, hf, T⟩ := P.tests _ _ _ _ _ _ Z.a1 Z.a2 Z.a3 Z.r1 Z.r2 Z.r3
  refine ⟨e2, e3, f, hf, by rw [← RR_eq]; exact T.R, ?_⟩
  obtain ⟨-, F1, F2, F3, th, h1, h2, h3, h4⟩ := T
  refine ⟨?_, ?_, ?_, th, ?_, ?_, ?_, fun c1 c2 c3 i1 i2 i3 => ?_⟩
  · unfold d1v; linear_combination F1
  · unfold d2v; linear_combination F2
  · unfold d3v; linear_combination F3
  · unfold s1v; linear_combination h1
  · unfold s2v; linear_combination h2
  · unfold s3v; linear_combination h3
  · rw [h4 c1 c2 c3 i1 i2 i3, qv]; ring

section Vals

variable {x y A2 A3 w2 w3 X1 X2 X3 g1 g2 g3 : ℂ} {f V : ℝ}

/-- form A: `D / (x y N)` is the real number `1 / f` -/
theorem fA {d iN iM : ℂ} (hf : f ≠ 0) (h : (f : ℂ) * d = x * y * NN 1 A2 A3 g1 g2 g3) (hN : NN 1 A2 A3 g1 g2 g3 * iN = 1) (hM : x * y * iM = 1) : d * iN * iM = ((1 / f : ℝ) : ℂ) := by
  have hf' : (f : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf
  push_cast
  rw [eq_div_iff hf']
  linear_combination iN * iM * h + x * y * iM * hN + hM

/-- form B: `x y N / D` is the real number `f` -/
theorem fB {d iD : ℂ} (h : (f : ℂ) * d = x * y * NN 1 A2 A3 g1 g2 g3) (hD : d * iD = 1) : x * y * NN 1 A2 A3 g1 g2 g3 * iD = (f : ℂ) := by
  linear_combination (-iD) * h + (f : ℂ) * hD

variable {F c1 c2 c3 ix iy i2 i3 : ℂ}

/-- form A, row 1: `E ^ 3 / m5 ^ 2` -/
theorem Vals.EA1 (h : Vals x y A2 A3 w2 w3 X1 X2 X3 g1 g2 g3 f V) (hf : f ≠ 0) (hF : F = ((1 / f : ℝ) : ℂ)) (k1 : X1 ^ 2 * c1 = 1) (k2 : X2 ^ 2 * c2 = 1) (k3 : X3 ^ 2 * c3 = 1) :
    (s1v x y A2 A3 g2 g3 * F + X1 ^ 3) ^ 2 * qv x y A2 A3 c1 c2 c3 ^ 3 = ((V / f ^ 2 : ℝ) : ℂ) := by
  have hf' : (f : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf
  obtain ⟨th, h1, -, -, h4⟩ := h.E
  have e : s1v x y A2 A3 g2 g3 * F + X1 ^ 3 = th / (f : ℂ) := by rw [hF, h1]; push_cast; field_simp
  rw [e]; push_cast; rw [h4 c1 c2 c3 k1 k2 k3]; ring

/-- form A, row 2 -/
theorem Vals.EA2 (h : Vals x y A2 A3 w2 w3 X1 X2 X3 g1 g2 g3 f V) (hf : f ≠ 0) (hF : F = ((1 / f : ℝ) : ℂ)) (hx : x * ix = 1) (hA : A2 * i2 = 1) (k1 : X1 ^ 2 * c1 = 1)
    (k2 : X2 ^ 2 * c2 = 1) (k3 : X3 ^ 2 * c3 = 1) : ((s2v y A2 A3 g1 g3 * F + w2 * X2 ^ 3 * ix) * i2) ^ 2 * qv x y A2 A3 c1 c2 c3 ^ 3 = ((V / f ^ 2 : ℝ) : ℂ) := by
  have hf' : (f : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf
  obtain ⟨th, -, h2, -, h4⟩ := h.E
  have hF' : F * (f : ℂ) = 1 := by rw [hF]; push_cast; exact div_mul_cancel₀ _ hf'
  have e : (s2v y A2 A3 g1 g3 * F + w2 * X2 ^ 3 * ix) * i2 = th / (f : ℂ) := by
    rw [eq_div_iff hf']
    linear_combination (-(ix * i2)) * h2 + (s2v y A2 A3 g1 g3 * i2) * hF' + (A2 * i2 * th - i2 * s2v y A2 A3 g1 g3) * hx + th * hA
  rw [e]; push_cast; rw [h4 c1 c2 c3 k1 k2 k3]; ring

/-- form A, row 3 -/
theorem Vals.EA3 (h : Vals x y A2 A3 w2 w3 X1 X2 X3 g1 g2 g3 f V) (hf : f ≠ 0) (hF : F = ((1 / f : ℝ) : ℂ)) (hy : y * iy = 1) (hA : A3 * i3 = 1) (k1 : X1 ^ 2 * c1 = 1)
    (k2 : X2 ^ 2 * c2 = 1) (k3 : X3 ^ 2 * c3 = 1) : ((s3v x A2 A3 g1 g2 * F + w3 * X3 ^ 3 * iy) * i3) ^ 2 * qv x y A2 A3 c1 c2 c3 ^ 3 = ((V / f ^ 2 : ℝ) : ℂ) := by
  have hf' : (f : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf
  obtain ⟨th, -, -, h3, h4⟩ := h.E
  have hF' : F * (f : ℂ) = 1 := by rw [hF]; push_cast; exact div_mul_cancel₀ _ hf'
  have e : (s3v x A2 A3 g1 g2 * F + w3 * X3 ^ 3 * iy) * i3 = th / (f : ℂ) := by
    rw [eq_div_iff hf']
    linear_combination (-(iy * i3)) * h3 + (s3v x A2 A3 g1 g2 * i3) * hF' + (A3 * i3 * th - i3 * s3v x A2 A3 g1 g2) * hy + th * hA
  rw [e]; push_cast; rw [h4 c1 c2 c3 k1 k2 k3]; ring

/-- form B, row 1: the energy cubed -/
theorem Vals.EB1 (h : Vals x y A2 A3 w2 w3 X1 X2 X3 g1 g2 g3 f V) (hF : F = (f : ℂ)) (k1 : X1 ^ 2 * c1 = 1) (k2 : X2 ^ 2 * c2 = 1) (k3 : X3 ^ 2 * c3 = 1) :
    (s1v x y A2 A3 g2 g3 + F * X1 ^ 3) ^ 2 * qv x y A2 A3 c1 c2 c3 ^ 3 = (V : ℂ) := by
  obtain ⟨th, h1, -, -, h4⟩ := h.E
  rw [hF, ← h1, h4 c1 c2 c3 k1 k2 k3]

/-- form B, row 2 -/
theorem Vals.EB2 (h : Vals x y A2 A3 w2 w3 X1 X2 X3 g1 g2 g3 f V) (hF : F = (f : ℂ)) (hx : x * ix = 1) (hA : A2 * i2 = 1) (k1 : X1 ^ 2 * c1 = 1) (k2 : X2 ^ 2 * c2 = 1)
    (k3 : X3 ^ 2 * c3 = 1) : ((s2v y A2 A3 g1 g3 + F * (w2 * X2 ^ 3) * ix) * i2) ^ 2 * qv x y A2 A3 c1 c2 c3 ^ 3 = (V : ℂ) := by
  obtain ⟨th, -, h2, -, h4⟩ := h.E
  have e : (s2v y A2 A3 g1 g3 + F * (w2 * X2 ^ 3) * ix) * i2 = th := by
    rw [hF]; linear_combination (-(ix * i2)) * h2 + (A2 * i2 * th - i2 * s2v y A2 A3 g1 g3) * hx + th * hA
  rw [e, h4 c1 c2 c3 k1 k2 k3]

/-- form B, row 3 -/
theorem Vals.EB3 (h : Vals x y A2 A3 w2 w3 X1 X2 X3 g1 g2 g3 f V) (hF : F = (f : ℂ)) (hy : y * iy = 1) (hA : A3 * i3 = 1) (k1 : X1 ^ 2 * c1 = 1) (k2 : X2 ^ 2 * c2 = 1)
    (k3 : X3 ^ 2 * c3 = 1) : ((s3v x A2 A3 g1 g2 + F * (w3 * X3 ^ 3) * iy) * i3) ^ 2 * qv x y A2 A3 c1 c2 c3 ^ 3 = (V : ℂ) := by
  obtain ⟨th, -, -, h3, h4⟩ := h.E
  have e : (s3v x A2 A3 g1 g2 + F * (w3 * X3 ^ 3) * iy) * i3 = th := by
    rw [hF]; linear_combination (-(iy * i3)) * h3 + (A3 * i3 * th - i3 * s3v x A2 A3 g1 g2) * hy + th * hA
  rw [e, h4 c1 c2 c3 k1 k2 k3]

end Vals

/-! ## 3. the combination -/

/-- a term of the combination that is a real number `>= 0` at a datum -/
theorem re_le {v τ : ℂ} {p : ℝ} (hv : v = (p : ℂ)) (hp : 0 ≤ p) (hτ : τ.re ≤ 0) : (τ * v).re ≤ 0 := by
  rw [hv, Complex.re_mul_ofReal]; exact mul_nonpos_of_nonpos_of_nonneg hτ hp

/-- a term that is a real number of unknown sign at a datum -/
theorem re_zero {v τ : ℂ} {p : ℝ} (hv : v = (p : ℂ)) (hτ : τ.re = 0) : (τ * v).re = 0 := by
  rw [hv, Complex.re_mul_ofReal, hτ, zero_mul]

/-- a multiple of the last equation -/
theorem re_null {v τ : ℂ} (hv : v = 0) : (τ * v).re = 0 := by rw [hv, mul_zero, Complex.zero_re]

/-- the Hoelder number in complex letters: `q` for `1 / m5`, `E` for `E ^ 3 / m5 ^ 2`, `K = 1 + sg ^ 3`, `P = sg ^ 4 + sg ^ 3` -/
def hh (x y q E K P : ℂ) : ℂ := ((1 + x + y) * q + K) * q ^ 3 * E - ((x + y + x * y) * q ^ 2 + K * (1 + x + y) * q + P) ^ 3

/-- **the Hoelder number is real and not negative at a datum** -/
theorem hoel_nonneg {x y φ V t : ℝ} (hφ : 0 < φ) (h : HoelV x y φ V t) {q E K P sg : ℂ} (hq : q = ((1 / φ : ℝ) : ℂ)) (hE : E = ((V / φ ^ 2 : ℝ) : ℂ)) (hs : sg = ((t + 1 / t : ℝ) : ℂ))
    (hK : K = 1 + sg ^ 3) (hP : P = sg ^ 4 + sg ^ 3) : ∃ p : ℝ, 0 ≤ p ∧ hh (x : ℂ) (y : ℂ) q E K P = (p : ℂ) := by
  have k := hoelQ_of_V hφ h
  unfold HoelQ at k
  refine ⟨_, sub_nonneg.mpr k, ?_⟩
  rw [hh, hq, hE, hK, hP, hs]
  push_cast
  ring

end K40W
