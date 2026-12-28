import K40W.CubicV1

set_option autoImplicit false

/-!
# `K40W.LeafV1` (k40Leaf1, 2026-12-23): the statement of a leaf, and its tests

Step 4 of the Lean side of a leaf (cell 40), cubic chart. The numbering of the charts is the one of ke1 (`chart / 3 = 0 .. 5`).
* `cX1, cX2, cX3`: the point `X1 : X2 : X3` of a chart from the unknown `u` and the third letter `v`; `wP, wQ, wJ`: the coefficients of the cubic at `p, q, j`;
* `RealNum`: the real numbers of a datum (`φ = m5`, energy `V`, `t` with the full Hoelder inequality);
* **`NoU`**: no datum at one parameter point with the unknown in a set `D`; `NoU.mono`, `NoU.iUnion`, `NoU.of_cover`;
* **`no_wdat_of_noU`**: `NoU` on the unit disc for the six charts and the three cube roots `L` excludes every `WDat` at this parameter point;
* tests: `noU_of_region` (the disc lies outside the region of the chart); **`noU_of_T1`** (the row `RR` is not 0 for the four sign pairs);
  **`noU_of_B1`, `noU_of_B2`, `noU_of_B3`**: the same with the root letter `ρk` eliminated, regular where `dk = 0` (branch point in the disc), two sign cases;
* values for the test T2: `CubTests.fA1 ..` (`1 / m5`), `CubTests.bA1 ..` (`lam / m5`), `CubTests.fB1 ..` (`m5`), `CubTests.bB1 ..` (`lam`), and `CubTests.EA`, `CubTests.EB` (the energy);
* **`T2_le`**: the combination of a test T2 is not positive at a datum.
-/

namespace K40W

open K40F K40COV

/-! ## 1. the charts -/

/-- the letter `X1` of the chart `c` -/
def cX1 {K : Type} [One K] (c : Fin 6) (u v : K) : K := ![1, 1, u, v, v, u] c
/-- the letter `X2` of the chart `c` -/
def cX2 {K : Type} [One K] (c : Fin 6) (u v : K) : K := ![v, u, 1, 1, u, v] c
/-- the letter `X3` of the chart `c` -/
def cX3 {K : Type} [One K] (c : Fin 6) (u v : K) : K := ![u, v, v, u, 1, 1] c

/-- the coefficient of the cubic at the largest letter -/
def wP {K : Type} [One K] (c : Fin 6) (w2 w3 : K) : K := ![1, 1, w2, w2, w3, w3] c
/-- the coefficient at the unknown -/
def wQ {K : Type} [One K] (c : Fin 6) (w2 w3 : K) : K := ![w3, w2, 1, w3, w2, 1] c
/-- the coefficient at the letter from the cube root -/
def wJ {K : Type} [One K] (c : Fin 6) (w2 w3 : K) : K := ![w2, w3, w3, 1, 1, w2] c

/-- a datum at a point of the chart `c` -/
def CubAt (c : Fin 6) (x y : ℝ) (A2 A3 w2 w3 u v : ℂ) (φ V : ℝ) : Prop := CubPt x y A2 A3 w2 w3 (cX1 c u v) (cX2 c u v) (cX3 c u v) φ V

/-- the real numbers of a datum -/
structure RealNum (x y s : ℝ) (b2 b3 : Bool) (φ V t : ℝ) : Prop where
  φ_pos : 0 < φ
  V_pos : 0 < V
  t_gt : 1 < t
  link : SLink s t b2 b3
  hoel : HoelV x y φ V t

/-- **every datum is in one of the six charts** (`WDat.cubic_chart` in one line) -/
theorem WDat.chart {x y s : ℝ} {b2 b3 : Bool} {w2 w3 : ℂ} {r : RedN ℂ} (h : WDat x y s b2 b3 w2 w3 r) (hx : 0 < x) (hy : 0 < y) :
    ∃ (φ V t : ℝ) (c : Fin 6), RealNum x y s b2 b3 φ V t ∧ CChart (fun u v => CubAt c x y r.N r.F w2 w3 u v φ V) (wP c w2 w3) (wQ c w2 w3) (wJ c w2 w3) := by
  obtain ⟨φ, V, t, hφ, hV, ht, hl, hH, H⟩ := h.cubic_chart hx hy
  have R : RealNum x y s b2 b3 φ V t := ⟨hφ, hV, ht, hl, hH⟩
  rcases H with (H | H) | (H | H) | (H | H)
  · exact ⟨φ, V, t, 0, R, H⟩
  · exact ⟨φ, V, t, 1, R, H⟩
  · exact ⟨φ, V, t, 2, R, H⟩
  · exact ⟨φ, V, t, 3, R, H⟩
  · exact ⟨φ, V, t, 4, R, H⟩
  · exact ⟨φ, V, t, 5, R, H⟩

/-! ## 2. the statement of a leaf -/

/-- **no datum at the parameters `x, y, s` with the unknown in `D`**, chart `c`, cube root letter `L` of `- wP / wJ` -/
def NoU (c : Fin 6) (x y s : ℝ) (b2 b3 : Bool) (A2 A3 w2 w3 L : ℂ) (D : Set ℂ) : Prop :=
  ∀ u ∈ D, ∀ κ r : ℂ, ‖u‖ ≤ 1 → wP c w2 w3 * κ = wQ c w2 w3 → r ^ 3 = 1 + κ * u ^ 3 → 0 < r.re → 1 / 2 ≤ (1 + κ * u ^ 3).re → ‖L * r‖ ≤ 1 →
    ∀ φ V t : ℝ, RealNum x y s b2 b3 φ V t → CubAt c x y A2 A3 w2 w3 u (L * r) φ V → False

section Point

variable {c : Fin 6} {x y s : ℝ} {b2 b3 : Bool} {A2 A3 w2 w3 L : ℂ}

theorem NoU.mono {D E : Set ℂ} (h : NoU c x y s b2 b3 A2 A3 w2 w3 L E) (hDE : D ⊆ E) : NoU c x y s b2 b3 A2 A3 w2 w3 L D := fun u hu => h u (hDE hu)

theorem NoU.iUnion {ι : Sort*} {D : ι → Set ℂ} (h : ∀ i, NoU c x y s b2 b3 A2 A3 w2 w3 L (D i)) : NoU c x y s b2 b3 A2 A3 w2 w3 L (⋃ i, D i) := fun u hu => by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
  exact h i u hi

/-- **a cover of the unknown**: every point of `D` lies in a set without data -/
theorem NoU.of_cover {ι : Sort*} {D : Set ℂ} (E : ι → Set ℂ) (h : ∀ i, NoU c x y s b2 b3 A2 A3 w2 w3 L (E i)) (hD : ∀ u ∈ D, ∃ i, u ∈ E i) :
    NoU c x y s b2 b3 A2 A3 w2 w3 L D := fun u hu => by
  obtain ⟨i, hi⟩ := hD u hu
  exact h i u hi

end Point

/-- **the way back**: `NoU` on the unit disc for the six charts and the three cube roots excludes every `WDat` at this parameter point -/
theorem no_wdat_of_noU {x y s : ℝ} {b2 b3 : Bool} {w2 w3 : ℂ} (hx : 0 < x) (hy : 0 < y)
    (h : ∀ c : Fin 6, ∃ L : ℂ, L ^ 3 * wJ c w2 w3 = -wP c w2 w3 ∧
      ∀ m : Fin 3, NoU c x y s b2 b3 ((x : ℂ) ^ 2 / w2 ^ 2) ((y : ℂ) ^ 2 / w3 ^ 2) w2 w3 (om ^ (m : ℕ) * L) {u | ‖u‖ ≤ 1}) :
    ∀ r : RedN ℂ, ¬ WDat x y s b2 b3 w2 w3 r := by
  intro r H
  obtain ⟨φ, V, t, c, R, hC⟩ := H.chart hx hy
  obtain ⟨L, hL, hN⟩ := h c
  have hp : wP c w2 w3 ≠ 0 := by
    have q2 := H.rows.w2_ne
    have q3 := H.rows.w3_ne
    fin_cases c
    · exact one_ne_zero
    · exact one_ne_zero
    · exact q2
    · exact q2
    · exact q3
    · exact q3
  obtain ⟨κ, hκ⟩ : ∃ κ, wP c w2 w3 * κ = wQ c w2 w3 := ⟨wQ c w2 w3 / wP c w2 w3, mul_div_cancel₀ _ hp⟩
  obtain ⟨u, r', m, hu, h1, h2, h3, h4, P⟩ := hC L κ hL hκ
  rw [H.hN, H.hF, ← mul_assoc] at P
  refine hN m u hu κ r' hu hκ h1 h2 h3 ?_ φ V t R P
  rw [mul_assoc, norm_mul, norm_pow, norm_om, one_pow, one_mul]; exact h4

/-! ## 3. the tests without the light mass -/

/-- the root letters of the heavy edges at a point of the cubic -/
structure Roots (A2 A3 X1 X2 X3 α1 α2 α3 ρ1 ρ2 ρ3 : ℂ) : Prop where
  a1 : α1 ^ 2 * (A2 - A3) ^ 3 = 1
  a2 : α2 ^ 2 * (A3 - 1) ^ 3 = 1
  a3 : α3 ^ 2 * (1 - A2) ^ 3 = 1
  r1 : ρ1 ^ 2 * (X3 ^ 2 - X2 ^ 2) ^ 3 = 1
  r2 : ρ2 ^ 2 * (X1 ^ 2 - X3 ^ 2) ^ 3 = 1
  r3 : ρ3 ^ 2 * (X2 ^ 2 - X1 ^ 2) ^ 3 = 1

/-- the term `Bk (Bj - Bi) αk (Xi Xj) ^ 3` of the row, without the root letter of the shape -/
def co1 (A2 A3 X1 X2 X3 α1 : ℂ) : ℂ := X1 ^ 2 * (A3 * X3 ^ 2 - A2 * X2 ^ 2) * (α1 * (X2 * X3) ^ 3)
def co2 (A2 A3 X1 X2 X3 α2 : ℂ) : ℂ := A2 * X2 ^ 2 * (X1 ^ 2 - A3 * X3 ^ 2) * (α2 * (X3 * X1) ^ 3)
def co3 (A2 A3 X1 X2 X3 α3 : ℂ) : ℂ := A3 * X3 ^ 2 * (A2 * X2 ^ 2 - X1 ^ 2) * (α3 * (X1 * X2) ^ 3)

/-- **the last equation** with the signs `e2, e3` -/
def T1val (A2 A3 X1 X2 X3 α1 α2 α3 ρ1 ρ2 ρ3 : ℂ) (e2 e3 : Bool) : ℂ :=
  co1 A2 A3 X1 X2 X3 α1 * ρ1 + sgn e2 * (co2 A2 A3 X1 X2 X3 α2 * ρ2) + sgn e3 * (co3 A2 A3 X1 X2 X3 α3 * ρ3)

section Point

variable {x y : ℝ} {A2 A3 w2 w3 X1 X2 X3 α1 α2 α3 ρ1 ρ2 ρ3 g1 g2 g3 : ℂ} {φ V : ℝ}

theorem RR_eq (e2 e3 : Bool) : RR 1 A2 A3 X1 X2 X3 (α1 * (X2 * X3) ^ 3 * ρ1) (sgn e2 * (α2 * (X3 * X1) ^ 3 * ρ2)) (sgn e3 * (α3 * (X1 * X2) ^ 3 * ρ3)) =
    T1val A2 A3 X1 X2 X3 α1 α2 α3 ρ1 ρ2 ρ3 e2 e3 := by
  unfold RR T1val co1 co2 co3; ring

/-- at a datum the last equation holds for one sign pair -/
theorem CubPt.T1 (P : CubPt x y A2 A3 w2 w3 X1 X2 X3 φ V) (Z : Roots A2 A3 X1 X2 X3 α1 α2 α3 ρ1 ρ2 ρ3) : ∃ e2 e3 : Bool, T1val A2 A3 X1 X2 X3 α1 α2 α3 ρ1 ρ2 ρ3 e2 e3 = 0 := by
  obtain ⟨e2, e3, f, -, T⟩ := P.tests _ _ _ _ _ _ Z.a1 Z.a2 Z.a3 Z.r1 Z.r2 Z.r3
  exact ⟨e2, e3, by rw [← RR_eq]; exact T.R⟩

/-- the root letters of the shape exist at a datum -/
theorem CubPt.exists_rho (P : CubPt x y A2 A3 w2 w3 X1 X2 X3 φ V) :
    ∃ ρ1 ρ2 ρ3 : ℂ, ρ1 ^ 2 * (X3 ^ 2 - X2 ^ 2) ^ 3 = 1 ∧ ρ2 ^ 2 * (X1 ^ 2 - X3 ^ 2) ^ 3 = 1 ∧ ρ3 ^ 2 * (X2 ^ 2 - X1 ^ 2) ^ 3 = 1 := by
  have one {d : ℂ} (hd : d ≠ 0) : ∃ ρ : ℂ, ρ ^ 2 * d ^ 3 = 1 := by
    obtain ⟨ρ, h⟩ := IsAlgClosed.exists_pow_nat_eq ((d ^ 3)⁻¹) (n := 2) (by norm_num)
    exact ⟨ρ, by rw [h, inv_mul_cancel₀ (pow_ne_zero 3 hd)]⟩
  obtain ⟨ρ1, h1⟩ := one P.d1
  obtain ⟨ρ2, h2⟩ := one P.d2
  obtain ⟨ρ3, h3⟩ := one P.d3
  exact ⟨ρ1, ρ2, ρ3, h1, h2, h3⟩

theorem sgn_mul_self (e : Bool) : sgn e * sgn e = 1 := by rw [← pow_two, sgn_sq]

/-- one term of a zero sum eliminated by squaring -/
theorem elim_sq {a b c ρ d : ℂ} (h : a * ρ + b + c = 0) (hρ : ρ ^ 2 * d ^ 3 = 1) : a ^ 2 = (b + c) ^ 2 * d ^ 3 := by
  linear_combination (a * ρ - (b + c)) * d ^ 3 * h - a ^ 2 * hρ

/-- **the root letter `ρ1` eliminated**: regular where `X3 ^ 2 = X2 ^ 2` -/
theorem CubPt.B1 (P : CubPt x y A2 A3 w2 w3 X1 X2 X3 φ V) (Z1 : α1 ^ 2 * (A2 - A3) ^ 3 = 1) (Z2 : α2 ^ 2 * (A3 - 1) ^ 3 = 1) (Z3 : α3 ^ 2 * (1 - A2) ^ 3 = 1)
    (R2 : ρ2 ^ 2 * (X1 ^ 2 - X3 ^ 2) ^ 3 = 1) (R3 : ρ3 ^ 2 * (X2 ^ 2 - X1 ^ 2) ^ 3 = 1) :
    ∃ e : Bool, co1 A2 A3 X1 X2 X3 α1 ^ 2 = (co2 A2 A3 X1 X2 X3 α2 * ρ2 + sgn e * (co3 A2 A3 X1 X2 X3 α3 * ρ3)) ^ 2 * (X3 ^ 2 - X2 ^ 2) ^ 3 := by
  obtain ⟨ρ1, -, -, R1, -, -⟩ := P.exists_rho
  obtain ⟨e2, e3, h⟩ := P.T1 ⟨Z1, Z2, Z3, R1, R2, R3⟩
  refine ⟨e2 == e3, ?_⟩
  unfold T1val at h
  rw [elim_sq h R1, ← sgn_mul]
  linear_combination ((co2 A2 A3 X1 X2 X3 α2 * ρ2) ^ 2 * (X3 ^ 2 - X2 ^ 2) ^ 3 - sgn e3 ^ 2 * (co3 A2 A3 X1 X2 X3 α3 * ρ3) ^ 2 * (X3 ^ 2 - X2 ^ 2) ^ 3) * sgn_sq e2

/-- the root letter `ρ2` eliminated: regular where `X1 ^ 2 = X3 ^ 2` -/
theorem CubPt.B2 (P : CubPt x y A2 A3 w2 w3 X1 X2 X3 φ V) (Z1 : α1 ^ 2 * (A2 - A3) ^ 3 = 1) (Z2 : α2 ^ 2 * (A3 - 1) ^ 3 = 1) (Z3 : α3 ^ 2 * (1 - A2) ^ 3 = 1)
    (R1 : ρ1 ^ 2 * (X3 ^ 2 - X2 ^ 2) ^ 3 = 1) (R3 : ρ3 ^ 2 * (X2 ^ 2 - X1 ^ 2) ^ 3 = 1) :
    ∃ e : Bool, co2 A2 A3 X1 X2 X3 α2 ^ 2 = (co1 A2 A3 X1 X2 X3 α1 * ρ1 + sgn e * (co3 A2 A3 X1 X2 X3 α3 * ρ3)) ^ 2 * (X1 ^ 2 - X3 ^ 2) ^ 3 := by
  obtain ⟨-, ρ2, -, -, R2, -⟩ := P.exists_rho
  obtain ⟨e2, e3, h⟩ := P.T1 ⟨Z1, Z2, Z3, R1, R2, R3⟩
  refine ⟨e3, ?_⟩
  unfold T1val at h
  have h' : (sgn e2 * co2 A2 A3 X1 X2 X3 α2) * ρ2 + co1 A2 A3 X1 X2 X3 α1 * ρ1 + sgn e3 * (co3 A2 A3 X1 X2 X3 α3 * ρ3) = 0 := by linear_combination h
  rw [← elim_sq h' R2]
  linear_combination (-(co2 A2 A3 X1 X2 X3 α2 ^ 2)) * sgn_sq e2

/-- the root letter `ρ3` eliminated: regular where `X2 ^ 2 = X1 ^ 2` -/
theorem CubPt.B3 (P : CubPt x y A2 A3 w2 w3 X1 X2 X3 φ V) (Z1 : α1 ^ 2 * (A2 - A3) ^ 3 = 1) (Z2 : α2 ^ 2 * (A3 - 1) ^ 3 = 1) (Z3 : α3 ^ 2 * (1 - A2) ^ 3 = 1)
    (R1 : ρ1 ^ 2 * (X3 ^ 2 - X2 ^ 2) ^ 3 = 1) (R2 : ρ2 ^ 2 * (X1 ^ 2 - X3 ^ 2) ^ 3 = 1) :
    ∃ e : Bool, co3 A2 A3 X1 X2 X3 α3 ^ 2 = (co1 A2 A3 X1 X2 X3 α1 * ρ1 + sgn e * (co2 A2 A3 X1 X2 X3 α2 * ρ2)) ^ 2 * (X2 ^ 2 - X1 ^ 2) ^ 3 := by
  obtain ⟨-, -, ρ3, -, -, R3⟩ := P.exists_rho
  obtain ⟨e2, e3, h⟩ := P.T1 ⟨Z1, Z2, Z3, R1, R2, R3⟩
  refine ⟨e2, ?_⟩
  unfold T1val at h
  have h' : (sgn e3 * co3 A2 A3 X1 X2 X3 α3) * ρ3 + co1 A2 A3 X1 X2 X3 α1 * ρ1 + sgn e2 * (co2 A2 A3 X1 X2 X3 α2 * ρ2) = 0 := by linear_combination h
  rw [← elim_sq h' R3]
  linear_combination (-(co3 A2 A3 X1 X2 X3 α3 ^ 2)) * sgn_sq e3

end Point

end K40W
