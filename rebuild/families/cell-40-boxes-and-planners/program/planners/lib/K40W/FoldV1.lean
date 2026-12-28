import K40W.LeafTestV1

set_option autoImplicit false

/-!
# `K40W.FoldV1` (k40Leaf1, 2026-12-23): the fold test T3 of a leaf in the cubic chart

A datum lies on a curve of solutions with constant masses and constant `m5` (to first order). So for the last equation `R` and `1 / m5 = D / (x y N)` as functions of the parameter `A2` and of the
unknown `u`: `J = R_1 F_2 - R_2 F_1 = 0`, `F_i = D_i N - D N_i` (index 1: `A2`, index 2: `u`).
Nothing is differentiated by hand: the letters of a leaf are taken in the ring `D2` of first-order numbers in these two directions, they satisfy THE SAME equations as before, now in `D2`:
* `Let2`: the letters in `D2`: `A2 = (A2; y, 0)`, `A3 = (A3; -x, 0)`, `u = (u; 0, 1)`; `w2, w3, v, α, ρ` by their equations; `JJ`: the number `J`;
* `lift_let2`: such letters exist over every choice of the letters of the test T1;
* **`CubAt.dir`**: at a datum, for the sign pair of the test T2 and every such letters, one direction `(α, β) ≠ 0` along which `R` and `D / N` are constant (also the source of the cubic test T4);
* **`CubAt.fold`**: `J = 0` for the three forms of `D`, together with the last equation and the values of T2, for ONE sign pair.
-/

namespace K40W

open K40F K40COV TrivSqZeroExt RGC.K40B.Chart

/-! ## 1. the letters in two directions -/

/-- **the letters of a leaf in two directions** (direction 1: the parameter `A2`, direction 2: the unknown `u`), over given letters -/
structure Let2 (c : Fin 6) (x y : ℝ) (A2 A3 w2 w3 u v α1 α2 α3 ρ1 ρ2 ρ3 : ℂ) (B2 B3 z2 z3 V a1 a2 a3 r1 r2 r3 : D2) : Prop where
  hB2 : B2 = mk2 A2 (y : ℂ) 0
  hB3 : B3 = mk2 A3 (-(x : ℂ)) 0
  hz2 : z2.fst = w2
  hz3 : z3.fst = w3
  k2 : B2 * z2 ^ 2 = mk2 (x : ℂ) 0 0 ^ 2
  k3 : B3 * z3 ^ 2 = mk2 (y : ℂ) 0 0 ^ 2
  hv : V.fst = v
  cub : wP c z2 z3 + wQ c z2 z3 * mk2 u 0 1 ^ 3 + wJ c z2 z3 * V ^ 3 = 0
  ha1 : a1.fst = α1
  ha2 : a2.fst = α2
  ha3 : a3.fst = α3
  hr1 : r1.fst = ρ1
  hr2 : r2.fst = ρ2
  hr3 : r3.fst = ρ3
  e1 : a1 ^ 2 * (B2 - B3) ^ 3 = 1
  e2 : a2 ^ 2 * (B3 - 1) ^ 3 = 1
  e3 : a3 ^ 2 * (1 - B2) ^ 3 = 1
  f1 : r1 ^ 2 * (cX3 c (mk2 u 0 1) V ^ 2 - cX2 c (mk2 u 0 1) V ^ 2) ^ 3 = 1
  f2 : r2 ^ 2 * (cX1 c (mk2 u 0 1) V ^ 2 - cX3 c (mk2 u 0 1) V ^ 2) ^ 3 = 1
  f3 : r3 ^ 2 * (cX2 c (mk2 u 0 1) V ^ 2 - cX1 c (mk2 u 0 1) V ^ 2) ^ 3 = 1

/-- `J` from the last equation `R`, and `D`, `N` in two directions -/
def JJ (R D N : D2) : ℂ := R.snd.1 * (D.snd.2 * N.fst - D.fst * N.snd.2) - R.snd.2 * (D.snd.1 * N.fst - D.fst * N.snd.1)

/-- the signed cubes in two directions -/
def g1D (X2 X3 a1 r1 : D2) : D2 := a1 * (X2 * X3) ^ 3 * r1
def g2D (e : Bool) (X3 X1 a2 r2 : D2) : D2 := mk2 (sgn e) 0 0 * (a2 * (X3 * X1) ^ 3 * r2)
def g3D (e : Bool) (X1 X2 a3 r3 : D2) : D2 := mk2 (sgn e) 0 0 * (a3 * (X1 * X2) ^ 3 * r3)

/-- the three forms of `D` over every commutative ring -/
def dd1 {R : Type} [CommRing R] (x y A2 A3 w2 w3 X2 X3 : R) : R := y * A3 * (w2 * X2 ^ 3) - x * A2 * (w3 * X3 ^ 3)
def dd2 {R : Type} [CommRing R] (y A3 w3 X1 X3 : R) : R := w3 * X3 ^ 3 - y * A3 * X1 ^ 3
def dd3 {R : Type} [CommRing R] (x A2 w2 X1 X2 : R) : R := x * A2 * X1 ^ 3 - w2 * X2 ^ 3

/-! ## 2. the direction of a datum -/

section Alg

variable {α β : ℂ}

/-- two letters `A w ^ 2 = m ^ 2` with the same base agree -/
theorem w_unique {A w w' m : DualNumber ℂ} (h : A * w ^ 2 = m ^ 2) (h' : A * w' ^ 2 = m ^ 2) (h0 : w.fst = w'.fst) (hm : m.fst ≠ 0) : w = w' := by
  have hA : A.fst ≠ 0 := fun h1 => by
    have k := congrArg TrivSqZeroExt.fst h
    rw [fst_mul, h1, zero_mul, fst_pow] at k
    exact pow_ne_zero 2 hm k.symm
  have hw : w'.fst ≠ 0 := fun h1 => by
    have k := congrArg TrivSqZeroExt.fst h'
    rw [fst_mul, fst_pow, h1, fst_pow, zero_pow two_ne_zero, mul_zero] at k
    exact pow_ne_zero 2 hm k.symm
  have hu : IsUnit A := TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr hA)
  exact dsq_eq (hu.mul_left_cancel (h.trans h'.symm)) h0 hw

/-- the third letter of the cubic is fixed by its base -/
theorem v_unique {p q j u v v' : DualNumber ℂ} (h : p + q * u ^ 3 + j * v ^ 3 = 0) (h' : p + q * u ^ 3 + j * v' ^ 3 = 0) (h0 : v.fst = v'.fst) (hv : v'.fst ≠ 0) (hj : j.fst ≠ 0) :
    v = v' := by
  have hu : IsUnit j := TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr hj)
  exact dcube_eq (hu.mul_left_cancel (by linear_combination h - h')) h0 hv

/-- a signed cube of the datum is the image of the cube made of the letters -/
theorem g_unique {G a d Z al ro : DualNumber ℂ} {s : Bool} (h : G ^ 2 * (a * d) ^ 3 = (Z ^ 3) ^ 2) (h1 : al ^ 2 * a ^ 3 = 1) (h2 : ro ^ 2 * d ^ 3 = 1)
    (h0 : G.fst = sgn s * (al.fst * Z.fst ^ 3 * ro.fst)) (hz : Z.fst ≠ 0) : G = mkD (sgn s) 0 * (al * Z ^ 3 * ro) := by
  have n1 : al.fst ≠ 0 := fun h3 => by
    have k := congrArg TrivSqZeroExt.fst h1
    rw [fst_mul, fst_pow, h3, fst_one] at k; norm_num at k
  have n2 : ro.fst ≠ 0 := fun h3 => by
    have k := congrArg TrivSqZeroExt.fst h2
    rw [fst_mul, fst_pow, h3, fst_one] at k; norm_num at k
  have hs : (mkD (sgn s) 0 : DualNumber ℂ) ^ 2 = 1 := by
    rw [pow_two]
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [fst_mul, fst_mkD, fst_one, ← pow_two, sgn_sq]
    · rw [DualNumber.snd_mul, fst_mkD, snd_mkD, snd_one]; ring
  have hsn : sgn s ≠ 0 := fun h3 => by have := sgn_sq s; rw [h3] at this; norm_num at this
  refine dsq_eq ?_ ?_ ?_
  · rw [mul_pow, hs, one_mul]; exact G_letters h h1 h2
  · rw [h0, fst_mul, fst_mul, fst_mul, fst_pow, fst_mkD]
  · rw [fst_mul, fst_mul, fst_mul, fst_pow, fst_mkD]
    exact mul_ne_zero hsn (mul_ne_zero (mul_ne_zero n1 (pow_ne_zero 3 hz)) n2)

/-- **two linear equations with a solution other than 0** -/
theorem jac_zero {α β R1 R2 F1 F2 : ℂ} (h : ¬ (α = 0 ∧ β = 0)) (hR : α * R1 + β * R2 = 0) (hF : α * F1 + β * F2 = 0) : R1 * F2 - R2 * F1 = 0 := by
  by_cases ha : α = 0
  · have hb : β ≠ 0 := fun hb => h ⟨ha, hb⟩
    exact (mul_eq_zero.mp (show β * (R1 * F2 - R2 * F1) = 0 by linear_combination R1 * hF - F1 * hR)).resolve_left hb
  · exact (mul_eq_zero.mp (show α * (R1 * F2 - R2 * F1) = 0 by linear_combination F2 * hR - R2 * hF)).resolve_left ha

end Alg

/-! ## 3. the datum -/

theorem dirMap_cX1 (α β : ℂ) (c : Fin 6) (u v : D2) : dirMap α β (cX1 c u v) = cX1 c (dirMap α β u) (dirMap α β v) := by
  fin_cases c <;> first | exact map_one _ | rfl
theorem dirMap_cX2 (α β : ℂ) (c : Fin 6) (u v : D2) : dirMap α β (cX2 c u v) = cX2 c (dirMap α β u) (dirMap α β v) := by
  fin_cases c <;> first | exact map_one _ | rfl
theorem dirMap_cX3 (α β : ℂ) (c : Fin 6) (u v : D2) : dirMap α β (cX3 c u v) = cX3 c (dirMap α β u) (dirMap α β v) := by
  fin_cases c <;> first | exact map_one _ | rfl
theorem dirMap_wP (α β : ℂ) (c : Fin 6) (u v : D2) : dirMap α β (wP c u v) = wP c (dirMap α β u) (dirMap α β v) := by
  fin_cases c <;> first | exact map_one _ | rfl
theorem dirMap_wQ (α β : ℂ) (c : Fin 6) (u v : D2) : dirMap α β (wQ c u v) = wQ c (dirMap α β u) (dirMap α β v) := by
  fin_cases c <;> first | exact map_one _ | rfl
theorem dirMap_wJ (α β : ℂ) (c : Fin 6) (u v : D2) : dirMap α β (wJ c u v) = wJ c (dirMap α β u) (dirMap α β v) := by
  fin_cases c <;> first | exact map_one _ | rfl
theorem fst_cX1 (c : Fin 6) (u v : DualNumber ℂ) : (cX1 c u v).fst = cX1 c u.fst v.fst := by fin_cases c <;> rfl
theorem fst_cX2 (c : Fin 6) (u v : DualNumber ℂ) : (cX2 c u v).fst = cX2 c u.fst v.fst := by fin_cases c <;> rfl
theorem fst_cX3 (c : Fin 6) (u v : DualNumber ℂ) : (cX3 c u v).fst = cX3 c u.fst v.fst := by fin_cases c <;> rfl
theorem fst_wJ (c : Fin 6) (u v : DualNumber ℂ) : (wJ c u v).fst = wJ c u.fst v.fst := by fin_cases c <;> rfl

/-- **the letters of the datum's first order in the normal form of the chart**: a scale over the dual numbers makes the largest `X` equal to 1 -/
theorem normal_form (c : Fin 6) {X1 X2 X3 w2 w3 : DualNumber ℂ} {u v : ℂ} (h1 : X1.fst = cX1 c u v) (h2 : X2.fst = cX2 c u v) (h3 : X3.fst = cX3 c u v)
    (hc : 1 * X1 ^ 3 + w2 * X2 ^ 3 + w3 * X3 ^ 3 = 0) :
    ∃ ρ σ U Y : DualNumber ℂ, ρ * σ = 1 ∧ σ.fst = 1 ∧ U.fst = u ∧ Y.fst = v ∧ σ * X1 = cX1 c U Y ∧ σ * X2 = cX2 c U Y ∧ σ * X3 = cX3 c U Y ∧
      wP c w2 w3 + wQ c w2 w3 * U ^ 3 + wJ c w2 w3 * Y ^ 3 = 0 := by
  have inv (X : DualNumber ℂ) (h : X.fst = 1) : ∃ σ : DualNumber ℂ, X * σ = 1 ∧ σ.fst = 1 :=
    ⟨mkD 1 (-X.snd), TrivSqZeroExt.ext (by rw [fst_mul, h, fst_mkD, fst_one, one_mul]) (by rw [DualNumber.snd_mul, h, fst_mkD, snd_mkD, snd_one]; ring), rfl⟩
  have key (σ : DualNumber ℂ) : 1 * (σ * X1) ^ 3 + w2 * (σ * X2) ^ 3 + w3 * (σ * X3) ^ 3 = 0 := by linear_combination σ ^ 3 * hc
  have f (σ X : DualNumber ℂ) (hs : σ.fst = 1) : (σ * X).fst = X.fst := by rw [fst_mul, hs, one_mul]
  fin_cases c
  · obtain ⟨σ, hσ, hs⟩ := inv X1 h1
    have k := key σ
    have e : σ * X1 = 1 := by rw [mul_comm]; exact hσ
    refine ⟨X1, σ, σ * X3, σ * X2, hσ, hs, (f σ _ hs).trans h3, (f σ _ hs).trans h2, e, rfl, rfl, ?_⟩
    rw [e] at k; change 1 + w3 * (σ * X3) ^ 3 + w2 * (σ * X2) ^ 3 = 0; linear_combination k
  · obtain ⟨σ, hσ, hs⟩ := inv X1 h1
    have k := key σ
    have e : σ * X1 = 1 := by rw [mul_comm]; exact hσ
    refine ⟨X1, σ, σ * X2, σ * X3, hσ, hs, (f σ _ hs).trans h2, (f σ _ hs).trans h3, e, rfl, rfl, ?_⟩
    rw [e] at k; change 1 + w2 * (σ * X2) ^ 3 + w3 * (σ * X3) ^ 3 = 0; linear_combination k
  · obtain ⟨σ, hσ, hs⟩ := inv X2 h2
    have k := key σ
    have e : σ * X2 = 1 := by rw [mul_comm]; exact hσ
    refine ⟨X2, σ, σ * X1, σ * X3, hσ, hs, (f σ _ hs).trans h1, (f σ _ hs).trans h3, rfl, e, rfl, ?_⟩
    rw [e] at k; change w2 + 1 * (σ * X1) ^ 3 + w3 * (σ * X3) ^ 3 = 0; linear_combination k
  · obtain ⟨σ, hσ, hs⟩ := inv X2 h2
    have k := key σ
    have e : σ * X2 = 1 := by rw [mul_comm]; exact hσ
    refine ⟨X2, σ, σ * X3, σ * X1, hσ, hs, (f σ _ hs).trans h3, (f σ _ hs).trans h1, rfl, e, rfl, ?_⟩
    rw [e] at k; change w2 + w3 * (σ * X3) ^ 3 + 1 * (σ * X1) ^ 3 = 0; linear_combination k
  · obtain ⟨σ, hσ, hs⟩ := inv X3 h3
    have k := key σ
    have e : σ * X3 = 1 := by rw [mul_comm]; exact hσ
    refine ⟨X3, σ, σ * X2, σ * X1, hσ, hs, (f σ _ hs).trans h2, (f σ _ hs).trans h1, rfl, rfl, e, ?_⟩
    rw [e] at k; change w3 + w2 * (σ * X2) ^ 3 + 1 * (σ * X1) ^ 3 = 0; linear_combination k
  · obtain ⟨σ, hσ, hs⟩ := inv X3 h3
    have k := key σ
    have e : σ * X3 = 1 := by rw [mul_comm]; exact hσ
    refine ⟨X3, σ, σ * X1, σ * X2, hσ, hs, (f σ _ hs).trans h1, (f σ _ hs).trans h2, rfl, rfl, e, ?_⟩
    rw [e] at k; change w3 + 1 * (σ * X1) ^ 3 + w2 * (σ * X2) ^ 3 = 0; linear_combination k

/-- what a direction makes constant: the last equation and the three forms of the light mass -/
structure Dir (x y : ℝ) (f : ℝ) (B2 B3 z2 z3 Y1 Y2 Y3 g1 g2 g3 : D2) (α β : ℂ) : Prop where
  nt : ¬ (α = 0 ∧ β = 0)
  R : dirMap α β (RR 1 B2 B3 Y1 Y2 Y3 g1 g2 g3) = 0
  F1 : mkD (f : ℂ) 0 * dirMap α β (dd1 (mk2 (x : ℂ) 0 0) (mk2 (y : ℂ) 0 0) B2 B3 z2 z3 Y2 Y3) = mkD (x : ℂ) 0 * mkD (y : ℂ) 0 * dirMap α β (NN 1 B2 B3 g1 g2 g3)
  F2 : mkD (f : ℂ) 0 * dirMap α β (dd2 (mk2 (y : ℂ) 0 0) B3 z3 Y1 Y3) = mkD (x : ℂ) 0 * mkD (y : ℂ) 0 * dirMap α β (NN 1 B2 B3 g1 g2 g3)
  F3 : mkD (f : ℂ) 0 * dirMap α β (dd3 (mk2 (x : ℂ) 0 0) B2 z2 Y1 Y2) = mkD (x : ℂ) 0 * mkD (y : ℂ) 0 * dirMap α β (NN 1 B2 B3 g1 g2 g3)

/-- the map of a polynomial in the letters -/
theorem dirMap_RR (α β : ℂ) (B2 B3 Y1 Y2 Y3 g1 g2 g3 : D2) : dirMap α β (RR 1 B2 B3 Y1 Y2 Y3 g1 g2 g3) =
    RR 1 (dirMap α β B2) (dirMap α β B3) (dirMap α β Y1) (dirMap α β Y2) (dirMap α β Y3) (dirMap α β g1) (dirMap α β g2) (dirMap α β g3) := by
  unfold RR; simp only [map_add, map_sub, map_mul, map_pow, map_one]
theorem dirMap_NN (α β : ℂ) (B2 B3 g1 g2 g3 : D2) : dirMap α β (NN 1 B2 B3 g1 g2 g3) = NN 1 (dirMap α β B2) (dirMap α β B3) (dirMap α β g1) (dirMap α β g2) (dirMap α β g3) := by
  unfold NN; simp only [map_add, map_sub, map_mul, map_one]

/-- **the direction of a datum**: for ONE sign pair the last equation, the values of the test T2, and for every letters in two directions a direction that keeps `R` and `m5` constant -/
theorem CubAt.dir {c : Fin 6} {x y : ℝ} {A2 A3 w2 w3 u v α1 α2 α3 ρ1 ρ2 ρ3 : ℂ} {φ V : ℝ} (P : CubAt c x y A2 A3 w2 w3 u v φ V) (hx : 0 < x) (hy : 0 < y)
    (Z : Roots A2 A3 (cX1 c u v) (cX2 c u v) (cX3 c u v) α1 α2 α3 ρ1 ρ2 ρ3) :
    ∃ (e2 e3 : Bool) (f : ℝ), (f = φ ∨ f = -φ) ∧ T1val A2 A3 (cX1 c u v) (cX2 c u v) (cX3 c u v) α1 α2 α3 ρ1 ρ2 ρ3 e2 e3 = 0 ∧
      Vals (x : ℂ) (y : ℂ) A2 A3 w2 w3 (cX1 c u v) (cX2 c u v) (cX3 c u v) (α1 * (cX2 c u v * cX3 c u v) ^ 3 * ρ1) (sgn e2 * (α2 * (cX3 c u v * cX1 c u v) ^ 3 * ρ2))
        (sgn e3 * (α3 * (cX1 c u v * cX2 c u v) ^ 3 * ρ3)) f V ∧
      ∀ B2 B3 z2 z3 Y a1 a2 a3 r1 r2 r3 : D2, Let2 c x y A2 A3 w2 w3 u v α1 α2 α3 ρ1 ρ2 ρ3 B2 B3 z2 z3 Y a1 a2 a3 r1 r2 r3 →
        ∃ α β : ℂ, Dir x y f B2 B3 z2 z3 (cX1 c (mk2 u 0 1) Y) (cX2 c (mk2 u 0 1) Y) (cX3 c (mk2 u 0 1) Y) (g1D (cX2 c (mk2 u 0 1) Y) (cX3 c (mk2 u 0 1) Y) a1 r1)
          (g2D e2 (cX3 c (mk2 u 0 1) Y) (cX1 c (mk2 u 0 1) Y) a2 r2) (g3D e3 (cX1 c (mk2 u 0 1) Y) (cX2 c (mk2 u 0 1) Y) a3 r3) α β := by
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hy' : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  obtain ⟨c1, c2, c3, G1, G2, G3, t1, t2, t3, th, C, A2', A3', w2', w3', X1', X2', X3', c1', c2', c3', G1', G2', G3', t1', t2', t3', th', V', D⟩ := P.fold
  -- the signs, as in `Cub.tests`
  obtain ⟨s1, h1⟩ := eq_sgn_of_sq (G_letters C.g1' Z.a1 Z.r1)
  obtain ⟨s2, h2⟩ := eq_sgn_of_sq (G_letters C.g2' Z.a2 Z.r2)
  obtain ⟨s3, h3⟩ := eq_sgn_of_sq (G_letters C.g3' Z.a3 Z.r3)
  have k1 : sgn s1 * G1 = α1 * (cX2 c u v * cX3 c u v) ^ 3 * ρ1 := by rw [h1]; linear_combination (α1 * (cX2 c u v * cX3 c u v) ^ 3 * ρ1) * sgn_sq s1
  have k2 : sgn s1 * G2 = sgn (s1 == s2) * (α2 * (cX3 c u v * cX1 c u v) ^ 3 * ρ2) := by rw [h2, ← sgn_mul]; ring
  have k3 : sgn s1 * G3 = sgn (s1 == s3) * (α3 * (cX1 c u v * cX2 c u v) ^ 3 * ρ3) := by rw [h3, ← sgn_mul]; ring
  obtain ⟨f, hf, hf'⟩ : ∃ f : ℝ, (f = φ ∨ f = -φ) ∧ (f : ℂ) = sgn s1 * (φ : ℂ) := by
    cases s1
    · exact ⟨-φ, Or.inr rfl, by simp [sgn]⟩
    · exact ⟨φ, Or.inl rfl, by simp [sgn]⟩
  have hs := sgn_sq s1
  have F1 := C.rel.F1; have F2 := C.rel.F2; have F3 := C.rel.F3
  have h1' := C.rel.th1; have h2' := C.rel.th2; have h3' := C.rel.th3
  rw [C.e2, C.e3] at F1; rw [C.e1, C.e3] at F2; rw [C.e1, C.e2] at F3
  rw [C.e1] at h1'; rw [C.e2] at h2'; rw [C.e3] at h3'
  unfold NN at F1 F2 F3
  refine ⟨s1 == s2, s1 == s3, f, hf, ?_, ?_, ?_⟩
  · rw [← RR_eq, ← k1, ← k2, ← k3]
    have := C.RR0; unfold RR at this ⊢; linear_combination sgn s1 * this
  · rw [← k1, ← k2, ← k3]
    refine ⟨?_, ?_, ?_, sgn s1 * th, ?_, ?_, ?_, fun d1 d2 d3 i1 i2 i3 => ?_⟩
    · rw [hf']; unfold NN d1v; linear_combination sgn s1 * F1
    · rw [hf']; unfold NN d2v; linear_combination sgn s1 * F2
    · rw [hf']; unfold NN d3v; linear_combination sgn s1 * F3
    · rw [hf']; unfold s1v; linear_combination sgn s1 * h1'
    · rw [hf']; unfold s2v; linear_combination sgn s1 * h2'
    · rw [hf']; unfold s3v; linear_combination sgn s1 * h3'
    · rw [inv_unique C.x1 i1, inv_unique C.x2 i2, inv_unique C.x3 i3, C.rel.E, mul_pow, hs, one_mul, qv]; ring
  · intro B2 B3 z2 z3 Y a1 a2 a3 r1 r2 r3 L
    -- the parameter direction
    have hc := congrArg TrivSqZeroExt.snd D.cub.rel.ctr
    simp only [snd_add, DualNumber.snd_mul, fst_mkD, snd_mkD, snd_one, snd_zero, fst_one] at hc
    obtain ⟨α, hα⟩ : ∃ α : ℂ, α * (y : ℂ) = A2'.snd := ⟨A2'.snd / y, div_mul_cancel₀ _ hy'⟩
    -- the scale and the unknown
    obtain ⟨ρ, σ, U, W, hρσ, hσ1, hU, hW, q1, q2, q3, qc⟩ := normal_form c D.x1 D.x2 D.x3 D.cub.cub
    have S := D.cub.scale hρσ
    rw [q1, q2, q3] at S
    have eB2 : dirMap α U.snd B2 = A2' := by
      rw [L.hB2, dirMap_mk2]
      exact TrivSqZeroExt.ext (by rw [fst_mkD, D.a2]) (by rw [snd_mkD, hα, mul_zero, add_zero])
    have eB3 : dirMap α U.snd B3 = A3' := by
      rw [L.hB3, dirMap_mk2]
      refine TrivSqZeroExt.ext (by rw [fst_mkD, D.a3]) ?_
      rw [snd_mkD]
      refine mul_left_cancel₀ hy' ?_
      linear_combination (-1 : ℂ) * hc - (x : ℂ) * hα
    have eu : dirMap α U.snd (mk2 u 0 1) = U := by
      rw [dirMap_mk2]
      exact TrivSqZeroExt.ext (by rw [fst_mkD, hU]) (by rw [snd_mkD]; ring)
    have ez2 : dirMap α U.snd z2 = w2' := by
      refine w_unique (A := A2') (m := mkD (x : ℂ) 0) ?_ D.k2 ?_ hx'
      · rw [← eB2, ← map_pow, ← map_mul, L.k2, map_pow, dirMap_inl]
      · rw [dirMap_fst, L.hz2, D.hw2]
    have ez3 : dirMap α U.snd z3 = w3' := by
      refine w_unique (A := A3') (m := mkD (y : ℂ) 0) ?_ D.k3 ?_ hy'
      · rw [← eB3, ← map_pow, ← map_mul, L.k3, map_pow, dirMap_inl]
      · rw [dirMap_fst, L.hz3, D.hw3]
    have n1 := P.n1; have n2 := P.n2; have n3 := P.n3
    have wn2 : w2 ≠ 0 := fun h0 => pow_ne_zero 2 hx' (by have := congrArg TrivSqZeroExt.fst D.k2; rw [fst_mul, fst_pow, D.hw2, h0, fst_pow, fst_mkD] at this; rw [← this]; ring)
    have wn3 : w3 ≠ 0 := fun h0 => pow_ne_zero 2 hy' (by have := congrArg TrivSqZeroExt.fst D.k3; rw [fst_mul, fst_pow, D.hw3, h0, fst_pow, fst_mkD] at this; rw [← this]; ring)
    have hvn : v ≠ 0 := by
      fin_cases c
      · exact n2
      · exact n3
      · exact n3
      · exact n1
      · exact n1
      · exact n2
    have hjn : (wJ c w2' w3').fst ≠ 0 := by
      rw [fst_wJ, D.hw2, D.hw3]
      fin_cases c
      · exact wn2
      · exact wn3
      · exact wn3
      · exact one_ne_zero
      · exact one_ne_zero
      · exact wn2
    have eY : dirMap α U.snd Y = W := by
      refine v_unique (p := wP c w2' w3') (q := wQ c w2' w3') (j := wJ c w2' w3') (u := U) ?_ qc ?_ ?_ hjn
      · have k := congrArg (dirMap α U.snd) L.cub
        rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow, dirMap_wP, dirMap_wQ, dirMap_wJ, ez2, ez3, eu, map_zero] at k
        exact k
      · rw [dirMap_fst, L.hv, hW]
      · rw [hW]; exact hvn
    have eY1 : dirMap α U.snd (cX1 c (mk2 u 0 1) Y) = cX1 c U W := by rw [dirMap_cX1, eu, eY]
    have eY2 : dirMap α U.snd (cX2 c (mk2 u 0 1) Y) = cX2 c U W := by rw [dirMap_cX2, eu, eY]
    have eY3 : dirMap α U.snd (cX3 c (mk2 u 0 1) Y) = cX3 c U W := by rw [dirMap_cX3, eu, eY]
    have b1 : (cX1 c U W).fst = cX1 c u v := by rw [fst_cX1, hU, hW]
    have b2 : (cX2 c U W).fst = cX2 c u v := by rw [fst_cX2, hU, hW]
    have b3 : (cX3 c U W).fst = cX3 c u v := by rw [fst_cX3, hU, hW]
    -- the cubes
    have m1 : σ ^ 3 * G1' = mkD (sgn s1) 0 * (dirMap α U.snd a1 * (cX2 c U W * cX3 c U W) ^ 3 * dirMap α U.snd r1) := by
      refine g_unique S.g1' ?_ ?_ ?_ ?_
      · have k := congrArg (dirMap α U.snd) L.e1; rwa [map_mul, map_pow, map_pow, map_sub, eB2, eB3, map_one] at k
      · have k := congrArg (dirMap α U.snd) L.f1; rwa [map_mul, map_pow, map_pow, map_sub, map_pow, map_pow, eY3, eY2, map_one] at k
      · rw [fst_mul, fst_pow, hσ1, one_pow, one_mul, D.g1, h1, dirMap_fst, dirMap_fst, L.ha1, L.hr1, fst_mul, b2, b3]
      · rw [fst_mul, b2, b3]; exact mul_ne_zero n2 n3
    have m2 : σ ^ 3 * G2' = mkD (sgn s2) 0 * (dirMap α U.snd a2 * (cX3 c U W * cX1 c U W) ^ 3 * dirMap α U.snd r2) := by
      refine g_unique S.g2' ?_ ?_ ?_ ?_
      · have k := congrArg (dirMap α U.snd) L.e2; rwa [map_mul, map_pow, map_pow, map_sub, eB3, map_one] at k
      · have k := congrArg (dirMap α U.snd) L.f2; rwa [map_mul, map_pow, map_pow, map_sub, map_pow, map_pow, eY3, eY1, map_one] at k
      · rw [fst_mul, fst_pow, hσ1, one_pow, one_mul, D.g2, h2, dirMap_fst, dirMap_fst, L.ha2, L.hr2, fst_mul, b3, b1]
      · rw [fst_mul, b3, b1]; exact mul_ne_zero n3 n1
    have m3 : σ ^ 3 * G3' = mkD (sgn s3) 0 * (dirMap α U.snd a3 * (cX1 c U W * cX2 c U W) ^ 3 * dirMap α U.snd r3) := by
      refine g_unique S.g3' ?_ ?_ ?_ ?_
      · have k := congrArg (dirMap α U.snd) L.e3; rwa [map_mul, map_pow, map_pow, map_sub, eB2, map_one] at k
      · have k := congrArg (dirMap α U.snd) L.f3; rwa [map_mul, map_pow, map_pow, map_sub, map_pow, map_pow, eY2, eY1, map_one] at k
      · rw [fst_mul, fst_pow, hσ1, one_pow, one_mul, D.g3, h3, dirMap_fst, dirMap_fst, L.ha3, L.hr3, fst_mul, b1, b2]
      · rw [fst_mul, b1, b2]; exact mul_ne_zero n1 n2
    have ss (a b : Bool) : (mkD (sgn a) 0 : DualNumber ℂ) * mkD (sgn b) 0 = mkD (sgn (a == b)) 0 :=
      TrivSqZeroExt.ext (by rw [fst_mul, fst_mkD, fst_mkD, fst_mkD, sgn_mul]) (by rw [DualNumber.snd_mul, snd_mkD, snd_mkD, snd_mkD]; ring)
    have s11 : (mkD (sgn (s1 == s1)) 0 : DualNumber ℂ) = 1 := by rw [beq_self_eq_true]; rfl
    have p1 : dirMap α U.snd (g1D (cX2 c (mk2 u 0 1) Y) (cX3 c (mk2 u 0 1) Y) a1 r1) = mkD (sgn s1) 0 * (σ ^ 3 * G1') := by
      rw [m1, ← mul_assoc, ss, s11, one_mul, g1D, map_mul, map_mul, map_pow, map_mul, eY2, eY3]
    have p2 : dirMap α U.snd (g2D (s1 == s2) (cX3 c (mk2 u 0 1) Y) (cX1 c (mk2 u 0 1) Y) a2 r2) = mkD (sgn s1) 0 * (σ ^ 3 * G2') := by
      rw [m2, ← mul_assoc, ss, g2D, map_mul, dirMap_inl, map_mul, map_mul, map_pow, map_mul, eY3, eY1]
    have p3 : dirMap α U.snd (g3D (s1 == s3) (cX1 c (mk2 u 0 1) Y) (cX2 c (mk2 u 0 1) Y) a3 r3) = mkD (sgn s1) 0 * (σ ^ 3 * G3') := by
      rw [m3, ← mul_assoc, ss, g3D, map_mul, dirMap_inl, map_mul, map_mul, map_pow, map_mul, eY1, eY2]
    have ff : (mkD (f : ℂ) 0 : DualNumber ℂ) = mkD (sgn s1) 0 * mkD (φ : ℂ) 0 :=
      TrivSqZeroExt.ext (by rw [fst_mul, fst_mkD, fst_mkD, fst_mkD, hf']) (by rw [DualNumber.snd_mul, snd_mkD, snd_mkD, snd_mkD]; ring)
    have T1 := S.rel.F1; have T2 := S.rel.F2; have T3 := S.rel.F3
    rw [S.e2, S.e3] at T1; rw [S.e1, S.e3] at T2; rw [S.e1, S.e2] at T3
    refine ⟨α, U.snd, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨g1, g2⟩
      have hU0 : ∀ X : D2, (dirMap α U.snd X).snd = 0 := fun X => by rw [dirMap_snd, g1, g2]; ring
      have r (X' : DualNumber ℂ) (Q : D2) (h : σ * X' = dirMap α U.snd Q) : X'.snd = -(σ.snd * X'.fst) := by
        have k := congrArg TrivSqZeroExt.snd h
        rw [hU0, DualNumber.snd_mul, hσ1] at k
        linear_combination k
      have i1 := r X1' _ (q1.trans eY1.symm); have i2 := r X2' _ (q2.trans eY2.symm); have i3 := r X3' _ (q3.trans eY3.symm)
      rw [D.x1] at i1; rw [D.x2] at i2; rw [D.x3] at i3
      refine D.nt ⟨by rw [← hα, g1, zero_mul], ?_, ?_⟩
      · rw [i1, i2]; ring
      · rw [i1, i3]; ring
    · rw [dirMap_RR, eB2, eB3, eY1, eY2, eY3, p1, p2, p3]
      have k := S.RR0; unfold RR at k ⊢; linear_combination mkD (sgn s1) 0 * k
    · rw [dirMap_NN, eB2, eB3, p1, p2, p3, ff]
      unfold dd1 NN at *
      rw [map_sub, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, dirMap_inl, dirMap_inl, eB2, eB3, ez2, ez3, eY2, eY3]
      linear_combination mkD (sgn s1) 0 * T1
    · rw [dirMap_NN, eB2, eB3, p1, p2, p3, ff]
      unfold dd2 NN at *
      rw [map_sub, map_mul, map_mul, map_mul, map_pow, map_pow, dirMap_inl, eB3, ez3, eY1, eY3]
      linear_combination mkD (sgn s1) 0 * T2
    · rw [dirMap_NN, eB2, eB3, p1, p2, p3, ff]
      unfold dd3 NN at *
      rw [map_sub, map_mul, map_mul, map_mul, map_pow, map_pow, dirMap_inl, eB2, ez2, eY1, eY2]
      linear_combination mkD (sgn s1) 0 * T3

/-! ## 4. the number `J` -/

/-- `R` and `D / N` constant along a direction other than 0: `J = 0` -/
theorem jj_zero {x y f α β : ℂ} {R D N : D2} (h : ¬ (α = 0 ∧ β = 0)) (hf : f ≠ 0) (hR : dirMap α β R = 0) (hF : mkD f 0 * dirMap α β D = mkD x 0 * mkD y 0 * dirMap α β N) :
    JJ R D N = 0 := by
  have a := congrArg TrivSqZeroExt.snd hR
  rw [dirMap_snd, snd_zero] at a
  have b := congrArg TrivSqZeroExt.fst hF
  have c := congrArg TrivSqZeroExt.snd hF
  simp only [fst_mul, DualNumber.snd_mul, fst_mkD, snd_mkD, dirMap_fst, dirMap_snd] at b c
  refine jac_zero h a (mul_left_cancel₀ hf ?_)
  linear_combination N.fst * c - (α * N.snd.1 + β * N.snd.2) * b

/-- **the fold test**: at a datum, for ONE sign pair, the last equation, the values of the test T2, and `J = 0` for the three forms of the light mass, for all letters in two directions -/
theorem CubAt.fold {c : Fin 6} {x y : ℝ} {A2 A3 w2 w3 u v α1 α2 α3 ρ1 ρ2 ρ3 : ℂ} {φ V : ℝ} (P : CubAt c x y A2 A3 w2 w3 u v φ V) (hφ : 0 < φ) (hx : 0 < x) (hy : 0 < y)
    (Z : Roots A2 A3 (cX1 c u v) (cX2 c u v) (cX3 c u v) α1 α2 α3 ρ1 ρ2 ρ3) :
    ∃ (e2 e3 : Bool) (f : ℝ), (f = φ ∨ f = -φ) ∧ T1val A2 A3 (cX1 c u v) (cX2 c u v) (cX3 c u v) α1 α2 α3 ρ1 ρ2 ρ3 e2 e3 = 0 ∧
      Vals (x : ℂ) (y : ℂ) A2 A3 w2 w3 (cX1 c u v) (cX2 c u v) (cX3 c u v) (α1 * (cX2 c u v * cX3 c u v) ^ 3 * ρ1) (sgn e2 * (α2 * (cX3 c u v * cX1 c u v) ^ 3 * ρ2))
        (sgn e3 * (α3 * (cX1 c u v * cX2 c u v) ^ 3 * ρ3)) f V ∧
      ∀ B2 B3 z2 z3 Y a1 a2 a3 r1 r2 r3 : D2, Let2 c x y A2 A3 w2 w3 u v α1 α2 α3 ρ1 ρ2 ρ3 B2 B3 z2 z3 Y a1 a2 a3 r1 r2 r3 → ∀ Y1 Y2 Y3 g1 g2 g3 : D2, Y1 = cX1 c (mk2 u 0 1) Y →
        Y2 = cX2 c (mk2 u 0 1) Y → Y3 = cX3 c (mk2 u 0 1) Y → g1 = g1D Y2 Y3 a1 r1 → g2 = g2D e2 Y3 Y1 a2 r2 → g3 = g3D e3 Y1 Y2 a3 r3 →
        JJ (RR 1 B2 B3 Y1 Y2 Y3 g1 g2 g3) (dd1 (mk2 (x : ℂ) 0 0) (mk2 (y : ℂ) 0 0) B2 B3 z2 z3 Y2 Y3) (NN 1 B2 B3 g1 g2 g3) = 0 ∧
        JJ (RR 1 B2 B3 Y1 Y2 Y3 g1 g2 g3) (dd2 (mk2 (y : ℂ) 0 0) B3 z3 Y1 Y3) (NN 1 B2 B3 g1 g2 g3) = 0 ∧
        JJ (RR 1 B2 B3 Y1 Y2 Y3 g1 g2 g3) (dd3 (mk2 (x : ℂ) 0 0) B2 z2 Y1 Y2) (NN 1 B2 B3 g1 g2 g3) = 0 := by
  obtain ⟨e2, e3, f, hf, h1, h2, H⟩ := P.dir hx hy Z
  have hfn : (f : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    rcases hf with h | h <;> rw [h] <;> [exact hφ.ne'; exact neg_ne_zero.mpr hφ.ne']
  refine ⟨e2, e3, f, hf, h1, h2, ?_⟩
  intro B2 B3 z2 z3 Y a1 a2 a3 r1 r2 r3 L Y1 Y2 Y3 g1 g2 g3 y1 y2 y3 q1 q2 q3
  subst q1 q2 q3 y1 y2 y3
  obtain ⟨α, β, d⟩ := H B2 B3 z2 z3 Y a1 a2 a3 r1 r2 r3 L
  exact ⟨jj_zero d.nt hfn d.R d.F1, jj_zero d.nt hfn d.R d.F2, jj_zero d.nt hfn d.R d.F3⟩

/-! ## 5. the letters exist -/

theorem mk2_zero_mul (a b a' b' : ℂ) : mk2 0 a b * mk2 0 a' b' = 0 := by
  refine D2.ext ?_ ?_ ?_
  · rw [fst_mul, mk2_fst, zero_mul]; rfl
  · rw [D2.mul1, mk2_fst, mk2_fst, zero_mul, mul_zero, add_zero]; rfl
  · rw [D2.mul2, mk2_fst, mk2_fst, zero_mul, mul_zero, add_zero]; rfl

/-- the third letter of the cubic in two directions with a given base -/
theorem lift_v {p q j u : D2} {v0 : ℂ} (h : p.fst + q.fst * u.fst ^ 3 + j.fst * v0 ^ 3 = 0) (hj : j.fst ≠ 0) (hv : v0 ≠ 0) : ∃ V : D2, V.fst = v0 ∧ p + q * u ^ 3 + j * V ^ 3 = 0 := by
  obtain ⟨E, hE⟩ : ∃ E, E = p + q * u ^ 3 + j * mk2 v0 0 0 ^ 3 := ⟨_, rfl⟩
  have hE0 : E.fst = 0 := by rw [hE, fst_add, fst_add, fst_mul, fst_mul, fst_pow, fst_pow, mk2_fst]; exact h
  have hn : 3 * j.fst * v0 ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero three_ne_zero hj) (pow_ne_zero 2 hv)
  obtain ⟨N, hN⟩ : ∃ N, N = mk2 0 (-E.snd.1 / (3 * j.fst * v0 ^ 2)) (-E.snd.2 / (3 * j.fst * v0 ^ 2)) := ⟨_, rfl⟩
  have hNN : N * N = 0 := by rw [hN]; exact mk2_zero_mul _ _ _ _
  have key : j * (3 * (mk2 v0 0 0 * mk2 v0 0 0) * N) = -E := by
    have h3f : (3 : D2).fst = 3 := rfl
    refine D2.ext ?_ ?_ ?_
    · simp only [fst_mul, fst_neg, hE0, hN, mk2_fst, mul_zero, neg_zero]
    · rw [snd_neg, Prod.fst_neg, D2.mul1, D2.mul1, fst_mul, fst_mul, fst_mul, hN]
      simp only [mk2_fst, mk2_1, h3f, mul_zero, add_zero]
      field_simp
    · rw [snd_neg, Prod.snd_neg, D2.mul2, D2.mul2, fst_mul, fst_mul, fst_mul, hN]
      simp only [mk2_fst, mk2_2, h3f, mul_zero, add_zero]
      field_simp
  refine ⟨mk2 v0 0 0 + N, by rw [fst_add, mk2_fst, hN, mk2_fst, add_zero], ?_⟩
  linear_combination key - hE + (j * (3 * mk2 v0 0 0 + N)) * hNN

theorem fst2_cX1 (c : Fin 6) (u v : D2) : (cX1 c u v).fst = cX1 c u.fst v.fst := by fin_cases c <;> rfl
theorem fst2_cX2 (c : Fin 6) (u v : D2) : (cX2 c u v).fst = cX2 c u.fst v.fst := by fin_cases c <;> rfl
theorem fst2_cX3 (c : Fin 6) (u v : D2) : (cX3 c u v).fst = cX3 c u.fst v.fst := by fin_cases c <;> rfl
theorem fst2_wP (c : Fin 6) (u v : D2) : (wP c u v).fst = wP c u.fst v.fst := by fin_cases c <;> rfl
theorem fst2_wQ (c : Fin 6) (u v : D2) : (wQ c u v).fst = wQ c u.fst v.fst := by fin_cases c <;> rfl
theorem fst2_wJ (c : Fin 6) (u v : D2) : (wJ c u v).fst = wJ c u.fst v.fst := by fin_cases c <;> rfl

/-- **letters in two directions exist** over every choice of the letters of the test T1 -/
theorem lift_let2 {c : Fin 6} {x y : ℝ} {A2 A3 w2 w3 u v α1 α2 α3 ρ1 ρ2 ρ3 : ℂ} (hx : (x : ℂ) ≠ 0) (hy : (y : ℂ) ≠ 0) (k2 : A2 * w2 ^ 2 = (x : ℂ) ^ 2) (k3 : A3 * w3 ^ 2 = (y : ℂ) ^ 2)
    (hc : wP c w2 w3 + wQ c w2 w3 * u ^ 3 + wJ c w2 w3 * v ^ 3 = 0) (hv : v ≠ 0) (Z : Roots A2 A3 (cX1 c u v) (cX2 c u v) (cX3 c u v) α1 α2 α3 ρ1 ρ2 ρ3) :
    ∃ B2 B3 z2 z3 Y a1 a2 a3 r1 r2 r3 : D2, Let2 c x y A2 A3 w2 w3 u v α1 α2 α3 ρ1 ρ2 ρ3 B2 B3 z2 z3 Y a1 a2 a3 r1 r2 r3 := by
  obtain ⟨z2, b2, d2⟩ := lift_w2 (A := mk2 A2 (y : ℂ) 0) (w0 := w2) (m := (x : ℂ)) k2 hx
  obtain ⟨z3, b3, d3⟩ := lift_w2 (A := mk2 A3 (-(x : ℂ)) 0) (w0 := w3) (m := (y : ℂ)) k3 hy
  have wn2 : w2 ≠ 0 := fun h0 => pow_ne_zero 2 hx (by rw [← k2, h0]; ring)
  have wn3 : w3 ≠ 0 := fun h0 => pow_ne_zero 2 hy (by rw [← k3, h0]; ring)
  have hj : (wJ c z2 z3).fst ≠ 0 := by
    rw [fst2_wJ, b2, b3]
    fin_cases c
    · exact wn2
    · exact wn3
    · exact wn3
    · exact one_ne_zero
    · exact one_ne_zero
    · exact wn2
  obtain ⟨Y, hY, dY⟩ := lift_v (p := wP c z2 z3) (q := wQ c z2 z3) (j := wJ c z2 z3) (u := mk2 u 0 1) (v0 := v) (by rw [fst2_wP, fst2_wQ, fst2_wJ, b2, b3, mk2_fst]; exact hc) hj hv
  obtain ⟨a1, p1, q1⟩ := lift_root (d := mk2 A2 (y : ℂ) 0 - mk2 A3 (-(x : ℂ)) 0) (ρ0 := α1) (by rw [fst_sub, mk2_fst, mk2_fst]; exact Z.a1)
  obtain ⟨a2, p2, q2⟩ := lift_root (d := mk2 A3 (-(x : ℂ)) 0 - 1) (ρ0 := α2) (by rw [fst_sub, mk2_fst, fst_one]; exact Z.a2)
  obtain ⟨a3, p3, q3⟩ := lift_root (d := 1 - mk2 A2 (y : ℂ) 0) (ρ0 := α3) (by rw [fst_sub, mk2_fst, fst_one]; exact Z.a3)
  obtain ⟨r1, s1, t1⟩ := lift_root (d := cX3 c (mk2 u 0 1) Y ^ 2 - cX2 c (mk2 u 0 1) Y ^ 2) (ρ0 := ρ1) (by rw [fst_sub, fst_pow, fst_pow, fst2_cX3, fst2_cX2, mk2_fst, hY]; exact Z.r1)
  obtain ⟨r2, s2, t2⟩ := lift_root (d := cX1 c (mk2 u 0 1) Y ^ 2 - cX3 c (mk2 u 0 1) Y ^ 2) (ρ0 := ρ2) (by rw [fst_sub, fst_pow, fst_pow, fst2_cX1, fst2_cX3, mk2_fst, hY]; exact Z.r2)
  obtain ⟨r3, s3, t3⟩ := lift_root (d := cX2 c (mk2 u 0 1) Y ^ 2 - cX1 c (mk2 u 0 1) Y ^ 2) (ρ0 := ρ3) (by rw [fst_sub, fst_pow, fst_pow, fst2_cX2, fst2_cX1, mk2_fst, hY]; exact Z.r3)
  exact ⟨_, _, z2, z3, Y, a1, a2, a3, r1, r2, r3, ⟨rfl, rfl, b2, b3, d2, d3, hY, dY, p1, p2, p3, s1, s2, s3, q1, q2, q3, t1, t2, t3⟩⟩

end K40W
