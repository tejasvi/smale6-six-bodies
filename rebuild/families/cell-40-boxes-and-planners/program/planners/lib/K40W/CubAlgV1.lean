import K40W.ChartV1

set_option autoImplicit false

/-!
# `K40W.CubAlgV1` (k40Leaf1, 2026-12-23): the cubic chart, algebra

Step 3 of the Lean side of a leaf (cell 40), second chart. The heights over body 5 are written `ci = 1 / Xi ^ 2`, and `ti = wi Xi ^ 3`, where `Ai wi ^ 2 = mi ^ 2`: then the row of the
light body is the cubic `w1 X1 ^ 3 + w2 X2 ^ 3 + w3 X3 ^ 3 = 0`, and the row `R` is the equation that is left. Conventions of the count program ke1 (cell40lead3).
* `Cub`: the relations `Rel` with the letters `X`, over any commutative ring; `Cub.scale`: every scale (`X -> σ X`);
* `RR`: the row `R` in the letters `X`: `sum Bk (Bj - Bi) Gk` with `Bi = Ai Xi ^ 2`; **`Cub.RR0`**;
* `Cub.g1', g2', g3'`: `Gk ^ 2 (ak dk) ^ 3 = (Xi Xj) ^ 6`, `dk = Xj ^ 2 - Xi ^ 2`; so `Gk = ± αk (Xi Xj) ^ 3 ρk` for root letters `αk ^ 2 ak ^ 3 = 1`, `ρk ^ 2 dk ^ 3 = 1`;
* `cubic_letter`: the third `X` from the other two by a cube root letter.
-/

namespace K40W

section Ring

variable {R : Type} [CommRing R]

/-- **the relations with the heights `ci = 1 / Xi ^ 2`** and `ti = wi Xi ^ 3` -/
structure Cub (m1 m2 m3 A1 A2 A3 w1 w2 w3 X1 X2 X3 c1 c2 c3 G1 G2 G3 t1 t2 t3 f th V : R) : Prop where
  rel : Rel m1 m2 m3 A1 A2 A3 c1 c2 c3 G1 G2 G3 t1 t2 t3 f th V
  x1 : X1 ^ 2 * c1 = 1
  x2 : X2 ^ 2 * c2 = 1
  x3 : X3 ^ 2 * c3 = 1
  e1 : t1 = w1 * X1 ^ 3
  e2 : t2 = w2 * X2 ^ 3
  e3 : t3 = w3 * X3 ^ 3

/-- the row `R` in the letters `X`: `sum Bk (Bj - Bi) Gk`, `(i, j, k)` cyclic, `Bi = Ai Xi ^ 2` -/
def RR (A1 A2 A3 X1 X2 X3 G1 G2 G3 : R) : R :=
  A1 * X1 ^ 2 * (A3 * X3 ^ 2 - A2 * X2 ^ 2) * G1 + A2 * X2 ^ 2 * (A1 * X1 ^ 2 - A3 * X3 ^ 2) * G2 + A3 * X3 ^ 2 * (A2 * X2 ^ 2 - A1 * X1 ^ 2) * G3

variable {m1 m2 m3 A1 A2 A3 w1 w2 w3 X1 X2 X3 c1 c2 c3 G1 G2 G3 t1 t2 t3 f th V : R}

/-- the cubic -/
theorem Cub.cub (h : Cub m1 m2 m3 A1 A2 A3 w1 w2 w3 X1 X2 X3 c1 c2 c3 G1 G2 G3 t1 t2 t3 f th V) : w1 * X1 ^ 3 + w2 * X2 ^ 3 + w3 * X3 ^ 3 = 0 := by
  rw [← h.e1, ← h.e2, ← h.e3]; exact h.rel.S

/-- **the equation that is left** -/
theorem Cub.RR0 (h : Cub m1 m2 m3 A1 A2 A3 w1 w2 w3 X1 X2 X3 c1 c2 c3 G1 G2 G3 t1 t2 t3 f th V) : RR A1 A2 A3 X1 X2 X3 G1 G2 G3 = 0 := by
  unfold RR
  linear_combination X1 ^ 2 * X2 ^ 2 * X3 ^ 2 * h.rel.R + (A2 * G2 * A3 * X2 ^ 2 * X3 ^ 2 - A3 * G3 * A2 * X2 ^ 2 * X3 ^ 2) * h.x1 +
    (A3 * G3 * A1 * X1 ^ 2 * X3 ^ 2 - A1 * G1 * A3 * X1 ^ 2 * X3 ^ 2) * h.x2 + (A1 * G1 * A2 * X1 ^ 2 * X2 ^ 2 - A2 * G2 * A1 * X1 ^ 2 * X2 ^ 2) * h.x3

/-- one heavy edge: `G ^ 2 (a (c - c')) ^ 3 = 1` with `X ^ 2 c = 1`, `Y ^ 2 c' = 1` -/
theorem edge_sq {G a c c' X Y : R} (h : G ^ 2 * (a * (c - c')) ^ 3 = 1) (hx : X ^ 2 * c = 1) (hy : Y ^ 2 * c' = 1) : G ^ 2 * (a * (Y ^ 2 - X ^ 2)) ^ 3 = ((X * Y) ^ 3) ^ 2 := by
  have e : Y ^ 2 - X ^ 2 = (X * Y) ^ 2 * (c - c') := by linear_combination (-(Y ^ 2)) * hx + X ^ 2 * hy
  rw [e]
  linear_combination (X * Y) ^ 6 * h

theorem Cub.g1' (h : Cub m1 m2 m3 A1 A2 A3 w1 w2 w3 X1 X2 X3 c1 c2 c3 G1 G2 G3 t1 t2 t3 f th V) : G1 ^ 2 * ((A2 - A3) * (X3 ^ 2 - X2 ^ 2)) ^ 3 = ((X2 * X3) ^ 3) ^ 2 :=
  edge_sq h.rel.g1 h.x2 h.x3

theorem Cub.g2' (h : Cub m1 m2 m3 A1 A2 A3 w1 w2 w3 X1 X2 X3 c1 c2 c3 G1 G2 G3 t1 t2 t3 f th V) : G2 ^ 2 * ((A3 - A1) * (X1 ^ 2 - X3 ^ 2)) ^ 3 = ((X3 * X1) ^ 3) ^ 2 :=
  edge_sq h.rel.g2 h.x3 h.x1

theorem Cub.g3' (h : Cub m1 m2 m3 A1 A2 A3 w1 w2 w3 X1 X2 X3 c1 c2 c3 G1 G2 G3 t1 t2 t3 f th V) : G3 ^ 2 * ((A1 - A2) * (X2 ^ 2 - X1 ^ 2)) ^ 3 = ((X1 * X2) ^ 3) ^ 2 :=
  edge_sq h.rel.g3 h.x1 h.x2

/-- the cube of an edge from the root letters -/
theorem G_letters {G a d α ρ Z : R} (h : G ^ 2 * (a * d) ^ 3 = Z ^ 2) (hα : α ^ 2 * a ^ 3 = 1) (hρ : ρ ^ 2 * d ^ 3 = 1) : G ^ 2 = (α * Z * ρ) ^ 2 := by
  linear_combination α ^ 2 * ρ ^ 2 * h - G ^ 2 * ρ ^ 2 * d ^ 3 * hα - G ^ 2 * hρ

/-- **every scale of the `X`** -/
theorem Cub.scale (h : Cub m1 m2 m3 A1 A2 A3 w1 w2 w3 X1 X2 X3 c1 c2 c3 G1 G2 G3 t1 t2 t3 f th V) {ρ σ : R} (hρ : ρ * σ = 1) :
    Cub m1 m2 m3 A1 A2 A3 w1 w2 w3 (σ * X1) (σ * X2) (σ * X3) (ρ ^ 2 * c1) (ρ ^ 2 * c2) (ρ ^ 2 * c3) (σ ^ 3 * G1) (σ ^ 3 * G2) (σ ^ 3 * G3) (σ ^ 3 * t1) (σ ^ 3 * t2) (σ ^ 3 * t3) f
      (σ ^ 3 * th) V := by
  have h2 : (ρ * σ) ^ 2 = 1 := by rw [hρ, one_pow]
  refine ⟨h.rel.scale hρ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (ρ * σ) ^ 2 * h.x1 + h2
  · linear_combination (ρ * σ) ^ 2 * h.x2 + h2
  · linear_combination (ρ * σ) ^ 2 * h.x3 + h2
  · linear_combination σ ^ 3 * h.e1
  · linear_combination σ ^ 3 * h.e2
  · linear_combination σ ^ 3 * h.e3

end Ring

/-! ## the third letter by a cube root -/

/-- a primitive third root of unity, `(-1 + i sqrt 3) / 2` -/
noncomputable def om : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

theorem om_sum : 1 + om + om ^ 2 = 0 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp only [om, pow_two, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re]
    linear_combination (-1 / 4) * h3
  · simp only [om, pow_two, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im]
    ring

theorem om_cube : om ^ 3 = 1 := by linear_combination (om - 1) * om_sum

/-- equal cubes: equal up to a third root of unity -/
theorem eq_om_of_cube {a b : ℂ} (h : a ^ 3 = b ^ 3) : ∃ m : Fin 3, a = om ^ (m : ℕ) * b := by
  have e : (a - b) * ((a - om * b) * (a - om ^ 2 * b)) = 0 := by
    linear_combination h - b ^ 3 * om_cube - (a ^ 2 * b - a * b ^ 2 * om) * om_sum
  rcases mul_eq_zero.mp e with h1 | h1
  · exact ⟨0, by simpa using sub_eq_zero.mp h1⟩
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · exact ⟨1, by simpa using sub_eq_zero.mp h2⟩
    · exact ⟨2, by simpa using sub_eq_zero.mp h2⟩

/-- a number other than 0 has a cube root with positive real part -/
theorem exists_cube_root {g : ℂ} (hg : g ≠ 0) : ∃ c : ℂ, c ^ 3 = g ∧ 0 < c.re := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq g (n := 3) (by norm_num)
  have hc0 : c ≠ 0 := fun h => hg (by rw [← hc, h]; ring)
  by_contra hno
  push Not at hno
  have r0 := hno c hc
  have r1 := hno (om * c) (by rw [mul_pow, om_cube, one_mul, hc])
  have r2 := hno (om ^ 2 * c) (by rw [mul_pow, ← pow_mul, mul_comm 2 3, pow_mul, om_cube, one_pow, one_mul, hc])
  have hs : c.re + (om * c).re + (om ^ 2 * c).re = 0 := by
    rw [← Complex.add_re, ← Complex.add_re]
    have : c + om * c + om ^ 2 * c = 0 := by linear_combination c * om_sum
    rw [this, Complex.zero_re]
  have z0 : c.re = 0 := by linarith
  have z1 : (om * c).re = 0 := by linarith
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have z2 : c.im = 0 := by
    simp only [om, Complex.mul_re, z0, mul_zero, zero_sub, neg_eq_zero] at z1
    rcases mul_eq_zero.mp z1 with h | h
    · exact absurd h (by positivity)
    · exact h
  exact hc0 (Complex.ext z0 z2)

/-- **the third `X` by a cube root letter**: `wp + wq u ^ 3 + wj v ^ 3 = 0`, `L ^ 3 wj = - wp`, and `v` carries the larger term: then `v = om ^ m * L * c` with
`c ^ 3 = 1 + κ u ^ 3`, `κ = wq / wp`, and `Re c > 0`, `Re (c ^ 3) >= 1 / 2` -/
theorem cubic_letter {wp wq wj u v L κ : ℂ} (h : wp + wq * u ^ 3 + wj * v ^ 3 = 0) (hp : wp ≠ 0) (hj : wj ≠ 0) (hκ : wp * κ = wq) (hL : L ^ 3 * wj = -wp)
    (hn : ‖wq * u ^ 3‖ ≤ ‖wj * v ^ 3‖) : ∃ (c : ℂ) (m : Fin 3), c ^ 3 = 1 + κ * u ^ 3 ∧ 0 < c.re ∧ 1 / 2 ≤ (1 + κ * u ^ 3).re ∧ v = om ^ (m : ℕ) * (L * c) := by
  have e1 : wj * v ^ 3 = -(wp * (1 + κ * u ^ 3)) := by rw [← hκ] at h; linear_combination h
  have e2 : ‖κ * u ^ 3‖ ≤ ‖1 + κ * u ^ 3‖ := by
    have hp' : 0 < ‖wp‖ := norm_pos_iff.mpr hp
    refine le_of_mul_le_mul_left ?_ hp'
    rw [← norm_mul, ← norm_mul, ← mul_assoc, hκ, ← norm_neg (wp * (1 + κ * u ^ 3)), ← e1]
    exact hn
  have hr : 1 / 2 ≤ (1 + κ * u ^ 3).re := by
    have h2 := pow_le_pow_left₀ (norm_nonneg _) e2 2
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at h2
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im] at h2 ⊢
    nlinarith
  have hg : 1 + κ * u ^ 3 ≠ 0 := fun h0 => by rw [h0] at hr; norm_num at hr
  obtain ⟨c, hc, hc'⟩ := exists_cube_root hg
  obtain ⟨m, hm⟩ := eq_om_of_cube (a := v) (b := L * c) (by
    refine mul_left_cancel₀ hj ?_
    rw [e1, mul_pow, hc]; linear_combination (-(1 + κ * u ^ 3)) * hL)
  exact ⟨c, m, hc, hc', hr, hm⟩

end K40W
