import K40F.RedV1

set_option autoImplicit false

/-!
# `K40W.RelV1` (k40Leaf1, 2026-12-23): the letters of a leaf and the relations between them

Step 2 of the Lean side of a leaf (cell 40). Bodies `1, 2, 3` with masses `m1, m2, m3` and positions `A1, A2, A3` (in a leaf `m1 = A1 = 1`); heights `c1, c2, c3` over body 5;
`e1 = c2 - c3`, `e2 = c3 - c1`, `e3 = c1 - c2`; `a1 = A2 - A3`, `a2 = A3 - A1`, `a3 = A1 - A2`; `Gk` = the cube of the heavy edge opposite to `k`, `Gk ^ 2 (ak ek) ^ 3 = 1`;
`ti = mi Ai / (distance i5) ^ 3`, `ti ^ 2 Ai ci ^ 3 = mi ^ 2`; `f = m5`, `th` = the multiplier of the rows, `V` = the energy cubed (units of `K40F.RedDatumV1`).
* `Rel`: the relations, over any commutative ring (so also over the dual numbers: the same theorem gives the first order); symmetric under the cyclic shift of the bodies: `Rel.cyc`;
* **`rel_of_red`**: the reduced system `K40F.Red` gives `Rel` for every scale `ρ` of the heights (`c = ρ ^ 2 (1, x', y')`);
* `Rel.neg`: all cubes and all `t` may change sign together (`ρ -> -ρ`);
* `Rel.h1, h2, h3`: **the heights are solved by hand**: `ci * NN = Ai * (LL - ll * Gi)`; the row `R` is used here and nowhere else;
* `Rel.Q3`: the sum in the energy is a polynomial of the shape.
Each statement is one polynomial identity (`linear_combination`).
-/

namespace K40W

open K40F

section Ring

variable {R : Type} [CommRing R]

/-- `N = A1 a1 G1 + A2 a2 G2 + A3 a3 G3` -/
def NN (A1 A2 A3 G1 G2 G3 : R) : R := A1 * (A2 - A3) * G1 + A2 * (A3 - A1) * G2 + A3 * (A1 - A2) * G3

/-- `L = A1 e1 G1 + A2 e2 G2 + A3 e3 G3` -/
def LL (A1 A2 A3 e1 e2 e3 G1 G2 G3 : R) : R := A1 * e1 * G1 + A2 * e2 * G2 + A3 * e3 * G3

/-- `l = A1 e1 + A2 e2 + A3 e3` -/
def ll (A1 A2 A3 e1 e2 e3 : R) : R := A1 * e1 + A2 * e2 + A3 * e3

/-- **the relations between the letters of a leaf** -/
structure Rel (m1 m2 m3 A1 A2 A3 c1 c2 c3 G1 G2 G3 t1 t2 t3 f th V : R) : Prop where
  ctr : m1 * A1 + m2 * A2 + m3 * A3 = 0
  g1 : G1 ^ 2 * ((A2 - A3) * (c2 - c3)) ^ 3 = 1
  g2 : G2 ^ 2 * ((A3 - A1) * (c3 - c1)) ^ 3 = 1
  g3 : G3 ^ 2 * ((A1 - A2) * (c1 - c2)) ^ 3 = 1
  s1 : t1 ^ 2 * (A1 * c1 ^ 3) = m1 ^ 2
  s2 : t2 ^ 2 * (A2 * c2 ^ 3) = m2 ^ 2
  s3 : t3 ^ 2 * (A3 * c3 ^ 3) = m3 ^ 2
  S : t1 + t2 + t3 = 0
  R : A1 * G1 * (A3 * c2 - A2 * c3) + A2 * G2 * (A1 * c3 - A3 * c1) + A3 * G3 * (A2 * c1 - A1 * c2) = 0
  F1 : f * (m3 * A3 * t2 - m2 * A2 * t3) = m1 * m2 * m3 * NN A1 A2 A3 G1 G2 G3
  F2 : f * (m1 * A1 * t3 - m3 * A3 * t1) = m1 * m2 * m3 * NN A1 A2 A3 G1 G2 G3
  F3 : f * (m2 * A2 * t1 - m1 * A1 * t2) = m1 * m2 * m3 * NN A1 A2 A3 G1 G2 G3
  th1 : m1 * (A1 * th) = m1 * (m2 * G3 * (A1 - A2) - m3 * G2 * (A3 - A1)) + f * t1
  th2 : m2 * (A2 * th) = m2 * (m3 * G1 * (A2 - A3) - m1 * G3 * (A1 - A2)) + f * t2
  th3 : m3 * (A3 * th) = m3 * (m1 * G2 * (A3 - A1) - m2 * G1 * (A2 - A3)) + f * t3
  E : V = th ^ 2 * (m1 * A1 * c1 + m2 * A2 * c2 + m3 * A3 * c3) ^ 3

variable {nu phi f l N F x y a b g h k V : R}

/-- **the reduced system gives the relations**, for every scale `ρ` of the heights -/
theorem rel_of_red (r : Red nu phi f l N F x y a b g h k) (hV : V = l ^ 2 * (1 - y + nu * N * (x - y)) ^ 3) {ρ σ : R} (hρ : ρ * σ = 1) :
    Rel 1 nu phi 1 N F (ρ ^ 2) (ρ ^ 2 * x) (ρ ^ 2 * y) (σ ^ 3 * b) (σ ^ 3 * g) (σ ^ 3 * a) (σ ^ 3) (σ ^ 3 * (nu * N * h)) (σ ^ 3 * (phi * F * k)) f (σ ^ 3 * l) V := by
  have h6 : (ρ * σ) ^ 6 = 1 := by rw [hρ, one_pow]
  have hen := r.energy
  obtain ⟨hF, ha, hb, hg, hh, hk, z1, z2, z3, C, T⟩ := r
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination hF
  · calc (σ ^ 3 * b) ^ 2 * ((N - F) * (ρ ^ 2 * x - ρ ^ 2 * y)) ^ 3 = (ρ * σ) ^ 6 * (b ^ 2 * ((N - F) * (x - y)) ^ 3) := by ring
      _ = 1 := by rw [h6, hb, one_mul]
  · calc (σ ^ 3 * g) ^ 2 * ((F - 1) * (ρ ^ 2 * y - ρ ^ 2)) ^ 3 = (ρ * σ) ^ 6 * (g ^ 2 * ((1 - F) * (1 - y)) ^ 3) := by ring
      _ = 1 := by rw [h6, hg, one_mul]
  · calc (σ ^ 3 * a) ^ 2 * ((1 - N) * (ρ ^ 2 - ρ ^ 2 * x)) ^ 3 = (ρ * σ) ^ 6 * (a ^ 2 * ((1 - N) * (1 - x)) ^ 3) := by ring
      _ = 1 := by rw [h6, ha, one_mul]
  · calc (σ ^ 3) ^ 2 * (1 * (ρ ^ 2) ^ 3) = (ρ * σ) ^ 6 := by ring
      _ = 1 ^ 2 := by rw [h6, one_pow]
  · calc (σ ^ 3 * (nu * N * h)) ^ 2 * (N * (ρ ^ 2 * x) ^ 3) = (ρ * σ) ^ 6 * nu ^ 2 * (h ^ 2 * (N * x) ^ 3) := by ring
      _ = nu ^ 2 := by rw [h6, hh, one_mul, mul_one]
  · calc (σ ^ 3 * (phi * F * k)) ^ 2 * (F * (ρ ^ 2 * y) ^ 3) = (ρ * σ) ^ 6 * phi ^ 2 * (k ^ 2 * (F * y) ^ 3) := by ring
      _ = phi ^ 2 := by rw [h6, hk, one_mul, mul_one]
  · linear_combination σ ^ 3 * C
  · linear_combination (-(σ ^ 3 * ρ ^ 2)) * T
  · unfold NN
    linear_combination σ ^ 3 * nu * phi * (F * z2 - N * z3 - b * (N - F) * hF)
  · unfold NN
    linear_combination σ ^ 3 * phi * (z3 - F * z1 - g * (F - 1) * hF)
  · unfold NN
    linear_combination σ ^ 3 * nu * (N * z1 - z2 - a * (1 - N) * hF)
  · linear_combination (-(σ ^ 3)) * z1
  · linear_combination (-(σ ^ 3 * nu)) * z2
  · linear_combination (-(σ ^ 3 * phi)) * z3
  · calc V = (ρ * σ) ^ 6 * (l ^ 2 * (1 - y + nu * N * (x - y)) ^ 3) := by rw [h6, one_mul, hV]
      _ = (ρ * σ) ^ 6 * (l ^ 2 * (1 + nu * N * x + phi * F * y) ^ 3) := by rw [hen]
      _ = (σ ^ 3 * l) ^ 2 * (1 * 1 * ρ ^ 2 + nu * N * (ρ ^ 2 * x) + phi * F * (ρ ^ 2 * y)) ^ 3 := by ring

variable {m1 m2 m3 A1 A2 A3 c1 c2 c3 G1 G2 G3 t1 t2 t3 th : R}

theorem NN_cyc (A1 A2 A3 G1 G2 G3 : R) : NN A2 A3 A1 G2 G3 G1 = NN A1 A2 A3 G1 G2 G3 := by unfold NN; ring

/-- **the cyclic shift of the bodies** -/
theorem Rel.cyc (r : Rel m1 m2 m3 A1 A2 A3 c1 c2 c3 G1 G2 G3 t1 t2 t3 f th V) : Rel m2 m3 m1 A2 A3 A1 c2 c3 c1 G2 G3 G1 t2 t3 t1 f th V where
  ctr := by linear_combination r.ctr
  g1 := r.g2
  g2 := r.g3
  g3 := r.g1
  s1 := r.s2
  s2 := r.s3
  s3 := r.s1
  S := by linear_combination r.S
  R := by linear_combination r.R
  F1 := by rw [NN_cyc]; linear_combination r.F2
  F2 := by rw [NN_cyc]; linear_combination r.F3
  F3 := by rw [NN_cyc]; linear_combination r.F1
  th1 := r.th2
  th2 := r.th3
  th3 := r.th1
  E := by rw [r.E]; ring

/-- **all cubes and all `t` may change sign together** -/
theorem Rel.neg (r : Rel m1 m2 m3 A1 A2 A3 c1 c2 c3 G1 G2 G3 t1 t2 t3 f th V) : Rel m1 m2 m3 A1 A2 A3 c1 c2 c3 (-G1) (-G2) (-G3) (-t1) (-t2) (-t3) f (-th) V := by
  obtain ⟨ctr, g1, g2, g3, s1, s2, s3, hS, hR, F1, F2, F3, h1, h2, h3, hE⟩ := r
  unfold NN at F1 F2 F3
  refine ⟨ctr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination g1
  · linear_combination g2
  · linear_combination g3
  · linear_combination s1
  · linear_combination s2
  · linear_combination s3
  · linear_combination -hS
  · linear_combination -hR
  · unfold NN; linear_combination -F1
  · unfold NN; linear_combination -F2
  · unfold NN; linear_combination -F3
  · linear_combination -h1
  · linear_combination -h2
  · linear_combination -h3
  · linear_combination hE

/-- **the height of body 1 solved from the row `R`** -/
theorem Rel.h1 (r : Rel m1 m2 m3 A1 A2 A3 c1 c2 c3 G1 G2 G3 t1 t2 t3 f th V) :
    c1 * NN A1 A2 A3 G1 G2 G3 = A1 * (LL A1 A2 A3 (c2 - c3) (c3 - c1) (c1 - c2) G1 G2 G3 - ll A1 A2 A3 (c2 - c3) (c3 - c1) (c1 - c2) * G1) := by
  have hR := r.R
  unfold NN LL ll
  linear_combination -hR

/-- the height of body 2 -/
theorem Rel.h2 (r : Rel m1 m2 m3 A1 A2 A3 c1 c2 c3 G1 G2 G3 t1 t2 t3 f th V) :
    c2 * NN A1 A2 A3 G1 G2 G3 = A2 * (LL A1 A2 A3 (c2 - c3) (c3 - c1) (c1 - c2) G1 G2 G3 - ll A1 A2 A3 (c2 - c3) (c3 - c1) (c1 - c2) * G2) := by
  have hR := r.R
  unfold NN LL ll
  linear_combination -hR

/-- the height of body 3 -/
theorem Rel.h3 (r : Rel m1 m2 m3 A1 A2 A3 c1 c2 c3 G1 G2 G3 t1 t2 t3 f th V) :
    c3 * NN A1 A2 A3 G1 G2 G3 = A3 * (LL A1 A2 A3 (c2 - c3) (c3 - c1) (c1 - c2) G1 G2 G3 - ll A1 A2 A3 (c2 - c3) (c3 - c1) (c1 - c2) * G3) := by
  have hR := r.R
  unfold NN LL ll
  linear_combination -hR

/-- **the sum in the energy is a polynomial of the shape** -/
theorem Rel.Q3 (r : Rel m1 m2 m3 A1 A2 A3 c1 c2 c3 G1 G2 G3 t1 t2 t3 f th V) :
    m1 * A1 * c1 + m2 * A2 * c2 + m3 * A3 * c3 = m2 * A2 * (c2 - c3) - m1 * A1 * (c3 - c1) := by
  linear_combination c3 * r.ctr

end Ring

end K40W
