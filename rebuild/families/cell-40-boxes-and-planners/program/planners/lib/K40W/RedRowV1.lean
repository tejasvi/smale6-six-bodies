import K40W.FoldV1

set_option autoImplicit false

/-!
# `K40W.RedRowV1` (k40Leaf1, 2026-12-23): the reduced row, and the true root letters of a datum

For the leaves of the cubic chart in the form of the count program ke1c (cell40lead3): the row `RR` divided by `(X1 X2 X3) ^ 2`, which has no zeros of its own at `X = 0`:
`RRr = sum Ak (Bj - Bi) Xi Xj hk`, `hk = ± αk σk ^ 3`, with root letters `σk ^ 2 dk = 1` (then `ρk = σk ^ 3`).
* `RR_red`: `RR = (X1 X2 X3) ^ 2 RRr`, over every commutative ring;
* `Let3`: the letters in two directions (`D2`) with `σk` in place of `ρk`; `lift_let3`: they exist;
* **`Good`**: the letters `σ1, σ2, σ3` that belong to a datum: ALL SIGNS ARE PLUS: the row, the values for T2 (`Vals`), `J = 0` for the three forms of `D`, for one real `f = ± m5`;
* **`CubAt.good`**: every datum has such letters; `Good.neg`: they are fixed up to one common sign. So "sign pairs" are names relative to approximations of the roots, and a cover may carry masks;
* **`noU_of_good`**: `NoU` from "no good letters in the disc".
-/

namespace K40W

open K40F K40COV TrivSqZeroExt RGC.K40B.Chart

section Ring

variable {R : Type} [CommRing R]

/-- **the reduced row** -/
def RRr (A2 A3 X1 X2 X3 h1 h2 h3 : R) : R :=
  (A3 * X3 ^ 2 - A2 * X2 ^ 2) * (X2 * X3) * h1 + A2 * (X1 ^ 2 - A3 * X3 ^ 2) * (X3 * X1) * h2 + A3 * (A2 * X2 ^ 2 - X1 ^ 2) * (X1 * X2) * h3

theorem RR_red (A2 A3 X1 X2 X3 h1 h2 h3 : R) :
    RR 1 A2 A3 X1 X2 X3 ((X2 * X3) ^ 3 * h1) ((X3 * X1) ^ 3 * h2) ((X1 * X2) ^ 3 * h3) = (X1 * X2 * X3) ^ 2 * RRr A2 A3 X1 X2 X3 h1 h2 h3 := by unfold RR RRr; ring

/-- the cubes made of the letters -/
def gg (Xi Xj α σ : R) : R := (Xi * Xj) ^ 3 * (α * σ ^ 3)

end Ring

/-! ## 1. the letters in two directions -/

/-- **the letters of a leaf in two directions**, root letters `σk ^ 2 dk = 1` -/
structure Let3 (c : Fin 6) (x y : ℝ) (A2 A3 w2 w3 u v α1 α2 α3 σ1 σ2 σ3 : ℂ) (B2 B3 z2 z3 V a1 a2 a3 s1 s2 s3 : D2) : Prop where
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
  hs1 : s1.fst = σ1
  hs2 : s2.fst = σ2
  hs3 : s3.fst = σ3
  e1 : a1 ^ 2 * (B2 - B3) ^ 3 = 1
  e2 : a2 ^ 2 * (B3 - 1) ^ 3 = 1
  e3 : a3 ^ 2 * (1 - B2) ^ 3 = 1
  f1 : s1 ^ 2 * (cX3 c (mk2 u 0 1) V ^ 2 - cX2 c (mk2 u 0 1) V ^ 2) = 1
  f2 : s2 ^ 2 * (cX1 c (mk2 u 0 1) V ^ 2 - cX3 c (mk2 u 0 1) V ^ 2) = 1
  f3 : s3 ^ 2 * (cX2 c (mk2 u 0 1) V ^ 2 - cX1 c (mk2 u 0 1) V ^ 2) = 1

/-! ## 2. the good letters -/

/-- **the root letters that belong to a datum** at a point of the chart `c`: all signs are plus -/
structure Good (c : Fin 6) (x y : ℝ) (A2 A3 w2 w3 u v α1 α2 α3 σ1 σ2 σ3 : ℂ) (f V : ℝ) : Prop where
  d1 : σ1 ^ 2 * (cX3 c u v ^ 2 - cX2 c u v ^ 2) = 1
  d2 : σ2 ^ 2 * (cX1 c u v ^ 2 - cX3 c u v ^ 2) = 1
  d3 : σ3 ^ 2 * (cX2 c u v ^ 2 - cX1 c u v ^ 2) = 1
  row : RRr A2 A3 (cX1 c u v) (cX2 c u v) (cX3 c u v) (α1 * σ1 ^ 3) (α2 * σ2 ^ 3) (α3 * σ3 ^ 3) = 0
  vals : Vals (x : ℂ) (y : ℂ) A2 A3 w2 w3 (cX1 c u v) (cX2 c u v) (cX3 c u v) (gg (cX2 c u v) (cX3 c u v) α1 σ1) (gg (cX3 c u v) (cX1 c u v) α2 σ2) (gg (cX1 c u v) (cX2 c u v) α3 σ3) f V
  jj : ∀ B2 B3 z2 z3 Y a1 a2 a3 s1 s2 s3 : D2, Let3 c x y A2 A3 w2 w3 u v α1 α2 α3 σ1 σ2 σ3 B2 B3 z2 z3 Y a1 a2 a3 s1 s2 s3 → ∀ Y1 Y2 Y3 : D2, Y1 = cX1 c (mk2 u 0 1) Y →
    Y2 = cX2 c (mk2 u 0 1) Y → Y3 = cX3 c (mk2 u 0 1) Y →
    JJ (RRr B2 B3 Y1 Y2 Y3 (a1 * s1 ^ 3) (a2 * s2 ^ 3) (a3 * s3 ^ 3)) (dd1 (mk2 (x : ℂ) 0 0) (mk2 (y : ℂ) 0 0) B2 B3 z2 z3 Y2 Y3) (NN 1 B2 B3 (gg Y2 Y3 a1 s1) (gg Y3 Y1 a2 s2) (gg Y1 Y2 a3 s3)) = 0 ∧
    JJ (RRr B2 B3 Y1 Y2 Y3 (a1 * s1 ^ 3) (a2 * s2 ^ 3) (a3 * s3 ^ 3)) (dd2 (mk2 (y : ℂ) 0 0) B3 z3 Y1 Y3) (NN 1 B2 B3 (gg Y2 Y3 a1 s1) (gg Y3 Y1 a2 s2) (gg Y1 Y2 a3 s3)) = 0 ∧
    JJ (RRr B2 B3 Y1 Y2 Y3 (a1 * s1 ^ 3) (a2 * s2 ^ 3) (a3 * s3 ^ 3)) (dd3 (mk2 (x : ℂ) 0 0) B2 z2 Y1 Y2) (NN 1 B2 B3 (gg Y2 Y3 a1 s1) (gg Y3 Y1 a2 s2) (gg Y1 Y2 a3 s3)) = 0

section Cx

variable {c : Fin 6} {x y : ℝ} {A2 A3 w2 w3 u v α1 α2 α3 σ1 σ2 σ3 : ℂ} {φ V f : ℝ}

theorem sgn_cube (e : Bool) : sgn e ^ 3 = sgn e := by linear_combination sgn e * sgn_sq e

theorem mk2_sgn_sq (e : Bool) : (mk2 (sgn e) 0 0 : D2) ^ 2 = 1 := by
  rw [pow_two]
  refine D2.ext ?_ ?_ ?_
  · rw [fst_mul, mk2_fst, fst_one, ← pow_two, sgn_sq]
  · rw [D2.mul1, mk2_fst, mk2_1, D2.one1]; ring
  · rw [D2.mul2, mk2_fst, mk2_2, D2.one2]; ring

/-- a nonzero factor of a number that a direction keeps at 0 can be taken out -/
theorem dir_cancel {α β : ℂ} {S T : D2} (h : dirMap α β (S * T) = 0) (hS : S.fst ≠ 0) : dirMap α β T = 0 := by
  have hu : IsUnit (dirMap α β S) := TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (by rw [dirMap_fst]; exact isUnit_iff_ne_zero.mpr hS)
  rw [map_mul] at h
  exact (hu.mul_right_eq_zero).mp h

/-- **every datum has good letters** -/
theorem CubAt.good (P : CubAt c x y A2 A3 w2 w3 u v φ V) (hφ : 0 < φ) (hx : 0 < x) (hy : 0 < y) (a1 : α1 ^ 2 * (A2 - A3) ^ 3 = 1) (a2 : α2 ^ 2 * (A3 - 1) ^ 3 = 1)
    (a3 : α3 ^ 2 * (1 - A2) ^ 3 = 1) : ∃ (σ1 σ2 σ3 : ℂ) (f : ℝ), (f = φ ∨ f = -φ) ∧ Good c x y A2 A3 w2 w3 u v α1 α2 α3 σ1 σ2 σ3 f V := by
  have one {d : ℂ} (hd : d ≠ 0) : ∃ σ : ℂ, σ ^ 2 * d = 1 := by
    obtain ⟨σ, h⟩ := IsAlgClosed.exists_pow_nat_eq (d⁻¹) (n := 2) (by norm_num)
    exact ⟨σ, by rw [h, inv_mul_cancel₀ hd]⟩
  have cu {σ d : ℂ} (h : σ ^ 2 * d = 1) : (σ ^ 3) ^ 2 * d ^ 3 = 1 := by
    calc (σ ^ 3) ^ 2 * d ^ 3 = (σ ^ 2 * d) ^ 3 := by ring
      _ = 1 := by rw [h, one_pow]
  have cu2 {σ d : D2} (h : σ ^ 2 * d = 1) : (σ ^ 3) ^ 2 * d ^ 3 = 1 := by
    calc (σ ^ 3) ^ 2 * d ^ 3 = (σ ^ 2 * d) ^ 3 := by ring
      _ = 1 := by rw [h, one_pow]
  obtain ⟨t1, h1⟩ := one P.d1
  obtain ⟨t2, h2⟩ := one P.d2
  obtain ⟨t3, h3⟩ := one P.d3
  obtain ⟨e2, e3, f, hf, hT, hV, hD⟩ := P.dir hx hy (α1 := α1) (α2 := α2) (α3 := α3) (ρ1 := t1 ^ 3) (ρ2 := t2 ^ 3) (ρ3 := t3 ^ 3) ⟨a1, a2, a3, cu h1, cu h2, cu h3⟩
  have hfn : (f : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    rcases hf with h | h <;> rw [h] <;> [exact hφ.ne'; exact neg_ne_zero.mpr hφ.ne']
  have n1 := P.n1; have n2 := P.n2; have n3 := P.n3
  have hS : (cX1 c u v * cX2 c u v * cX3 c u v) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero (mul_ne_zero n1 n2) n3)
  have G1 : α1 * (cX2 c u v * cX3 c u v) ^ 3 * t1 ^ 3 = gg (cX2 c u v) (cX3 c u v) α1 t1 := by unfold gg; ring
  have G2 : sgn e2 * (α2 * (cX3 c u v * cX1 c u v) ^ 3 * t2 ^ 3) = gg (cX3 c u v) (cX1 c u v) α2 (sgn e2 * t2) := by
    unfold gg; linear_combination (-(α2 * (cX3 c u v * cX1 c u v) ^ 3 * t2 ^ 3)) * sgn_cube e2
  have G3 : sgn e3 * (α3 * (cX1 c u v * cX2 c u v) ^ 3 * t3 ^ 3) = gg (cX1 c u v) (cX2 c u v) α3 (sgn e3 * t3) := by
    unfold gg; linear_combination (-(α3 * (cX1 c u v * cX2 c u v) ^ 3 * t3 ^ 3)) * sgn_cube e3
  refine ⟨t1, sgn e2 * t2, sgn e3 * t3, f, hf, h1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mul_pow, sgn_sq, one_mul]; exact h2
  · rw [mul_pow, sgn_sq, one_mul]; exact h3
  · refine (mul_eq_zero.mp ?_).resolve_left hS
    rw [← RR_red]
    rw [← RR_eq, G1, G2, G3] at hT
    exact hT
  · rw [G1, G2, G3] at hV; exact hV
  · intro B2 B3 z2 z3 Y b1 b2 b3 s1 s2 s3 L Y1 Y2 Y3 y1 y2 y3
    have L' : Let2 c x y A2 A3 w2 w3 u v α1 α2 α3 (t1 ^ 3) (t2 ^ 3) (t3 ^ 3) B2 B3 z2 z3 Y b1 b2 b3 (s1 ^ 3) (mk2 (sgn e2) 0 0 * s2 ^ 3) (mk2 (sgn e3) 0 0 * s3 ^ 3) := by
      refine ⟨L.hB2, L.hB3, L.hz2, L.hz3, L.k2, L.k3, L.hv, L.cub, L.ha1, L.ha2, L.ha3, ?_, ?_, ?_, L.e1, L.e2, L.e3, cu2 L.f1, ?_, ?_⟩
      · rw [fst_pow, L.hs1]
      · rw [fst_mul, fst_pow, L.hs2, mk2_fst, mul_pow, sgn_cube, ← mul_assoc, ← pow_two, sgn_sq, one_mul]
      · rw [fst_mul, fst_pow, L.hs3, mk2_fst, mul_pow, sgn_cube, ← mul_assoc, ← pow_two, sgn_sq, one_mul]
      · rw [mul_pow, mk2_sgn_sq, one_mul]; exact cu2 L.f2
      · rw [mul_pow, mk2_sgn_sq, one_mul]; exact cu2 L.f3
    obtain ⟨α, β, d⟩ := hD B2 B3 z2 z3 Y b1 b2 b3 _ _ _ L'
    rw [← y1, ← y2, ← y3] at d
    have q1 : g1D Y2 Y3 b1 (s1 ^ 3) = gg Y2 Y3 b1 s1 := by unfold g1D gg; ring
    have q2 : g2D e2 Y3 Y1 b2 (mk2 (sgn e2) 0 0 * s2 ^ 3) = gg Y3 Y1 b2 s2 := by
      unfold g2D gg; linear_combination (b2 * (Y3 * Y1) ^ 3 * s2 ^ 3) * mk2_sgn_sq e2
    have q3 : g3D e3 Y1 Y2 b3 (mk2 (sgn e3) 0 0 * s3 ^ 3) = gg Y1 Y2 b3 s3 := by
      unfold g3D gg; linear_combination (b3 * (Y1 * Y2) ^ 3 * s3 ^ 3) * mk2_sgn_sq e3
    rw [q1, q2, q3] at d
    have hR : dirMap α β (RRr B2 B3 Y1 Y2 Y3 (b1 * s1 ^ 3) (b2 * s2 ^ 3) (b3 * s3 ^ 3)) = 0 := by
      refine dir_cancel (S := (Y1 * Y2 * Y3) ^ 2) ?_ ?_
      · rw [← RR_red]; exact d.R
      · rw [fst_pow, fst_mul, fst_mul, y1, y2, y3, fst2_cX1, fst2_cX2, fst2_cX3, L.hv, mk2_fst]; exact hS
    exact ⟨jj_zero d.nt hfn hR d.F1, jj_zero d.nt hfn hR d.F2, jj_zero d.nt hfn hR d.F3⟩

/-- `J` under a change of the common sign -/
theorem JJ_neg (R D N : D2) : JJ (-R) D (-N) = JJ R D N := by
  unfold JJ
  rw [fst_neg, snd_neg, snd_neg, Prod.fst_neg, Prod.snd_neg, Prod.fst_neg, Prod.snd_neg]; ring

/-- **the good letters are fixed up to one common sign** -/
theorem Good.neg (g : Good c x y A2 A3 w2 w3 u v α1 α2 α3 σ1 σ2 σ3 f V) : Good c x y A2 A3 w2 w3 u v α1 α2 α3 (-σ1) (-σ2) (-σ3) (-f) V := by
  have n (Xi Xj α σ : ℂ) : gg Xi Xj α (-σ) = -gg Xi Xj α σ := by unfold gg; ring
  have n2 (Xi Xj α σ : D2) : gg Xi Xj α (-σ) = -gg Xi Xj α σ := by unfold gg; ring
  refine ⟨by rw [neg_sq]; exact g.d1, by rw [neg_sq]; exact g.d2, by rw [neg_sq]; exact g.d3, ?_, ?_, ?_⟩
  · have := g.row; unfold RRr at this ⊢; linear_combination -this
  · rw [n, n, n]
    obtain ⟨D1, D2', D3, th, h1, h2, h3, h4⟩ := g.vals
    refine ⟨?_, ?_, ?_, -th, ?_, ?_, ?_, fun c1 c2 c3 i1 i2 i3 => by rw [h4 c1 c2 c3 i1 i2 i3]; ring⟩
    · unfold NN at D1 ⊢; push_cast; linear_combination -D1
    · unfold NN at D2' ⊢; push_cast; linear_combination -D2'
    · unfold NN at D3 ⊢; push_cast; linear_combination -D3
    · unfold s1v at h1 ⊢; push_cast; linear_combination -h1
    · unfold s2v at h2 ⊢; push_cast; linear_combination -h2
    · unfold s3v at h3 ⊢; push_cast; linear_combination -h3
  · intro B2 B3 z2 z3 Y a1 a2 a3 s1 s2 s3 L Y1 Y2 Y3 y1 y2 y3
    have L' : Let3 c x y A2 A3 w2 w3 u v α1 α2 α3 σ1 σ2 σ3 B2 B3 z2 z3 Y a1 a2 a3 (-s1) (-s2) (-s3) :=
      ⟨L.hB2, L.hB3, L.hz2, L.hz3, L.k2, L.k3, L.hv, L.cub, L.ha1, L.ha2, L.ha3, by rw [fst_neg, L.hs1, neg_neg], by rw [fst_neg, L.hs2, neg_neg], by rw [fst_neg, L.hs3, neg_neg],
        L.e1, L.e2, L.e3, by linear_combination L.f1, by linear_combination L.f2, by linear_combination L.f3⟩
    have k := g.jj B2 B3 z2 z3 Y a1 a2 a3 _ _ _ L' Y1 Y2 Y3 y1 y2 y3
    have r : RRr B2 B3 Y1 Y2 Y3 (a1 * (-s1) ^ 3) (a2 * (-s2) ^ 3) (a3 * (-s3) ^ 3) = -RRr B2 B3 Y1 Y2 Y3 (a1 * s1 ^ 3) (a2 * s2 ^ 3) (a3 * s3 ^ 3) := by unfold RRr; ring
    have m : NN 1 B2 B3 (-gg Y2 Y3 a1 s1) (-gg Y3 Y1 a2 s2) (-gg Y1 Y2 a3 s3) = -NN 1 B2 B3 (gg Y2 Y3 a1 s1) (gg Y3 Y1 a2 s2) (gg Y1 Y2 a3 s3) := by unfold NN; ring
    rw [r, n2, n2, n2, m, JJ_neg, JJ_neg, JJ_neg] at k
    exact k

/-- the letters `σ` in two directions exist -/
theorem lift_sq {d : D2} {σ0 : ℂ} (h : σ0 ^ 2 * d.fst = 1) : ∃ σ : D2, σ.fst = σ0 ∧ σ ^ 2 * d = 1 := by
  refine ⟨mk2 σ0 (-(σ0 ^ 3 * d.snd.1) / 2) (-(σ0 ^ 3 * d.snd.2) / 2), rfl, ?_⟩
  have e (a : D2) : a ^ 2 = a * a := pow_two a
  rw [e]
  refine D2.ext ?_ ?_ ?_
  · simp only [fst_mul, mk2_fst, fst_one]; linear_combination h
  · simp only [D2.mul1, fst_mul, mk2_fst, mk2_1, D2.one1]; linear_combination (-(σ0 ^ 2 * d.snd.1)) * h
  · simp only [D2.mul2, fst_mul, mk2_fst, mk2_2, D2.one2]; linear_combination (-(σ0 ^ 2 * d.snd.2)) * h

/-- **letters in two directions exist** over the letters of a leaf -/
theorem lift_let3 (hx : (x : ℂ) ≠ 0) (hy : (y : ℂ) ≠ 0) (k2 : A2 * w2 ^ 2 = (x : ℂ) ^ 2) (k3 : A3 * w3 ^ 2 = (y : ℂ) ^ 2) (hc : wP c w2 w3 + wQ c w2 w3 * u ^ 3 + wJ c w2 w3 * v ^ 3 = 0)
    (hv : v ≠ 0) (a1 : α1 ^ 2 * (A2 - A3) ^ 3 = 1) (a2 : α2 ^ 2 * (A3 - 1) ^ 3 = 1) (a3 : α3 ^ 2 * (1 - A2) ^ 3 = 1) (d1 : σ1 ^ 2 * (cX3 c u v ^ 2 - cX2 c u v ^ 2) = 1)
    (d2 : σ2 ^ 2 * (cX1 c u v ^ 2 - cX3 c u v ^ 2) = 1) (d3 : σ3 ^ 2 * (cX2 c u v ^ 2 - cX1 c u v ^ 2) = 1) :
    ∃ B2 B3 z2 z3 Y b1 b2 b3 s1 s2 s3 : D2, Let3 c x y A2 A3 w2 w3 u v α1 α2 α3 σ1 σ2 σ3 B2 B3 z2 z3 Y b1 b2 b3 s1 s2 s3 := by
  have cu {σ d : ℂ} (h : σ ^ 2 * d = 1) : (σ ^ 3) ^ 2 * d ^ 3 = 1 := by
    calc (σ ^ 3) ^ 2 * d ^ 3 = (σ ^ 2 * d) ^ 3 := by ring
      _ = 1 := by rw [h, one_pow]
  obtain ⟨B2, B3, z2, z3, Y, b1, b2, b3, r1, r2, r3, L⟩ := lift_let2 hx hy k2 k3 hc hv (ρ1 := σ1 ^ 3) (ρ2 := σ2 ^ 3) (ρ3 := σ3 ^ 3) ⟨a1, a2, a3, cu d1, cu d2, cu d3⟩
  obtain ⟨s1, p1, q1⟩ := lift_sq (d := cX3 c (mk2 u 0 1) Y ^ 2 - cX2 c (mk2 u 0 1) Y ^ 2) (σ0 := σ1) (by rw [fst_sub, fst_pow, fst_pow, fst2_cX3, fst2_cX2, mk2_fst, L.hv]; exact d1)
  obtain ⟨s2, p2, q2⟩ := lift_sq (d := cX1 c (mk2 u 0 1) Y ^ 2 - cX3 c (mk2 u 0 1) Y ^ 2) (σ0 := σ2) (by rw [fst_sub, fst_pow, fst_pow, fst2_cX1, fst2_cX3, mk2_fst, L.hv]; exact d2)
  obtain ⟨s3, p3, q3⟩ := lift_sq (d := cX2 c (mk2 u 0 1) Y ^ 2 - cX1 c (mk2 u 0 1) Y ^ 2) (σ0 := σ3) (by rw [fst_sub, fst_pow, fst_pow, fst2_cX2, fst2_cX1, mk2_fst, L.hv]; exact d3)
  exact ⟨B2, B3, z2, z3, Y, b1, b2, b3, s1, s2, s3, ⟨L.hB2, L.hB3, L.hz2, L.hz3, L.k2, L.k3, L.hv, L.cub, L.ha1, L.ha2, L.ha3, p1, p2, p3, L.e1, L.e2, L.e3, q1, q2, q3⟩⟩

end Cx

/-! ## 3. from "no good letters" to `NoU` -/

/-- **`NoU` from "no good letters in the disc"**: the master rule for every mixture of tests -/
theorem noU_of_good {c : Fin 6} {x y s : ℝ} {b2 b3 : Bool} {A2 A3 w2 w3 L α1 α2 α3 : ℂ} {D : Set ℂ} (hx : 0 < x) (hy : 0 < y) (a1 : α1 ^ 2 * (A2 - A3) ^ 3 = 1)
    (a2 : α2 ^ 2 * (A3 - 1) ^ 3 = 1) (a3 : α3 ^ 2 * (1 - A2) ^ 3 = 1)
    (h : ∀ u ∈ D, ∀ κ r : ℂ, Reg c w2 w3 L u κ r → ∀ φ V t f : ℝ, RealNum x y s b2 b3 φ V t → (f = φ ∨ f = -φ) → ∀ σ1 σ2 σ3 : ℂ,
      Good c x y A2 A3 w2 w3 u (L * r) α1 α2 α3 σ1 σ2 σ3 f V → False) : NoU c x y s b2 b3 A2 A3 w2 w3 L D := by
  intro u hu κ r h1 h2 h3 h4 h5 h6 φ V t hR P
  obtain ⟨σ1, σ2, σ3, f, hf, g⟩ := P.good hR.φ_pos hx hy a1 a2 a3
  exact h u hu κ r ⟨h1, h2, h3, h4, h5, h6⟩ φ V t f hR hf σ1 σ2 σ3 g

end K40W
