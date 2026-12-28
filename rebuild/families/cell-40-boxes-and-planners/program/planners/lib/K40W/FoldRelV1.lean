import K40W.ShapeV1
import K40W.FoldDualV1

set_option autoImplicit false

/-!
# `K40W.FoldRelV1` (k40Leaf1, 2026-12-23): the first order of a datum in the letters of a leaf

Third piece of the fold test T3 (cell 40). A datum has a solution of the relations `Rel` over the dual numbers, with constant masses and constant `m5`, whose base is the datum and whose
first order is not trivial.
* `RelDual`: such a solution; **`WDat.rel_dual`**: every `WDat` has one (from `EdgeDat.fold`, `red_dual`, `rel_of_red`);
* `CubDual`: the same with the letters `w', X'` of the cubic chart (`t' = w' X' ^ 3`); **`cub_dual`**; `CubDual.scale`: every constant scale.
"Not trivial" is said without a scale: `A2` moves, or one of the ratios of the heights (of the `X`) moves.
-/

namespace K40W

open K40F K40COV TrivSqZeroExt RGC.K40B.Chart

/-- **the first order of the relations**: a solution over the dual numbers with base the datum, constant masses, constant `m5`, not trivial -/
structure RelDual (x y φ : ℝ) (A2 A3 c1 c2 c3 G1 G2 G3 t1 t2 t3 : ℂ) (A2' A3' c1' c2' c3' G1' G2' G3' t1' t2' t3' th' V' : DualNumber ℂ) : Prop where
  rel : Rel 1 (mkD (x : ℂ) 0) (mkD (y : ℂ) 0) 1 A2' A3' c1' c2' c3' G1' G2' G3' t1' t2' t3' (mkD (φ : ℂ) 0) th' V'
  a2 : A2'.fst = A2
  a3 : A3'.fst = A3
  hc1 : c1'.fst = c1
  hc2 : c2'.fst = c2
  hc3 : c3'.fst = c3
  g1 : G1'.fst = G1
  g2 : G2'.fst = G2
  g3 : G3'.fst = G3
  ht1 : t1'.fst = t1
  ht2 : t2'.fst = t2
  ht3 : t3'.fst = t3
  nt : ¬ (A2'.snd = 0 ∧ c2'.snd * c1 = c2 * c1'.snd ∧ c3'.snd * c1 = c3 * c1'.snd)

/-- **every `WDat` has a first order** -/
theorem WDat.rel_dual {x y s : ℝ} {b2 b3 : Bool} {w2 w3 : ℂ} {r : RedN ℂ} (h : WDat x y s b2 b3 w2 w3 r) (hx : 0 < x) (hy : 0 < y) :
    ∃ (φ V t : ℝ) (c1 c2 c3 G1 G2 G3 t1 t2 t3 th : ℂ), 0 < φ ∧ 0 < V ∧ 1 < t ∧ SLink s t b2 b3 ∧ HoelV x y φ V t ∧
      Rel 1 (x : ℂ) (y : ℂ) 1 r.N r.F c1 c2 c3 G1 G2 G3 t1 t2 t3 (φ : ℂ) th (V : ℂ) ∧ NN 1 r.N r.F G1 G2 G3 ≠ 0 ∧
      ∃ (A2' A3' c1' c2' c3' G1' G2' G3' t1' t2' t3' th' V' : DualNumber ℂ),
        RelDual x y φ r.N r.F c1 c2 c3 G1 G2 G3 t1 t2 t3 A2' A3' c1' c2' c3' G1' G2' G3' t1' t2' t3' th' V' := by
  obtain ⟨φ, V, t, hf, hV, hφ, hV0, ht, hl, hH⟩ := h.hoel
  obtain ⟨f', V', hnu, hphi, -, -⟩ := h.edge.rdat
  obtain ⟨tl, τ, hL, hne, -, -⟩ := h.edge.fold
  have hok := h.edge.ok
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hy' : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hφ' : (φ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hφ.ne'
  obtain ⟨l', Rd⟩ := red_dual hok hL (i := (y : ℂ)⁻¹) (by rw [hphi]; exact mul_inv_cancel₀ hy')
  obtain ⟨n1, -, n3, n4, -⟩ := red_ne hok
  change Red r.nu r.phi r.f r.l r.N r.F r.x r.y r.a r.b r.g r.h r.k at hok
  rw [hnu, hphi, hf] at hok Rd
  have R := rel_of_red (V := (V : ℂ)) hok hV (ρ := 1) (σ := 1) (one_mul 1)
  have R' := rel_of_red Rd rfl (ρ := (1 : DualNumber ℂ)) (σ := 1) (one_mul 1)
  refine ⟨φ, V, t, _, _, _, _, _, _, _, _, _, _, hφ, hV0, ht, hl, hH, R, fun hN => ?_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨R', rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have k := R.F3
    rw [hN, mul_zero] at k
    have k' : (φ : ℂ) * ((x : ℂ) * (r.N * (r.h - 1))) = 0 := by linear_combination -k
    exact h.edge.star.1 (sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp k').resolve_left hφ')).resolve_left hx')).resolve_left n1))
  · simp only [fst_pow, fst_one]
  · simp only [fst_mul, fst_pow, fst_one, fst_mkD]
  · simp only [fst_mul, fst_pow, fst_one, fst_mkD]
  · simp only [fst_mul, fst_pow, fst_one, fst_mkD]
  · simp only [fst_mul, fst_pow, fst_one, fst_mkD]
  · simp only [fst_mul, fst_pow, fst_one, fst_mkD]
  · simp only [fst_pow, fst_one]
  · simp only [fst_mul, fst_pow, fst_one, fst_mkD]
  · simp only [fst_mul, fst_pow, fst_one, fst_mkD]
  · rintro ⟨e1, e2, e3⟩
    simp only [one_pow, one_mul, mul_one, snd_one, mul_zero, snd_mkD] at e1 e2 e3
    exact hne ⟨(mul_eq_zero.mp e1).resolve_left n1, (mul_eq_zero.mp e2).resolve_left n3, (mul_eq_zero.mp e3).resolve_left n4⟩

/-- **the first order in the letters of the cubic chart** -/
structure CubDual (x y φ : ℝ) (A2 A3 w2 w3 X1 X2 X3 G1 G2 G3 : ℂ) (A2' A3' w2' w3' X1' X2' X3' c1' c2' c3' G1' G2' G3' t1' t2' t3' th' V' : DualNumber ℂ) : Prop where
  cub : Cub 1 (mkD (x : ℂ) 0) (mkD (y : ℂ) 0) 1 A2' A3' 1 w2' w3' X1' X2' X3' c1' c2' c3' G1' G2' G3' t1' t2' t3' (mkD (φ : ℂ) 0) th' V'
  k2 : A2' * w2' ^ 2 = mkD (x : ℂ) 0 ^ 2
  k3 : A3' * w3' ^ 2 = mkD (y : ℂ) 0 ^ 2
  a2 : A2'.fst = A2
  a3 : A3'.fst = A3
  hw2 : w2'.fst = w2
  hw3 : w3'.fst = w3
  x1 : X1'.fst = X1
  x2 : X2'.fst = X2
  x3 : X3'.fst = X3
  g1 : G1'.fst = G1
  g2 : G2'.fst = G2
  g3 : G3'.fst = G3
  nt : ¬ (A2'.snd = 0 ∧ X2'.snd * X1 = X2 * X1'.snd ∧ X3'.snd * X1 = X3 * X1'.snd)

/-- `t ^ 2 = (w X ^ 3) ^ 2` over every commutative ring -/
theorem t_letters {R : Type} [CommRing R] {t A c m w X i : R} (s : t ^ 2 * (A * c ^ 3) = m ^ 2) (hx : X ^ 2 * c = 1) (hw : A * w ^ 2 = m ^ 2) (hi : m * i = 1) : t ^ 2 = (w * X ^ 3) ^ 2 := by
  have e1 : t ^ 2 * c ^ 3 = w ^ 2 := by
    have e0 : (t ^ 2 * c ^ 3 - w ^ 2) * m ^ 2 = 0 := by linear_combination (-(t ^ 2 * c ^ 3 - w ^ 2)) * hw + w ^ 2 * s - w ^ 2 * hw
    linear_combination i ^ 2 * e0 - (t ^ 2 * c ^ 3 - w ^ 2) * (m * i + 1) * hi
  linear_combination X ^ 6 * e1 - t ^ 2 * ((X ^ 2 * c) ^ 2 + X ^ 2 * c + 1) * hx

theorem ne_of_mul_one {a b : ℂ} (h : a ^ 2 * b = 1) : a ≠ 0 := fun h0 => by rw [h0] at h; norm_num at h

/-- the ratio of two heights is constant when the ratio of the two letters is -/
theorem ratio_c {X Y c d : ℂ} {X' Y' c' d' : DualNumber ℂ} (h1 : X' ^ 2 * c' = 1) (h2 : Y' ^ 2 * d' = 1) (eX : X'.fst = X) (eY : Y'.fst = Y) (ec : c'.fst = c) (ed : d'.fst = d)
    (hr : Y'.snd * X = Y * X'.snd) : d'.snd * c = d * c'.snd := by
  have p (Z e : DualNumber ℂ) (h : Z ^ 2 * e = 1) : Z.fst ^ 2 * e.fst = 1 ∧ 2 * Z.fst * Z.snd * e.fst + Z.fst ^ 2 * e.snd = 0 := by
    rw [pow_two] at h
    constructor
    · have k := congrArg TrivSqZeroExt.fst h
      simp only [fst_mul, fst_one] at k
      linear_combination k
    · have k := congrArg TrivSqZeroExt.snd h
      simp only [fst_mul, DualNumber.snd_mul, snd_one] at k
      linear_combination k
  obtain ⟨a1, a2⟩ := p _ _ h1
  obtain ⟨b1, b2⟩ := p _ _ h2
  rw [eX, ec] at a1 a2
  rw [eY, ed] at b1 b2
  have n1 := ne_of_mul_one a1
  have n2 := ne_of_mul_one b1
  refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 n1) (pow_ne_zero 2 n2)) ?_
  linear_combination (X ^ 2 * c) * b2 - (Y ^ 2 * d) * a2 - 2 * X * Y * c * d * hr

/-- **the first order in the letters `X`** of a point of the cubic -/
theorem cub_dual {x y φ : ℝ} {A2 A3 w2 w3 X1 X2 X3 c1 c2 c3 G1 G2 G3 t1 t2 t3 th V : ℂ} (hx : (x : ℂ) ≠ 0) (hy : (y : ℂ) ≠ 0)
    (C : Cub 1 (x : ℂ) (y : ℂ) 1 A2 A3 1 w2 w3 X1 X2 X3 c1 c2 c3 G1 G2 G3 t1 t2 t3 (φ : ℂ) th V) (e2 : A2 * w2 ^ 2 = (x : ℂ) ^ 2) (e3 : A3 * w3 ^ 2 = (y : ℂ) ^ 2)
    {A2' A3' c1' c2' c3' G1' G2' G3' t1' t2' t3' th' V' : DualNumber ℂ} (D : RelDual x y φ A2 A3 c1 c2 c3 G1 G2 G3 t1 t2 t3 A2' A3' c1' c2' c3' G1' G2' G3' t1' t2' t3' th' V') :
    ∃ w2' w3' X1' X2' X3' : DualNumber ℂ, CubDual x y φ A2 A3 w2 w3 X1 X2 X3 G1 G2 G3 A2' A3' w2' w3' X1' X2' X3' c1' c2' c3' G1' G2' G3' t1' t2' t3' th' V' := by
  obtain ⟨w2', p2, q2⟩ := lift_w (A := A2') (w0 := w2) (m := (x : ℂ)) (by rw [D.a2]; exact e2) hx
  obtain ⟨w3', p3, q3⟩ := lift_w (A := A3') (w0 := w3) (m := (y : ℂ)) (by rw [D.a3]; exact e3) hy
  obtain ⟨X1', u1, v1⟩ := lift_sqrtinv (c := c1') (X0 := X1) (by rw [D.hc1]; exact C.x1)
  obtain ⟨X2', u2, v2⟩ := lift_sqrtinv (c := c2') (X0 := X2) (by rw [D.hc2]; exact C.x2)
  obtain ⟨X3', u3, v3⟩ := lift_sqrtinv (c := c3') (X0 := X3) (by rw [D.hc3]; exact C.x3)
  have n1 := ne_of_mul_one C.x1; have n2 := ne_of_mul_one C.x2; have n3 := ne_of_mul_one C.x3
  have w2n : w2 ≠ 0 := fun h0 => pow_ne_zero 2 hx (by rw [← e2, h0]; ring)
  have w3n : w3 ≠ 0 := fun h0 => pow_ne_zero 2 hy (by rw [← e3, h0]; ring)
  have ix : (mkD (x : ℂ) 0) * mkD (x : ℂ)⁻¹ 0 = 1 := TrivSqZeroExt.ext (by simp only [fst_mul, fst_mkD, fst_one]; exact mul_inv_cancel₀ hx)
    (by simp only [DualNumber.snd_mul, fst_mkD, snd_mkD, snd_one]; ring)
  have iy : (mkD (y : ℂ) 0) * mkD (y : ℂ)⁻¹ 0 = 1 := TrivSqZeroExt.ext (by simp only [fst_mul, fst_mkD, fst_one]; exact mul_inv_cancel₀ hy)
    (by simp only [DualNumber.snd_mul, fst_mkD, snd_mkD, snd_one]; ring)
  have f1 : t1' = 1 * X1' ^ 3 := by
    refine dsq_eq (t_letters D.rel.s1 v1 (by ring) (one_mul 1)) ?_ ?_
    · rw [D.ht1, C.e1, fst_mul, fst_pow, u1, fst_one]
    · rw [fst_mul, fst_pow, u1, fst_one, one_mul]; exact pow_ne_zero 3 n1
  have f2 : t2' = w2' * X2' ^ 3 := by
    refine dsq_eq (t_letters D.rel.s2 v2 q2 ix) ?_ ?_
    · rw [D.ht2, C.e2, fst_mul, fst_pow, u2, p2]
    · rw [fst_mul, fst_pow, u2, p2]; exact mul_ne_zero w2n (pow_ne_zero 3 n2)
  have f3 : t3' = w3' * X3' ^ 3 := by
    refine dsq_eq (t_letters D.rel.s3 v3 q3 iy) ?_ ?_
    · rw [D.ht3, C.e3, fst_mul, fst_pow, u3, p3]
    · rw [fst_mul, fst_pow, u3, p3]; exact mul_ne_zero w3n (pow_ne_zero 3 n3)
  refine ⟨w2', w3', X1', X2', X3', ⟨D.rel, v1, v2, v3, f1, f2, f3⟩, q2, q3, D.a2, D.a3, p2, p3, u1, u2, u3, D.g1, D.g2, D.g3, fun ⟨h1, h2, h3⟩ => D.nt ⟨h1, ?_, ?_⟩⟩
  · exact ratio_c v1 v2 u1 u2 D.hc1 D.hc2 h2
  · exact ratio_c v1 v3 u1 u3 D.hc1 D.hc3 h3

/-- every constant scale of the letters -/
theorem CubDual.scale {x y φ : ℝ} {A2 A3 w2 w3 X1 X2 X3 G1 G2 G3 : ℂ} {A2' A3' w2' w3' X1' X2' X3' c1' c2' c3' G1' G2' G3' t1' t2' t3' th' V' : DualNumber ℂ}
    (D : CubDual x y φ A2 A3 w2 w3 X1 X2 X3 G1 G2 G3 A2' A3' w2' w3' X1' X2' X3' c1' c2' c3' G1' G2' G3' t1' t2' t3' th' V') {σ : ℂ} (hσ : σ ≠ 0) :
    ∃ (X1' X2' X3' c1' c2' c3' G1' G2' G3' t1' t2' t3' th' : DualNumber ℂ),
      CubDual x y φ A2 A3 w2 w3 (σ * X1) (σ * X2) (σ * X3) (σ ^ 3 * G1) (σ ^ 3 * G2) (σ ^ 3 * G3) A2' A3' w2' w3' X1' X2' X3' c1' c2' c3' G1' G2' G3' t1' t2' t3' th' V' := by
  have hs : (mkD σ⁻¹ 0) * mkD σ 0 = (1 : DualNumber ℂ) := TrivSqZeroExt.ext (by simp only [fst_mul, fst_mkD, fst_one]; exact inv_mul_cancel₀ hσ)
    (by simp only [DualNumber.snd_mul, fst_mkD, snd_mkD, snd_one]; ring)
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ⟨D.cub.scale hs, D.k2, D.k3, D.a2, D.a3, D.hw2, D.hw3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [fst_mul, fst_mkD, D.x1]
  · rw [fst_mul, fst_mkD, D.x2]
  · rw [fst_mul, fst_mkD, D.x3]
  · rw [fst_mul, fst_pow, fst_mkD, D.g1]
  · rw [fst_mul, fst_pow, fst_mkD, D.g2]
  · rw [fst_mul, fst_pow, fst_mkD, D.g3]
  · rintro ⟨h1, h2, h3⟩
    refine D.nt ⟨h1, ?_, ?_⟩
    · simp only [DualNumber.snd_mul, fst_mkD, snd_mkD, D.x1, D.x2] at h2
      refine mul_left_cancel₀ (pow_ne_zero 2 hσ) ?_
      linear_combination h2
    · simp only [DualNumber.snd_mul, fst_mkD, snd_mkD, D.x1, D.x3] at h3
      refine mul_left_cancel₀ (pow_ne_zero 2 hσ) ?_
      linear_combination h3

end K40W
