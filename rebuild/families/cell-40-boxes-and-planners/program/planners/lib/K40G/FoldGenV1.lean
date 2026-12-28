import K40W.CubicV1
import K40W.FoldV1

set_option autoImplicit false

/-!
# `K40G.FoldGenV1` (hDiagLead1, 2026-12-23): the fold test in ANY letters

`K40W.CubAt.fold` gives `J = 0` for letters in two directions of one special form (direction 1 = the parameter `A2`, direction 2 = the unknown of the cubic chart). The scaled charts of the edge and of the curves have
other letters. Here the same for EVERY letters in two directions:
* `Lt2 x y B2 B3 z2 z3 Y1 Y2 Y3 g1 g2 g3`: numbers of `K40W.D2` (value and two derivatives) that satisfy the equations of a point over the masses `1, x, y`: centre row, weights, cubic, the three edges;
* **`fold2`**: at a datum (`CubPt`), for all such letters over its numbers: for ONE sign pair `e2, e3` and `f = ± m5`: the last equation `RR = 0`, the three forms of the light mass, and `J = 0` for the three forms.
  No condition on the two directions (if they are dependent, `J = 0` anyway) and none on the scale of the letters `Y` beyond the scale of the point.
-/

namespace K40G

open K40F K40COV K40W TrivSqZeroExt RGC.K40B.Chart

/-! ## 1. the first order of a datum, only what is needed -/

/-- letters over the dual numbers with the equations of a datum -/
structure DL (x y φ : ℝ) (A2 A3 w2 w3 X1 X2 X3 G1 G2 G3 : DualNumber ℂ) : Prop where
  ctr : 1 + mkD (x : ℂ) 0 * A2 + mkD (y : ℂ) 0 * A3 = 0
  k2 : A2 * w2 ^ 2 = mkD (x : ℂ) 0 ^ 2
  k3 : A3 * w3 ^ 2 = mkD (y : ℂ) 0 ^ 2
  cub : X1 ^ 3 + w2 * X2 ^ 3 + w3 * X3 ^ 3 = 0
  g1 : G1 ^ 2 * ((A2 - A3) * (X3 ^ 2 - X2 ^ 2)) ^ 3 = ((X2 * X3) ^ 3) ^ 2
  g2 : G2 ^ 2 * ((A3 - 1) * (X1 ^ 2 - X3 ^ 2)) ^ 3 = ((X3 * X1) ^ 3) ^ 2
  g3 : G3 ^ 2 * ((1 - A2) * (X2 ^ 2 - X1 ^ 2)) ^ 3 = ((X1 * X2) ^ 3) ^ 2
  RR0 : RR 1 A2 A3 X1 X2 X3 G1 G2 G3 = 0
  F1 : mkD (φ : ℂ) 0 * dd1 (mkD (x : ℂ) 0) (mkD (y : ℂ) 0) A2 A3 w2 w3 X2 X3 = mkD (x : ℂ) 0 * mkD (y : ℂ) 0 * NN 1 A2 A3 G1 G2 G3
  F2 : mkD (φ : ℂ) 0 * dd2 (mkD (y : ℂ) 0) A3 w3 X1 X3 = mkD (x : ℂ) 0 * mkD (y : ℂ) 0 * NN 1 A2 A3 G1 G2 G3
  F3 : mkD (φ : ℂ) 0 * dd3 (mkD (x : ℂ) 0) A2 w2 X1 X2 = mkD (x : ℂ) 0 * mkD (y : ℂ) 0 * NN 1 A2 A3 G1 G2 G3

variable {x y φ : ℝ}

/-- from the first order of the relations -/
theorem DL.of_dual {A2 A3 w2 w3 X1 X2 X3 G1 G2 G3 : ℂ} {A2' A3' w2' w3' X1' X2' X3' c1' c2' c3' G1' G2' G3' t1' t2' t3' th' V' : DualNumber ℂ}
    (D : CubDual x y φ A2 A3 w2 w3 X1 X2 X3 G1 G2 G3 A2' A3' w2' w3' X1' X2' X3' c1' c2' c3' G1' G2' G3' t1' t2' t3' th' V') : DL x y φ A2' A3' w2' w3' X1' X2' X3' G1' G2' G3' := by
  have C := D.cub
  have F1 := C.rel.F1; have F2 := C.rel.F2; have F3 := C.rel.F3
  rw [C.e2, C.e3] at F1; rw [C.e1, C.e3] at F2; rw [C.e1, C.e2] at F3
  refine ⟨by linear_combination C.rel.ctr, D.k2, D.k3, by linear_combination C.cub, C.g1', C.g2', C.g3', C.RR0, ?_, ?_, ?_⟩
  · unfold dd1; linear_combination F1
  · unfold dd2; linear_combination F2
  · unfold dd3; linear_combination F3

/-- the first order multiplied by a number -/
noncomputable def sm (l : ℂ) : DualNumber ℂ →ₐ[ℂ] DualNumber ℂ := TrivSqZeroExt.map (l • LinearMap.id)
theorem sm_fst (l : ℂ) (z : DualNumber ℂ) : (sm l z).fst = z.fst := TrivSqZeroExt.fst_map _ z
theorem sm_snd (l : ℂ) (z : DualNumber ℂ) : (sm l z).snd = l * z.snd := by rw [sm, TrivSqZeroExt.snd_map]; rfl
theorem sm_mkD (l v : ℂ) : sm l (mkD v 0) = mkD v 0 := TrivSqZeroExt.ext (by rw [sm_fst]) (by rw [sm_snd]; show l * 0 = 0; rw [mul_zero])

theorem DL.sm {A2 A3 w2 w3 X1 X2 X3 G1 G2 G3 : DualNumber ℂ} (h : DL x y φ A2 A3 w2 w3 X1 X2 X3 G1 G2 G3) (l : ℂ) :
    DL x y φ (sm l A2) (sm l A3) (sm l w2) (sm l w3) (sm l X1) (sm l X2) (sm l X3) (sm l G1) (sm l G2) (sm l G3) := by
  have hR := congrArg (K40G.sm l) h.RR0
  have f1 := congrArg (K40G.sm l) h.F1; have f2 := congrArg (K40G.sm l) h.F2; have f3 := congrArg (K40G.sm l) h.F3
  unfold RR at hR
  unfold dd1 NN at f1; unfold dd2 NN at f2; unfold dd3 NN at f3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [map_add, map_mul, map_one, map_zero, sm_mkD] using congrArg (K40G.sm l) h.ctr
  · simpa only [map_mul, map_pow, sm_mkD] using congrArg (K40G.sm l) h.k2
  · simpa only [map_mul, map_pow, sm_mkD] using congrArg (K40G.sm l) h.k3
  · simpa only [map_add, map_mul, map_pow, map_zero] using congrArg (K40G.sm l) h.cub
  · simpa only [map_sub, map_mul, map_pow] using congrArg (K40G.sm l) h.g1
  · simpa only [map_sub, map_mul, map_pow, map_one] using congrArg (K40G.sm l) h.g2
  · simpa only [map_sub, map_mul, map_pow, map_one] using congrArg (K40G.sm l) h.g3
  · unfold RR; simpa only [map_add, map_sub, map_mul, map_pow, map_one, map_zero] using hR
  · unfold dd1 NN; simpa only [map_add, map_sub, map_mul, map_pow, map_one, sm_mkD] using f1
  · unfold dd2 NN; simpa only [map_add, map_sub, map_mul, map_pow, map_one, sm_mkD] using f2
  · unfold dd3 NN; simpa only [map_add, map_sub, map_mul, map_pow, map_one, sm_mkD] using f3

/-- every scale of the letters `X` -/
theorem DL.scale {A2 A3 w2 w3 X1 X2 X3 G1 G2 G3 : DualNumber ℂ} (h : DL x y φ A2 A3 w2 w3 X1 X2 X3 G1 G2 G3) (σ : DualNumber ℂ) :
    DL x y φ A2 A3 w2 w3 (σ * X1) (σ * X2) (σ * X3) (σ ^ 3 * G1) (σ ^ 3 * G2) (σ ^ 3 * G3) := by
  obtain ⟨ctr, k2, k3, cub, g1, g2, g3, RR0, F1, F2, F3⟩ := h
  unfold RR at RR0; unfold dd1 NN at F1; unfold dd2 NN at F2; unfold dd3 NN at F3
  refine ⟨ctr, k2, k3, by linear_combination σ ^ 3 * cub, by linear_combination σ ^ 12 * g1, by linear_combination σ ^ 12 * g2, by linear_combination σ ^ 12 * g3, ?_, ?_, ?_, ?_⟩
  · unfold RR; linear_combination σ ^ 7 * RR0
  · unfold dd1 NN; linear_combination σ ^ 3 * F1
  · unfold dd2 NN; linear_combination σ ^ 3 * F2
  · unfold dd3 NN; linear_combination σ ^ 3 * F3

/-! ## 2. letters in two directions -/

/-- **letters in two directions over the masses `1, x, y`** -/
structure Lt2 (x y : ℝ) (B2 B3 z2 z3 Y1 Y2 Y3 g1 g2 g3 : D2) : Prop where
  ctr : 1 + mk2 (x : ℂ) 0 0 * B2 + mk2 (y : ℂ) 0 0 * B3 = 0
  k2 : B2 * z2 ^ 2 = mk2 (x : ℂ) 0 0 ^ 2
  k3 : B3 * z3 ^ 2 = mk2 (y : ℂ) 0 0 ^ 2
  cub : Y1 ^ 3 + z2 * Y2 ^ 3 + z3 * Y3 ^ 3 = 0
  h1 : g1 ^ 2 * ((B2 - B3) * (Y3 ^ 2 - Y2 ^ 2)) ^ 3 = ((Y2 * Y3) ^ 3) ^ 2
  h2 : g2 ^ 2 * ((B3 - 1) * (Y1 ^ 2 - Y3 ^ 2)) ^ 3 = ((Y3 * Y1) ^ 3) ^ 2
  h3 : g3 ^ 2 * ((1 - B2) * (Y2 ^ 2 - Y1 ^ 2)) ^ 3 = ((Y1 * Y2) ^ 3) ^ 2

/-- the sign of a pair as a number of `D2` -/
def sg2 (e : Bool) : D2 := mk2 (sgn e) 0 0

/-- **what holds for one sign pair**: the last equation, the light mass in three forms (`f = ± m5`), `J = 0` in three forms -/
structure Good2 (x y φ : ℝ) (B2 B3 z2 z3 Y1 Y2 Y3 g1 g2 g3 : D2) (f : ℝ) : Prop where
  hf : f = φ ∨ f = -φ
  R : (RR 1 B2 B3 Y1 Y2 Y3 g1 g2 g3).fst = 0
  F1 : (f : ℂ) * (dd1 (mk2 (x : ℂ) 0 0) (mk2 (y : ℂ) 0 0) B2 B3 z2 z3 Y2 Y3).fst = x * y * (NN 1 B2 B3 g1 g2 g3).fst
  F2 : (f : ℂ) * (dd2 (mk2 (y : ℂ) 0 0) B3 z3 Y1 Y3).fst = x * y * (NN 1 B2 B3 g1 g2 g3).fst
  F3 : (f : ℂ) * (dd3 (mk2 (x : ℂ) 0 0) B2 z2 Y1 Y2).fst = x * y * (NN 1 B2 B3 g1 g2 g3).fst
  J1 : JJ (RR 1 B2 B3 Y1 Y2 Y3 g1 g2 g3) (dd1 (mk2 (x : ℂ) 0 0) (mk2 (y : ℂ) 0 0) B2 B3 z2 z3 Y2 Y3) (NN 1 B2 B3 g1 g2 g3) = 0
  J2 : JJ (RR 1 B2 B3 Y1 Y2 Y3 g1 g2 g3) (dd2 (mk2 (y : ℂ) 0 0) B3 z3 Y1 Y3) (NN 1 B2 B3 g1 g2 g3) = 0
  J3 : JJ (RR 1 B2 B3 Y1 Y2 Y3 g1 g2 g3) (dd3 (mk2 (x : ℂ) 0 0) B2 z2 Y1 Y2) (NN 1 B2 B3 g1 g2 g3) = 0

/-- a linear system `2 x 2` hits a given vector, or has a kernel -/
theorem dir_exists (b1 b2 p1 p2 a p : ℂ) (h : ¬ (a = 0 ∧ p = 0)) : ∃ α β l : ℂ, ¬ (α = 0 ∧ β = 0) ∧ α * b1 + β * b2 = l * a ∧ α * p1 + β * p2 = l * p := by
  by_cases hD : b1 * p2 - b2 * p1 = 0
  · by_cases hb : b1 = 0 ∧ b2 = 0
    · obtain ⟨rfl, rfl⟩ := hb
      by_cases hp : p1 = 0 ∧ p2 = 0
      · obtain ⟨rfl, rfl⟩ := hp
        exact ⟨1, 0, 0, by simp, by ring, by ring⟩
      · exact ⟨p2, -p1, 0, fun ⟨h1, h2⟩ => hp ⟨neg_eq_zero.mp h2, h1⟩, by ring, by ring⟩
    · exact ⟨b2, -b1, 0, fun ⟨h1, h2⟩ => hb ⟨neg_eq_zero.mp h2, h1⟩, by ring, by linear_combination -hD⟩
  · refine ⟨(a * p2 - b2 * p) / (b1 * p2 - b2 * p1), (b1 * p - a * p1) / (b1 * p2 - b2 * p1), 1, fun ⟨h1, h2⟩ => h ?_, by rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD]; ring, by rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD]; ring⟩
    have e1 : a * p2 - b2 * p = 0 := (div_eq_zero_iff.mp h1).resolve_right hD
    have e2 : b1 * p - a * p1 = 0 := (div_eq_zero_iff.mp h2).resolve_right hD
    exact ⟨(mul_eq_zero.mp (show (b1 * p2 - b2 * p1) * a = 0 by linear_combination b1 * e1 + b2 * e2)).resolve_left hD,
      (mul_eq_zero.mp (show (b1 * p2 - b2 * p1) * p = 0 by linear_combination p1 * e1 + p2 * e2)).resolve_left hD⟩

theorem unit_of {a : DualNumber ℂ} (h : a.fst ≠ 0) : IsUnit a := TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr h)

/-- the cube of an edge from its square, over the dual numbers -/
theorem edge_unique {g G M Z s : DualNumber ℂ} (h : g ^ 2 * M ^ 3 = Z ^ 2) (h' : G ^ 2 * M ^ 3 = Z ^ 2) (hs : s ^ 2 = 1) (h0 : g.fst = (s * G).fst) (hZ : Z.fst ≠ 0) : g = s * G := by
  have hM : (M ^ 3).fst ≠ 0 := fun h1 => by
    have k := congrArg TrivSqZeroExt.fst h
    rw [fst_mul, h1, mul_zero, fst_pow] at k
    exact pow_ne_zero 2 hZ k.symm
  have hg : g.fst ≠ 0 := fun h1 => by
    have k := congrArg TrivSqZeroExt.fst h
    simp only [fst_mul, fst_pow, h1] at k
    exact pow_ne_zero 2 hZ (by rw [← k]; ring)
  refine dsq_eq ((unit_of hM).mul_right_cancel ?_) h0 (by rw [← h0]; exact hg)
  rw [h, mul_pow, hs, one_mul, h']

/-- **THE FOLD IN ANY LETTERS** -/
theorem fold2 {A2 A3 w2 w3 X1 X2 X3 : ℂ} {V : ℝ} (P : CubPt x y A2 A3 w2 w3 X1 X2 X3 φ V) (hφ : 0 < φ) (hx : 0 < x) (hy : 0 < y) {B2 B3 z2 z3 Y1 Y2 Y3 g1 g2 g3 : D2}
    (L : Lt2 x y B2 B3 z2 z3 Y1 Y2 Y3 g1 g2 g3) (b2 : B2.fst = A2) (b3 : B3.fst = A3) (e2 : z2.fst = w2) (e3 : z3.fst = w3) (y1 : Y1.fst = X1) (y2 : Y2.fst = X2) (y3 : Y3.fst = X3) :
    ∃ (s2 s3 : Bool) (f : ℝ), Good2 x y φ B2 B3 z2 z3 Y1 Y2 Y3 g1 (sg2 s2 * g2) (sg2 s3 * g3) f := by
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hy' : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  obtain ⟨c1, c2, c3, G1, G2, G3, t1, t2, t3, th, C, A2', A3', w2', w3', X1', X2', X3', c1', c2', c3', G1', G2', G3', t1', t2', t3', th', V', D⟩ := P.fold
  have n1 := P.n1; have n2 := P.n2; have n3 := P.n3
  have wn2 : w2 ≠ 0 := fun h0 => pow_ne_zero 2 hx' (by have := congrArg TrivSqZeroExt.fst D.k2; rw [fst_mul, fst_pow, D.hw2, h0, fst_pow, fst_mkD] at this; rw [← this]; ring)
  have wn3 : w3 ≠ 0 := fun h0 => pow_ne_zero 2 hy' (by have := congrArg TrivSqZeroExt.fst D.k3; rw [fst_mul, fst_pow, D.hw3, h0, fst_pow, fst_mkD] at this; rw [← this]; ring)
  -- the signs
  have sgs {g G M Z : ℂ} (h : g ^ 2 * M ^ 3 = Z ^ 2) (h' : G ^ 2 * M ^ 3 = Z ^ 2) (hZ : Z ≠ 0) : ∃ s : Bool, g = sgn s * G := by
    have hM : M ^ 3 ≠ 0 := fun h1 => by rw [h1, mul_zero] at h; exact pow_ne_zero 2 hZ h.symm
    exact eq_sgn_of_sq (mul_right_cancel₀ hM (h.trans h'.symm))
  have fst3 (a b c : D2) (n : ℕ) : (a ^ 2 * (b * c) ^ n).fst = a.fst ^ 2 * (b.fst * c.fst) ^ n := by simp only [fst_mul, fst_pow]
  have q1 := congrArg TrivSqZeroExt.fst L.h1; have q2 := congrArg TrivSqZeroExt.fst L.h2; have q3 := congrArg TrivSqZeroExt.fst L.h3
  simp only [fst_mul, fst_pow, fst_sub, fst_one, b2, b3, y1, y2, y3] at q1 q2 q3
  obtain ⟨s1, h1⟩ := sgs q1 C.g1' (pow_ne_zero 3 (mul_ne_zero n2 n3))
  obtain ⟨s2, h2⟩ := sgs q2 C.g2' (pow_ne_zero 3 (mul_ne_zero n3 n1))
  obtain ⟨s3, h3⟩ := sgs q3 C.g3' (pow_ne_zero 3 (mul_ne_zero n1 n2))
  obtain ⟨f, hf, hf'⟩ : ∃ f : ℝ, (f = φ ∨ f = -φ) ∧ (f : ℂ) = sgn s1 * (φ : ℂ) := by
    cases s1
    · exact ⟨-φ, Or.inr rfl, by simp [sgn]⟩
    · exact ⟨φ, Or.inl rfl, by simp [sgn]⟩
  have hfn : (f : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    rcases hf with h | h <;> rw [h] <;> [exact hφ.ne'; exact neg_ne_zero.mpr hφ.ne']
  -- the direction
  have E := DL.of_dual D
  have hnt : ¬ (A2'.snd = 0 ∧ X2'.snd * X1 - X2 * X1'.snd = 0) := by
    rintro ⟨a0, p0⟩
    refine D.nt ⟨a0, sub_eq_zero.mp p0, ?_⟩
    have hc := congrArg TrivSqZeroExt.snd E.ctr
    simp only [snd_add, DualNumber.snd_mul, fst_mkD, snd_mkD, snd_one, snd_zero, a0, zero_mul, mul_zero, add_zero, zero_add] at hc
    have a3 : A3'.snd = 0 := (mul_eq_zero.mp hc).resolve_left hy'
    have wz {A w : DualNumber ℂ} {m : ℂ} (k : A * w ^ 2 = mkD m 0 ^ 2) (hA : A.snd = 0) (hm : m ≠ 0) : w.snd = 0 := by
      have k0 := congrArg TrivSqZeroExt.fst k
      have k1 := congrArg TrivSqZeroExt.snd k
      rw [pow_two, pow_two] at k0 k1
      simp only [DualNumber.snd_mul, fst_mul, fst_mkD, snd_mkD, hA, zero_mul, add_zero, mul_zero] at k0 k1
      have nz : A.fst * w.fst ≠ 0 := fun h0 => hm (by
        have : m * m = 0 := by rw [← k0]; linear_combination w.fst * h0
        exact mul_self_eq_zero.mp this)
      refine (mul_eq_zero.mp (show (2 * (A.fst * w.fst)) * w.snd = 0 by linear_combination k1)).resolve_left (mul_ne_zero two_ne_zero nz)
    have z2 := wz E.k2 a0 hx'
    have z3 := wz E.k3 a3 hy'
    have k := congrArg TrivSqZeroExt.snd E.cub
    have cu (X : DualNumber ℂ) : X ^ 3 = X * (X * X) := by ring
    rw [cu, cu, cu] at k
    simp only [snd_add, DualNumber.snd_mul, fst_mul, snd_zero, z2, z3, D.hw2, D.hw3, D.x1, D.x2, D.x3] at k
    have k0 : X1 ^ 3 + w2 * X2 ^ 3 + w3 * X3 ^ 3 = 0 := P.cub
    refine sub_eq_zero.mp ((mul_eq_zero.mp (show (3 * (w3 * X3 ^ 2)) * (X3'.snd * X1 - X3 * X1'.snd) = 0 by
      linear_combination X1 * k - 3 * X1'.snd * k0 - 3 * w2 * X2 ^ 2 * p0)).resolve_left (mul_ne_zero three_ne_zero (mul_ne_zero wn3 (pow_ne_zero 2 n3))))
  obtain ⟨α, β, l, hne, d1, d2⟩ := dir_exists B2.snd.1 B2.snd.2 (Y2.snd.1 * X1 - X2 * Y1.snd.1) (Y2.snd.2 * X1 - X2 * Y1.snd.2) A2'.snd (X2'.snd * X1 - X2 * X1'.snd) hnt
  have E1 := E.sm l
  -- the letters along the direction are the letters of the datum
  have eB2 : dirMap α β B2 = sm l A2' := TrivSqZeroExt.ext (by rw [dirMap_fst, sm_fst, b2, D.a2]) (by rw [dirMap_snd, sm_snd]; exact d1)
  have im {a b : D2} (h : a = b) := congrArg (dirMap α β) h
  have eB3 : dirMap α β B3 = sm l A3' := by
    have k := im L.ctr
    simp only [map_add, map_mul, map_one, map_zero, dirMap_inl, eB2] at k
    refine (unit_of (a := mkD (y : ℂ) 0) hy').mul_left_cancel ?_
    linear_combination k - E1.ctr
  have ez2 : dirMap α β z2 = sm l w2' := by
    refine w_unique (A := sm l A2') (m := mkD (x : ℂ) 0) ?_ E1.k2 (by rw [dirMap_fst, sm_fst, e2, D.hw2]) hx'
    have k := im L.k2; rwa [map_mul, map_pow, map_pow, dirMap_inl, eB2] at k
  have ez3 : dirMap α β z3 = sm l w3' := by
    refine w_unique (A := sm l A3') (m := mkD (y : ℂ) 0) ?_ E1.k3 (by rw [dirMap_fst, sm_fst, e3, D.hw3]) hy'
    have k := im L.k3; rwa [map_mul, map_pow, map_pow, dirMap_inl, eB3] at k
  have x1n : (sm l X1').fst ≠ 0 := by rw [sm_fst, D.x1]; exact n1
  obtain ⟨σ, hσ⟩ : ∃ σ : DualNumber ℂ, σ * sm l X1' = dirMap α β Y1 := by
    obtain ⟨i, hi⟩ := (unit_of x1n).exists_right_inv
    exact ⟨dirMap α β Y1 * i, by rw [mul_assoc, mul_comm i, hi, mul_one]⟩
  have hσ1 : σ.fst = 1 := by
    have k := congrArg TrivSqZeroExt.fst hσ
    rw [fst_mul, sm_fst, D.x1, dirMap_fst, y1] at k
    exact mul_right_cancel₀ n1 (k.trans (one_mul _).symm)
  have S := E1.scale σ
  rw [hσ] at S
  have eY2 : σ * sm l X2' = dirMap α β Y2 := by
    refine TrivSqZeroExt.ext (by rw [fst_mul, hσ1, one_mul, sm_fst, D.x2, dirMap_fst, y2]) (mul_right_cancel₀ n1 ?_)
    have k := congrArg TrivSqZeroExt.snd hσ
    rw [DualNumber.snd_mul, hσ1, sm_fst, sm_snd, D.x1, dirMap_snd] at k
    rw [DualNumber.snd_mul, hσ1, sm_fst, sm_snd, D.x2, dirMap_snd]
    linear_combination X2 * k - d2
  rw [eY2] at S
  have eY3 : σ * sm l X3' = dirMap α β Y3 := by
    have w3u : (sm l w3').fst ≠ 0 := by rw [sm_fst, D.hw3]; exact wn3
    refine dcube_eq ((unit_of w3u).mul_left_cancel ?_) (by rw [fst_mul, hσ1, one_mul, sm_fst, D.x3, dirMap_fst, y3]) (by rw [dirMap_fst, y3]; exact n3)
    have k := im L.cub
    simp only [map_add, map_mul, map_pow, map_zero, ez2, ez3] at k
    linear_combination S.cub - k
  rw [eY3] at S
  -- the cubes of the edges
  have ss (s : Bool) : (mkD (sgn s) 0 : DualNumber ℂ) ^ 2 = 1 := by
    rw [pow_two]
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [fst_mul, fst_mkD, fst_one, ← pow_two, sgn_sq]
    · rw [DualNumber.snd_mul, fst_mkD, snd_mkD, snd_one]; ring
  have eg1 : dirMap α β g1 = mkD (sgn s1) 0 * (σ ^ 3 * sm l G1') := by
    refine edge_unique (M := (sm l A2' - sm l A3') * (dirMap α β Y3 ^ 2 - dirMap α β Y2 ^ 2)) ?_ S.g1 (ss s1) ?_ ?_
    · have k := im L.h1; simp only [map_mul, map_pow, map_sub, eB2, eB3] at k; exact k
    · rw [dirMap_fst, h1, fst_mul, fst_mkD, fst_mul, fst_pow, hσ1, one_pow, one_mul, sm_fst, D.g1]
    · rw [fst_pow, fst_mul, dirMap_fst, dirMap_fst, y2, y3]; exact pow_ne_zero 3 (mul_ne_zero n2 n3)
  have eg2 : dirMap α β g2 = mkD (sgn s2) 0 * (σ ^ 3 * sm l G2') := by
    refine edge_unique (M := (sm l A3' - 1) * (dirMap α β Y1 ^ 2 - dirMap α β Y3 ^ 2)) ?_ S.g2 (ss s2) ?_ ?_
    · have k := im L.h2; simp only [map_mul, map_pow, map_sub, map_one, eB3] at k; exact k
    · rw [dirMap_fst, h2, fst_mul, fst_mkD, fst_mul, fst_pow, hσ1, one_pow, one_mul, sm_fst, D.g2]
    · rw [fst_pow, fst_mul, dirMap_fst, dirMap_fst, y1, y3]; exact pow_ne_zero 3 (mul_ne_zero n3 n1)
  have eg3 : dirMap α β g3 = mkD (sgn s3) 0 * (σ ^ 3 * sm l G3') := by
    refine edge_unique (M := (1 - sm l A2') * (dirMap α β Y2 ^ 2 - dirMap α β Y1 ^ 2)) ?_ S.g3 (ss s3) ?_ ?_
    · have k := im L.h3; simp only [map_mul, map_pow, map_sub, map_one, eB2] at k; exact k
    · rw [dirMap_fst, h3, fst_mul, fst_mkD, fst_mul, fst_pow, hσ1, one_pow, one_mul, sm_fst, D.g3]
    · rw [fst_pow, fst_mul, dirMap_fst, dirMap_fst, y1, y2]; exact pow_ne_zero 3 (mul_ne_zero n1 n2)
  have sm2 (a b : Bool) : (mkD (sgn (a == b)) 0 : DualNumber ℂ) * mkD (sgn b) 0 = mkD (sgn a) 0 :=
    TrivSqZeroExt.ext (by rw [fst_mul, fst_mkD, fst_mkD, fst_mkD, ← sgn_mul]; linear_combination sgn a * sgn_sq b) (by rw [DualNumber.snd_mul, snd_mkD, snd_mkD, snd_mkD]; ring)
  have p2 : dirMap α β (sg2 (s1 == s2) * g2) = mkD (sgn s1) 0 * (σ ^ 3 * sm l G2') := by rw [map_mul, sg2, dirMap_inl, eg2, ← mul_assoc, sm2]
  have p3 : dirMap α β (sg2 (s1 == s3) * g3) = mkD (sgn s1) 0 * (σ ^ 3 * sm l G3') := by rw [map_mul, sg2, dirMap_inl, eg3, ← mul_assoc, sm2]
  have ff : (mkD (f : ℂ) 0 : DualNumber ℂ) = mkD (sgn s1) 0 * mkD (φ : ℂ) 0 :=
    TrivSqZeroExt.ext (by rw [fst_mul, fst_mkD, fst_mkD, fst_mkD, hf']) (by rw [DualNumber.snd_mul, snd_mkD, snd_mkD, snd_mkD]; ring)
  have T0 := S.RR0; have T1 := S.F1; have T2 := S.F2; have T3 := S.F3
  have r0 : dirMap α β (RR 1 B2 B3 Y1 Y2 Y3 g1 (sg2 (s1 == s2) * g2) (sg2 (s1 == s3) * g3)) = 0 := by
    rw [dirMap_RR, eB2, eB3, eg1, p2, p3]
    unfold RR at T0 ⊢; linear_combination mkD (sgn s1) 0 * T0
  have r1 : mkD (f : ℂ) 0 * dirMap α β (dd1 (mk2 (x : ℂ) 0 0) (mk2 (y : ℂ) 0 0) B2 B3 z2 z3 Y2 Y3) = mkD (x : ℂ) 0 * mkD (y : ℂ) 0 * dirMap α β (NN 1 B2 B3 g1 (sg2 (s1 == s2) * g2) (sg2 (s1 == s3) * g3)) := by
    rw [dirMap_NN, eB2, eB3, eg1, p2, p3, ff]
    unfold dd1 NN at T1 ⊢
    simp only [map_sub, map_mul, map_pow, dirMap_inl, eB2, eB3, ez2, ez3]
    linear_combination mkD (sgn s1) 0 * T1
  have r2 : mkD (f : ℂ) 0 * dirMap α β (dd2 (mk2 (y : ℂ) 0 0) B3 z3 Y1 Y3) = mkD (x : ℂ) 0 * mkD (y : ℂ) 0 * dirMap α β (NN 1 B2 B3 g1 (sg2 (s1 == s2) * g2) (sg2 (s1 == s3) * g3)) := by
    rw [dirMap_NN, eB2, eB3, eg1, p2, p3, ff]
    unfold dd2 NN at T2 ⊢
    simp only [map_sub, map_mul, map_pow, dirMap_inl, eB3, ez3]
    linear_combination mkD (sgn s1) 0 * T2
  have r3 : mkD (f : ℂ) 0 * dirMap α β (dd3 (mk2 (x : ℂ) 0 0) B2 z2 Y1 Y2) = mkD (x : ℂ) 0 * mkD (y : ℂ) 0 * dirMap α β (NN 1 B2 B3 g1 (sg2 (s1 == s2) * g2) (sg2 (s1 == s3) * g3)) := by
    rw [dirMap_NN, eB2, eB3, eg1, p2, p3, ff]
    unfold dd3 NN at T3 ⊢
    simp only [map_sub, map_mul, map_pow, dirMap_inl, eB2, ez2]
    linear_combination mkD (sgn s1) 0 * T3
  have b0 {D N : D2} (h : mkD (f : ℂ) 0 * dirMap α β D = mkD (x : ℂ) 0 * mkD (y : ℂ) 0 * dirMap α β N) : (f : ℂ) * D.fst = x * y * N.fst := by
    have k := congrArg TrivSqZeroExt.fst h
    simpa only [fst_mul, fst_mkD, dirMap_fst] using k
  refine ⟨s1 == s2, s1 == s3, f, hf, ?_, b0 r1, b0 r2, b0 r3, jj_zero hne hfn r0 r1, jj_zero hne hfn r0 r2, jj_zero hne hfn r0 r3⟩
  have k := congrArg TrivSqZeroExt.fst r0
  rwa [dirMap_fst, fst_zero] at k

end K40G
