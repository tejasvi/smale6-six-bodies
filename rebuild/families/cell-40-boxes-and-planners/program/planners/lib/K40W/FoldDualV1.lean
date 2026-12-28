import K40W.CubAlgV1
import K40W.FoldRedV1

set_option autoImplicit false

/-!
# `K40W.FoldDualV1` (k40Leaf1, 2026-12-23): first-order numbers in one and in two directions

Second piece of the fold test T3 of a leaf (cell 40): plain algebra, nothing of the problem.
* `D2`: first-order numbers in two directions, `v + ε1 a + ε2 b` (a leaf: direction 1 = the parameter `A2`, direction 2 = the unknown); `D2.mul1`, `D2.mul2`: the product rule;
* `dirMap α β : D2 → DualNumber ℂ`, `ε1 ↦ α ε`, `ε2 ↦ β ε`: a ring map, so identities in `D2` go to identities over the dual numbers;
* uniqueness over the dual numbers: `dsq_eq`, `dcube_eq` (equal squares, cubes with the same base), `root2_unique`, `sqrtinv_unique`;
* existence: `cube_d2`, `lift_root` (root letters `ρ ^ 2 d ^ 3 = 1` in `D2` with a given base), `lift_cube`, `lift_sqrtinv`, `lift_w`.
-/

namespace K40W

open TrivSqZeroExt RGC.K40B.Chart

/-! ## 1. two directions -/

/-- **first-order numbers in two directions** -/
abbrev D2 : Type := TrivSqZeroExt ℂ (ℂ × ℂ)

/-- `v + ε1 a + ε2 b` -/
def mk2 (v a b : ℂ) : D2 := (v, (a, b))

@[simp] theorem mk2_fst (v a b : ℂ) : (mk2 v a b).fst = v := rfl
@[simp] theorem mk2_1 (v a b : ℂ) : (mk2 v a b).snd.1 = a := rfl
@[simp] theorem mk2_2 (v a b : ℂ) : (mk2 v a b).snd.2 = b := rfl

theorem D2.ext {a b : D2} (h : a.fst = b.fst) (h1 : a.snd.1 = b.snd.1) (h2 : a.snd.2 = b.snd.2) : a = b := TrivSqZeroExt.ext h (Prod.ext h1 h2)

/-- the product rule in direction 1 -/
theorem D2.mul1 (a b : D2) : (a * b).snd.1 = a.fst * b.snd.1 + a.snd.1 * b.fst := by
  rw [snd_mul, Prod.fst_add, Prod.smul_fst, Prod.smul_fst, smul_eq_mul, op_smul_eq_mul]

/-- the product rule in direction 2 -/
theorem D2.mul2 (a b : D2) : (a * b).snd.2 = a.fst * b.snd.2 + a.snd.2 * b.fst := by
  rw [snd_mul, Prod.snd_add, Prod.smul_snd, Prod.smul_snd, smul_eq_mul, op_smul_eq_mul]

theorem D2.one1 : (1 : D2).snd.1 = 0 := rfl
theorem D2.one2 : (1 : D2).snd.2 = 0 := rfl
theorem D2.add1 (a b : D2) : (a + b).snd.1 = a.snd.1 + b.snd.1 := rfl
theorem D2.add2 (a b : D2) : (a + b).snd.2 = a.snd.2 + b.snd.2 := rfl
theorem D2.sub1 (a b : D2) : (a - b).snd.1 = a.snd.1 - b.snd.1 := rfl
theorem D2.sub2 (a b : D2) : (a - b).snd.2 = a.snd.2 - b.snd.2 := rfl

/-- **the map of a direction** `α (direction 1) + β (direction 2)` -/
noncomputable def dirMap (α β : ℂ) : D2 →ₐ[ℂ] DualNumber ℂ := TrivSqZeroExt.map (LinearMap.coprod (α • LinearMap.id) (β • LinearMap.id))

theorem dirMap_fst (α β : ℂ) (z : D2) : (dirMap α β z).fst = z.fst := TrivSqZeroExt.fst_map _ z

theorem dirMap_snd (α β : ℂ) (z : D2) : (dirMap α β z).snd = α * z.snd.1 + β * z.snd.2 := by
  rw [dirMap, TrivSqZeroExt.snd_map, LinearMap.coprod_apply]; rfl

theorem dirMap_mk2 (α β v a b : ℂ) : dirMap α β (mk2 v a b) = mkD v (α * a + β * b) :=
  TrivSqZeroExt.ext (by rw [dirMap_fst]; rfl) (by rw [dirMap_snd]; rfl)

theorem dirMap_inl (α β v : ℂ) : dirMap α β (mk2 v 0 0) = mkD v 0 := by rw [dirMap_mk2, mul_zero, mul_zero, add_zero]

/-! ## 2. uniqueness over the dual numbers -/

/-- equal squares with the same base are equal -/
theorem dsq_eq {a b : DualNumber ℂ} (h : a ^ 2 = b ^ 2) (h0 : a.fst = b.fst) (hn : b.fst ≠ 0) : a = b := by
  refine TrivSqZeroExt.ext h0 ?_
  have e := congrArg TrivSqZeroExt.snd h
  rw [pow_two, pow_two, DualNumber.snd_mul, DualNumber.snd_mul, h0] at e
  refine mul_left_cancel₀ (mul_ne_zero two_ne_zero hn) ?_
  linear_combination e

/-- equal cubes with the same base are equal -/
theorem dcube_eq {a b : DualNumber ℂ} (h : a ^ 3 = b ^ 3) (h0 : a.fst = b.fst) (hn : b.fst ≠ 0) : a = b := by
  refine TrivSqZeroExt.ext h0 ?_
  have h' : a * (a * a) = b * (b * b) := by linear_combination h
  have e := congrArg TrivSqZeroExt.snd h'
  rw [DualNumber.snd_mul, DualNumber.snd_mul, DualNumber.snd_mul, DualNumber.snd_mul, fst_mul, fst_mul, h0] at e
  refine mul_left_cancel₀ (mul_ne_zero three_ne_zero (pow_ne_zero 2 hn)) ?_
  linear_combination e

/-- the root letter `ρ ^ 2 d ^ 3 = 1` is fixed by its base -/
theorem root2_unique {ρ ρ' d : DualNumber ℂ} (h : ρ ^ 2 * d ^ 3 = 1) (h' : ρ' ^ 2 * d ^ 3 = 1) (h0 : ρ.fst = ρ'.fst) : ρ = ρ' := by
  refine dsq_eq (by linear_combination (-(ρ ^ 2)) * h' + ρ' ^ 2 * h) h0 fun hz => ?_
  have e := congrArg TrivSqZeroExt.fst h'
  rw [fst_mul, fst_pow, hz, fst_one] at e
  norm_num at e

/-- the letter `X ^ 2 c = 1` is fixed by its base -/
theorem sqrtinv_unique {X X' c : DualNumber ℂ} (h : X ^ 2 * c = 1) (h' : X' ^ 2 * c = 1) (h0 : X.fst = X'.fst) : X = X' := by
  refine dsq_eq (by linear_combination (-(X ^ 2)) * h' + X' ^ 2 * h) h0 fun hz => ?_
  have e := congrArg TrivSqZeroExt.fst h'
  rw [fst_mul, fst_pow, hz, fst_one] at e
  norm_num at e

/-! ## 3. existence of letters with a given base -/

/-- `A ^ 2 P ^ 3 = 1` in two directions from its three parts -/
theorem cube_d2 {A P : D2} (h0 : A.fst ^ 2 * P.fst ^ 3 = 1) (h1 : 2 * A.snd.1 * P.fst + 3 * A.fst * P.snd.1 = 0) (h2 : 2 * A.snd.2 * P.fst + 3 * A.fst * P.snd.2 = 0) : A ^ 2 * P ^ 3 = 1 := by
  have e : A ^ 2 * P ^ 3 = A * A * (P * P * P) := by ring
  rw [e]
  refine D2.ext ?_ ?_ ?_
  · simp only [fst_mul, fst_one]; linear_combination h0
  · simp only [D2.mul1, fst_mul, D2.one1]; linear_combination (A.fst * P.fst ^ 2) * h1
  · simp only [D2.mul2, fst_mul, D2.one2]; linear_combination (A.fst * P.fst ^ 2) * h2

/-- **root letters in two directions** with a given base -/
theorem lift_root {d : D2} {ρ0 : ℂ} (h : ρ0 ^ 2 * d.fst ^ 3 = 1) : ∃ ρ : D2, ρ.fst = ρ0 ∧ ρ ^ 2 * d ^ 3 = 1 := by
  refine ⟨mk2 ρ0 (-(3 / 2) * ρ0 * (ρ0 ^ 2 * d.fst ^ 2) * d.snd.1) (-(3 / 2) * ρ0 * (ρ0 ^ 2 * d.fst ^ 2) * d.snd.2), rfl, cube_d2 h ?_ ?_⟩
  · simp only [mk2_fst, mk2_1]; linear_combination (-(3 * ρ0 * d.snd.1)) * h
  · simp only [mk2_fst, mk2_2]; linear_combination (-(3 * ρ0 * d.snd.2)) * h

/-- cube root letters in two directions with a given base -/
theorem lift_cube {g : D2} {r0 : ℂ} (h : r0 ^ 3 = g.fst) (hn : r0 ≠ 0) : ∃ r : D2, r.fst = r0 ∧ r ^ 3 = g := by
  obtain ⟨i, hi⟩ : ∃ i, r0 * i = 1 := ⟨r0⁻¹, mul_inv_cancel₀ hn⟩
  refine ⟨mk2 r0 (i ^ 2 * g.snd.1 / 3) (i ^ 2 * g.snd.2 / 3), rfl, ?_⟩
  have e (r : D2) : r ^ 3 = r * (r * r) := by ring
  rw [e]
  refine D2.ext ?_ ?_ ?_
  · simp only [fst_mul, mk2_fst]; linear_combination h
  · simp only [D2.mul1, fst_mul, mk2_fst, mk2_1]; linear_combination (g.snd.1 * (r0 * i + 1)) * hi
  · simp only [D2.mul2, fst_mul, mk2_fst, mk2_2]; linear_combination (g.snd.2 * (r0 * i + 1)) * hi

/-- the letter `A w ^ 2 = m ^ 2` in two directions with a given base; `m` is constant -/
theorem lift_w2 {A : D2} {w0 m : ℂ} (h : A.fst * w0 ^ 2 = m ^ 2) (hm : m ≠ 0) : ∃ w : D2, w.fst = w0 ∧ A * w ^ 2 = mk2 m 0 0 ^ 2 := by
  obtain ⟨i, hi⟩ : ∃ i, m * i = 1 := ⟨m⁻¹, mul_inv_cancel₀ hm⟩
  refine ⟨mk2 w0 (-(w0 ^ 3 * i ^ 2 * A.snd.1) / 2) (-(w0 ^ 3 * i ^ 2 * A.snd.2) / 2), rfl, ?_⟩
  have e (a : D2) : a ^ 2 = a * a := pow_two a
  rw [e, e]
  refine D2.ext ?_ ?_ ?_
  · simp only [fst_mul, mk2_fst]; linear_combination h
  · simp only [D2.mul1, fst_mul, mk2_fst, mk2_1]; linear_combination (-(w0 ^ 2 * i ^ 2 * A.snd.1)) * h - (w0 ^ 2 * A.snd.1 * (m * i + 1)) * hi
  · simp only [D2.mul2, fst_mul, mk2_fst, mk2_2]; linear_combination (-(w0 ^ 2 * i ^ 2 * A.snd.2)) * h - (w0 ^ 2 * A.snd.2 * (m * i + 1)) * hi

/-- the same over the dual numbers -/
theorem lift_w {A : DualNumber ℂ} {w0 m : ℂ} (h : A.fst * w0 ^ 2 = m ^ 2) (hm : m ≠ 0) : ∃ w : DualNumber ℂ, w.fst = w0 ∧ A * w ^ 2 = mkD m 0 ^ 2 := by
  obtain ⟨i, hi⟩ : ∃ i, m * i = 1 := ⟨m⁻¹, mul_inv_cancel₀ hm⟩
  refine ⟨mkD w0 (-(w0 ^ 3 * i ^ 2 * A.snd) / 2), rfl, ?_⟩
  have e (a : DualNumber ℂ) : a ^ 2 = a * a := pow_two a
  rw [e, e]
  refine TrivSqZeroExt.ext ?_ ?_
  · simp only [fst_mul, fst_mkD]; linear_combination h
  · simp only [DualNumber.snd_mul, fst_mul, fst_mkD, snd_mkD]; linear_combination (-(w0 ^ 2 * i ^ 2 * A.snd)) * h - (w0 ^ 2 * A.snd * (m * i + 1)) * hi

/-- the letter `X ^ 2 c = 1` over the dual numbers with a given base -/
theorem lift_sqrtinv {c : DualNumber ℂ} {X0 : ℂ} (h : X0 ^ 2 * c.fst = 1) : ∃ X : DualNumber ℂ, X.fst = X0 ∧ X ^ 2 * c = 1 := by
  refine ⟨mkD X0 (-(X0 ^ 3 * c.snd) / 2), rfl, ?_⟩
  have e (a : DualNumber ℂ) : a ^ 2 = a * a := pow_two a
  rw [e]
  refine TrivSqZeroExt.ext ?_ ?_
  · simp only [fst_mul, fst_mkD, fst_one]; linear_combination h
  · simp only [DualNumber.snd_mul, fst_mul, fst_mkD, snd_mkD, snd_one]; linear_combination (-(X0 ^ 2 * c.snd)) * h

end K40W
