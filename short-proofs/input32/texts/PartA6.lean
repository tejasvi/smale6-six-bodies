import PartA1
import PartA3

set_option autoImplicit false

/-! # PartA6 (INPUT 32, part A): from the hypotheses of the full proof to the core

`Hyp`: the hypotheses in the inner form (six signs of `P`, no `eps`, no rows).  `T1_first`, `T1_second`: T1 as ratios.
`Hyp.core`: the core in units `m 0 = 1`, `lam = 1`, distances `d_kl = l/|P k l|`, `l^3 = lam`. -/

namespace P32A

/-- `Q k l = (A l - A k) (B l - B k)` -/
def Q (A B : Fin 4 → ℝ) (k l : Fin 4) : ℝ := (A l - A k) * (B l - B k)

/-- T1, first inequality, as ratios to the term of body 0. -/
theorem T1_first {m0 m1 m2 m3 n0 n1 n2 n3 : ℝ} (hm0 : 0 < m0) (hm1 : 0 < m1) (hm2 : 0 < m2) (hm3 : 0 < m3)
    (h0 : 0 < n0) (h1 : 0 < n1) (h2 : 0 < n2) (h3 : 0 < n3)
    (h : m0 / √n0 ≤ m1 / √n1 + m2 / √n2 + m3 / √n3) :
    ∃ p1 p2 p3 : ℝ, 0 ≤ p1 ∧ 0 ≤ p2 ∧ 0 ≤ p3 ∧ 1 ≤ p1 + p2 + p3 ∧ p1^2*n1 = (m1/m0)^2*n0 ∧
      p2^2*n2 = (m2/m0)^2*n0 ∧ p3^2*n3 = (m3/m0)^2*n0 := by
  have s0 := Real.sqrt_pos.mpr h0
  have s1 := Real.sqrt_pos.mpr h1
  have s2 := Real.sqrt_pos.mpr h2
  have s3 := Real.sqrt_pos.mpr h3
  have key : ∀ mj nj : ℝ, 0 < nj → (√n0/m0*(mj/√nj))^2*nj = (mj/m0)^2*n0 := by
    intro mj nj hj
    have sj := Real.sqrt_pos.mpr hj
    have ej : √nj^2 = nj := Real.sq_sqrt hj.le
    have e0 : √n0^2 = n0 := Real.sq_sqrt h0.le
    calc (√n0/m0*(mj/√nj))^2*nj = (mj/m0)^2*(√n0^2)*(nj/√nj^2) := by field_simp
      _ = (mj/m0)^2*n0 := by rw [ej, e0, div_self hj.ne', mul_one]
  refine ⟨√n0/m0*(m1/√n1), √n0/m0*(m2/√n2), √n0/m0*(m3/√n3), by positivity, by positivity, by positivity, ?_,
    key _ _ h1, key _ _ h2, key _ _ h3⟩
  calc (1:ℝ) = √n0/m0*(m0/√n0) := by field_simp
    _ ≤ √n0/m0*(m1/√n1 + m2/√n2 + m3/√n3) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- T1, second inequality, as a ratio to the term of body 1. -/
theorem T1_second {m0 m1 m2 m3 n0 n1 n2 n3 : ℝ} (hm0 : 0 < m0) (hm2 : 0 < m2) (hm3 : 0 < m3)
    (h0 : 0 < n0) (h1 : 0 < n1) (h12 : n1 ≤ n2) (h13 : n1 ≤ n3)
    (h : m1 / √n1 ≤ m0 / √n0 + m2 / √n2 + m3 / √n3) :
    ∃ q : ℝ, 0 ≤ q ∧ m1/m0 ≤ q + m2/m0 + m3/m0 ∧ q^2*n0 = n1 := by
  have s0 := Real.sqrt_pos.mpr h0
  have s1 := Real.sqrt_pos.mpr h1
  have key : ∀ mj nj : ℝ, 0 < mj → n1 ≤ nj → √n1*(mj/√nj) ≤ mj := by
    intro mj nj hmj hj
    have sj := Real.sqrt_pos.mpr (h1.trans_le hj)
    have hle : √n1 ≤ √nj := Real.sqrt_le_sqrt hj
    calc √n1*(mj/√nj) ≤ √nj*(mj/√nj) := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = mj := by field_simp
  refine ⟨√n1/√n0, by positivity, ?_, ?_⟩
  · have g1 : m1 ≤ √n1/√n0*m0 + m2 + m3 := by
      calc m1 = √n1*(m1/√n1) := by field_simp
        _ ≤ √n1*(m0/√n0 + m2/√n2 + m3/√n3) := mul_le_mul_of_nonneg_left h s1.le
        _ = √n1/√n0*m0 + √n1*(m2/√n2) + √n1*(m3/√n3) := by ring
        _ ≤ _ := by have := key m2 n2 hm2 h12; have := key m3 n3 hm3 h13; linarith
    have g2 : √n1/√n0 + m2/m0 + m3/m0 = (√n1/√n0*m0 + m2 + m3)/m0 := by field_simp
    rw [g2]
    exact div_le_div_of_nonneg_right g1 hm0.le
  · rw [div_pow, Real.sq_sqrt h0.le, Real.sq_sqrt h1.le, div_mul_cancel₀ _ h0.ne']

/-- a cube root -/
theorem exists_cbrt {lam : ℝ} (h : 0 < lam) : ∃ l : ℝ, 0 < l ∧ l^3 = lam := by
  refine ⟨lam^((1:ℝ)/3), Real.rpow_pos_of_pos h _, ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul h.le]
  norm_num

/-- The hypotheses of part A in the inner form (six signs, no `eps`, no rows). -/
structure Hyp (A B m : Fin 4 → ℝ) (P : Fin 4 → Fin 4 → ℝ) (lam c0 sig : ℝ) : Prop where
  A01 : A 0 < A 1
  A12 : A 1 < A 2
  A23 : A 2 < A 3
  mpos : ∀ k, 0 < m k
  c0pos : 0 < c0
  hQ : ∀ k l, k ≠ l → P k l ^ 2 * ((A k - A l) * (B k - B l)) = c0
  P01 : 0 < P 0 1
  P02 : P 0 2 < 0
  P03 : 0 < P 0 3
  P12 : 0 < P 1 2
  P13 : 0 < P 1 3
  P23 : P 2 3 < 0
  hlam : lam = 1 / (m 0 + m 1 + m 2 + m 3)
  hT1 : T1Poly m A
  hDz : ∀ k l, k ≠ l → m k * m l * (P k l ^ 3 - lam) = sig * Del A B k * Del A B l
  hsig : sig < 0
  hty : AreaType A B

section
variable {A B m : Fin 4 → ℝ} {P : Fin 4 → Fin 4 → ℝ} {lam c0 sig : ℝ}

theorem Hyp.lam0 (h : Hyp A B m P lam c0 sig) : 0 < lam := by
  rw [h.hlam]
  have := h.mpos 0; have := h.mpos 1; have := h.mpos 2; have := h.mpos 3
  positivity

/-- the `B` order is the `A` order -/
theorem Hyp.Blt (h : Hyp A B m P lam c0 sig) {k l : Fin 4} (hkl : k ≠ l) (hA : A k < A l) : B k < B l := by
  have h1 := h.hQ k l hkl
  have h2 := h.c0pos
  by_contra hc
  push Not at hc
  have h3 : (A k - A l) * (B k - B l) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have h4 := mul_nonneg (sq_nonneg (P k l)) (neg_nonneg.mpr h3)
  linarith

/-- the unit of distance: `|A l - A k| |B l - B k| / κ = (l/|P k l|)^2`, `κ = c0/l^2` -/
theorem Hyp.dist (h : Hyp A B m P lam c0 sig) {l : ℝ} (hl : 0 < l) {i j : Fin 4} (hij : i ≠ j) {p : ℝ}
    (hp : p^2 = P i j ^ 2) (hp0 : p ≠ 0) : (A j - A i) * ((B j - B i) / (c0/l^2)) = (l/p)^2 := by
  have h1 := h.hQ i j hij
  have h2 := h.c0pos.ne'
  rw [← hp] at h1
  field_simp
  linear_combination h1

/-- the core of the hypotheses in units `m 0 = 1`, `lam = 1` -/
theorem Hyp.core (h : Hyp A B m P lam c0 sig) {l : ℝ} (hl : 0 < l) (hl3 : l^3 = lam) :
    Core (l/P 0 1) (l/P 1 2) (l/P 1 3) (l/(-P 2 3)) (l/(-P 0 2)) (l/P 0 3)
      (P 0 1^3/lam) (P 1 2^3/lam) (P 1 3^3/lam) ((-P 2 3)^3/lam) ((-P 0 2)^3/lam) (P 0 3^3/lam)
      (A 1 - A 0) (A 2 - A 1) (A 3 - A 1) ((B 1 - B 0)/(c0/l^2)) ((B 2 - B 1)/(c0/l^2)) ((B 3 - B 1)/(c0/l^2))
      (al A B 0) (al A B 2) (al A B 3) (m 1/m 0) (m 2/m 0) (m 3/m 0) (-(sig/lam)*Del A B 1^2/m 0^2) := by
  have hlam := h.lam0
  have hlam' := hlam.ne'
  have m0 := h.mpos 0
  have m1 := h.mpos 1
  have m2 := h.mpos 2
  have m3 := h.mpos 3
  have m0' := m0.ne'
  have p01 := h.P01
  have p03 := h.P03
  have p12 := h.P12
  have p13 := h.P13
  have p02 : 0 < -P 0 2 := neg_pos.mpr h.P02
  have p23 : 0 < -P 2 3 := neg_pos.mpr h.P23
  have hκ : 0 < c0/l^2 := div_pos h.c0pos (by positivity)
  have hD := Del1_ne h.hty
  obtain ⟨a0, a2, a3, asum, abar, bbar⟩ := bary h.hty
  have b01 := h.Blt (by decide) h.A01
  have b12 := h.Blt (by decide) h.A12
  have b23 := h.Blt (by decide) h.A23
  have cube : ∀ p : ℝ, 0 < p → p^3/lam*(l/p)^3 = 1 := by
    intro p hp
    rw [← hl3]; field_simp
  have d01 := h.hDz 0 1 (by decide)
  have d02 := h.hDz 0 2 (by decide)
  have d03 := h.hDz 0 3 (by decide)
  have d12 := h.hDz 1 2 (by decide)
  have d13 := h.hDz 1 3 (by decide)
  have d23 := h.hDz 2 3 (by decide)
  have g01 := h.dist hl (i := 0) (j := 1) (by decide) rfl p01.ne'
  have g12 := h.dist hl (i := 1) (j := 2) (by decide) rfl p12.ne'
  have g13 := h.dist hl (i := 1) (j := 3) (by decide) rfl p13.ne'
  have g03 := h.dist hl (i := 0) (j := 3) (by decide) rfl p03.ne'
  have g02 := h.dist hl (i := 0) (j := 2) (by decide) (neg_sq (P 0 2)) p02.ne'
  have g23 := h.dist hl (i := 2) (j := 3) (by decide) (neg_sq (P 2 3)) p23.ne'
  refine
    { e0 := div_pos hl p01
      x0 := div_pos hl p12
      y0 := div_pos hl p13
      z0 := div_pos hl p23
      v0 := div_pos hl p02
      w0 := div_pos hl p03
      hE := cube _ p01
      hX := cube _ p12
      hY := cube _ p13
      hZ := cube _ p23
      hV := cube _ p02
      hW := cube _ p03
      a0 := sub_pos.mpr h.A01
      b0 := sub_pos.mpr h.A12
      bc := by linarith [h.A23]
      a0' := div_pos (sub_pos.mpr b01) hκ
      b0' := div_pos (sub_pos.mpr b12) hκ
      bc' := div_lt_div_of_pos_right (by linarith) hκ
      g01 := g01
      g12 := g12
      g13 := g13
      g23 := by rw [← g23]; ring
      g02 := by rw [← g02]; ring
      g03 := by rw [← g03]; ring
      al0 := a0
      al2 := a2
      al3 := a3
      als := asum
      bar := abar
      bar' := by rw [← mul_div_assoc, bbar]; ring
      m1 := div_pos m1 m0
      m2 := div_pos m2 m0
      m3 := div_pos m3 m0
      T0 := ?_
      d01 := ?_
      d12 := ?_
      d13 := ?_
      d02 := ?_
      d03 := ?_
      d23 := ?_ }
  · have h1 : 0 < -(sig/lam) := by rw [← neg_div]; exact div_pos (neg_pos.mpr h.hsig) hlam
    have h2 : 0 < Del A B 1^2 := by positivity
    exact div_pos (mul_pos h1 h2) (pow_pos m0 2)
  · calc m 1/m 0*(P 0 1^3/lam - 1) = (m 0*m 1*(P 0 1^3 - lam))/(m 0^2*lam) := by field_simp <;> ring
      _ = (sig*Del A B 0*Del A B 1)/(m 0^2*lam) := by rw [d01]
      _ = al A B 0*(-(sig/lam)*Del A B 1^2/m 0^2) := by unfold al; field_simp <;> ring
  · calc m 1/m 0*(m 2/m 0)*(P 1 2^3/lam - 1) = (m 1*m 2*(P 1 2^3 - lam))/(m 0^2*lam) := by field_simp <;> ring
      _ = (sig*Del A B 1*Del A B 2)/(m 0^2*lam) := by rw [d12]
      _ = al A B 2*(-(sig/lam)*Del A B 1^2/m 0^2) := by unfold al; field_simp <;> ring
  · calc m 1/m 0*(m 3/m 0)*(P 1 3^3/lam - 1) = (m 1*m 3*(P 1 3^3 - lam))/(m 0^2*lam) := by field_simp <;> ring
      _ = (sig*Del A B 1*Del A B 3)/(m 0^2*lam) := by rw [d13]
      _ = al A B 3*(-(sig/lam)*Del A B 1^2/m 0^2) := by unfold al; field_simp <;> ring
  · calc m 2/m 0*(1 + (-P 0 2)^3/lam) = (-(m 0*m 2*(P 0 2^3 - lam)))/(m 0^2*lam) := by field_simp <;> ring
      _ = (-(sig*Del A B 0*Del A B 2))/(m 0^2*lam) := by rw [d02]
      _ = al A B 0*al A B 2*(-(sig/lam)*Del A B 1^2/m 0^2) := by unfold al; field_simp <;> ring
  · calc m 3/m 0*(1 - P 0 3^3/lam) = (-(m 0*m 3*(P 0 3^3 - lam)))/(m 0^2*lam) := by field_simp <;> ring
      _ = (-(sig*Del A B 0*Del A B 3))/(m 0^2*lam) := by rw [d03]
      _ = al A B 0*al A B 3*(-(sig/lam)*Del A B 1^2/m 0^2) := by unfold al; field_simp <;> ring
  · calc m 2/m 0*(m 3/m 0)*(1 + (-P 2 3)^3/lam) = (-(m 2*m 3*(P 2 3^3 - lam)))/(m 0^2*lam) := by field_simp <;> ring
      _ = (-(sig*Del A B 2*Del A B 3))/(m 0^2*lam) := by rw [d23]
      _ = al A B 2*al A B 3*(-(sig/lam)*Del A B 1^2/m 0^2) := by unfold al; field_simp <;> ring

end

end P32A
