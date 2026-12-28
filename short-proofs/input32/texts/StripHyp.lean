import PartA8
import StripNorm

set_option autoImplicit false

/-! # StripHyp (INPUT 32, the strip): S1, from the hypotheses of the full proof and part A to `Strip` and `Rel` -/

namespace P32S

open P32A

/-- the three rows of one axis in the normal form -/
theorem rows_norm {A m : Fin 4 → ℝ} {P : Fin 4 → Fin 4 → ℝ} {lam p g a2 a3 x12 x13 x02 x03 x23 L R l2 l3 : ℝ}
    (p0 : 0 < p) (g0 : 0 < g) (m1 : 0 < m 1) (hs : ∀ k l, P k l = P l k)
    (hr : ∀ k, m 0 * (P k 0 ^ 3 - lam) * (A k - A 0) + m 1 * (P k 1 ^ 3 - lam) * (A k - A 1) +
      m 2 * (P k 2 ^ 3 - lam) * (A k - A 2) + m 3 * (P k 3 ^ 3 - lam) * (A k - A 3) = 0)
    (hp : P 0 1 = p) (hg : A 1 - A 0 = g) (ha2 : A 2 - A 1 = g*a2) (ha3 : A 3 - A 1 = g*a3)
    (hx12 : P 1 2 = p*x12) (hx13 : P 1 3 = p*x13) (hx02 : P 0 2 = -(p*x02)) (hx03 : P 0 3 = p*x03)
    (hx23 : P 2 3 = -(p*x23)) (hL : lam = L*p^3) (hR : m 0 = R*m 1) (hl2 : m 2 = l2*m 1) (hl3 : m 3 = l3*m 1) :
    R*(1-L) - l2*(x12^3-L)*a2 - l3*(x13^3-L)*a3 = 0 ∧
      -(R*(L+x02^3)*(1+a2)) + (x12^3-L)*a2 + l3*(x23^3+L)*(a3-a2) = 0 ∧
      -(R*(L-x03^3)*(1+a3)) + (x13^3-L)*a3 - l2*(x23^3+L)*(a3-a2) = 0 := by
  have K : m 1*p^3*g ≠ 0 := (mul_pos (mul_pos m1 (pow_pos p0 3)) g0).ne'
  have d12 : A 1 - A 2 = -(g*a2) := by linear_combination -ha2
  have d13 : A 1 - A 3 = -(g*a3) := by linear_combination -ha3
  have d20 : A 2 - A 0 = g*(1+a2) := by linear_combination ha2 + hg
  have d30 : A 3 - A 0 = g*(1+a3) := by linear_combination ha3 + hg
  have d23 : A 2 - A 3 = -(g*(a3-a2)) := by linear_combination ha2 - ha3
  have d32 : A 3 - A 2 = g*(a3-a2) := by linear_combination ha3 - ha2
  have e1 := hr 1
  have e2 := hr 2
  have e3 := hr 3
  rw [hs 1 0, hp, hx12, hx13, hg, sub_self (A 1), d12, d13, hL, hR, hl2, hl3] at e1
  rw [hs 2 0, hs 2 1, hx02, hx12, hx23, d20, ha2, sub_self (A 2), d23, hL, hR, hl3] at e2
  rw [hs 3 0, hs 3 1, hs 3 2, hx03, hx13, hx23, d30, ha3, d32, sub_self (A 3), hL, hR, hl2] at e3
  refine ⟨?_, ?_, ?_⟩ <;> apply mul_left_cancel₀ K
  · linear_combination e1
  · linear_combination e2
  · linear_combination e3

section
variable {A B m : Fin 4 → ℝ} {P : Fin 4 → Fin 4 → ℝ} {lam c0 sig : ℝ}

/-- **S1 with the rows as they stand in `MinkChainData`** (no `Del` in them, so the full proof's rows are accepted directly). -/
theorem strip_of_rows (h : Hyp A B m P lam c0 sig) (hs : ∀ k l, P k l = P l k)
    (hrA : ∀ k, m 0 * (P k 0 ^ 3 - lam) * (A k - A 0) + m 1 * (P k 1 ^ 3 - lam) * (A k - A 1) +
      m 2 * (P k 2 ^ 3 - lam) * (A k - A 2) + m 3 * (P k 3 ^ 3 - lam) * (A k - A 3) = 0)
    (hrB : ∀ k, m 0 * (P k 0 ^ 3 - lam) * (B k - B 0) + m 1 * (P k 1 ^ 3 - lam) * (B k - B 1) +
      m 2 * (P k 2 ^ 3 - lam) * (B k - B 2) + m 3 * (P k 3 ^ 3 - lam) * (B k - B 3) = 0) :
    ∃ T S c v L R l2 l3 t u x12 x13 x02 x03 J : ℝ, Strip T S c v L R l2 l3 t u x12 x13 x02 x03 J ∧
      Rel A B m P lam S c v L R l2 l3 t u x12 x13 x02 x03 := by
  obtain ⟨⟨k1, k2⟩, ⟨k3, k4⟩, ⟨k5, k6, k7, k8⟩, -, -⟩ := partA_inner h
  obtain ⟨p, hp⟩ : ∃ p, P 0 1 = p := ⟨_, rfl⟩
  have p0 : 0 < p := by rw [← hp]; exact h.P01
  have p3 : 0 < p^3 := pow_pos p0 3
  obtain ⟨g, hg⟩ : ∃ g, A 1 - A 0 = g := ⟨_, rfl⟩
  have g0 : 0 < g := by rw [← hg]; exact sub_pos.mpr h.A01
  obtain ⟨g', hg'⟩ : ∃ g', B 1 - B 0 = g' := ⟨_, rfl⟩
  have g0' : 0 < g' := by rw [← hg']; exact sub_pos.mpr (h.Blt (by decide) h.A01)
  have m1 := h.mpos 1
  have dv : ∀ x y : ℝ, 0 < y → ∃ z, x = y*z := fun x y hy => ⟨x/y, by field_simp⟩
  have ps : ∀ y z : ℝ, 0 < y → 0 < y*z → 0 < z := fun y z hy hyz => (mul_pos_iff_of_pos_left hy).mp hyz
  obtain ⟨a2, ha2⟩ := dv (A 2 - A 1) g g0
  obtain ⟨a3, ha3⟩ := dv (A 3 - A 1) g g0
  obtain ⟨b2, hb2⟩ := dv (B 2 - B 1) g' g0'
  obtain ⟨b3, hb3⟩ := dv (B 3 - B 1) g' g0'
  obtain ⟨x12, hx12⟩ := dv (P 1 2) p p0
  obtain ⟨x13, hx13⟩ := dv (P 1 3) p p0
  obtain ⟨x02, hx02'⟩ := dv (-P 0 2) p p0
  obtain ⟨x03, hx03⟩ := dv (P 0 3) p p0
  obtain ⟨x23, hx23'⟩ := dv (-P 2 3) p p0
  obtain ⟨L, hL'⟩ := dv lam (p^3) p3
  obtain ⟨R, hR'⟩ := dv (m 0) (m 1) m1
  obtain ⟨l2, hl2'⟩ := dv (m 2) (m 1) m1
  obtain ⟨l3, hl3'⟩ := dv (m 3) (m 1) m1
  have hx02 : P 0 2 = -(p*x02) := by linarith
  have hx23 : P 2 3 = -(p*x23) := by linarith
  have hL : lam = L*p^3 := by rw [hL']; ring
  have hR : m 0 = R*m 1 := by rw [hR']; ring
  have hl2 : m 2 = l2*m 1 := by rw [hl2']; ring
  have hl3 : m 3 = l3*m 1 := by rw [hl3']; ring
  have b12 : B 1 < B 2 := h.Blt (by decide) h.A12
  have b23 : B 2 < B 3 := h.Blt (by decide) h.A23
  have A12 := h.A12
  have A23 := h.A23
  have a20 : 0 < a2 := ps g a2 g0 (by rw [← ha2]; linarith)
  have b20 : 0 < b2 := ps g' b2 g0' (by rw [← hb2]; linarith)
  have a23' : 0 < a3 - a2 := ps g _ g0 (by rw [mul_sub, ← ha2, ← ha3]; linarith)
  have b23' : 0 < b3 - b2 := ps g' _ g0' (by rw [mul_sub, ← hb2, ← hb3]; linarith)
  have x12p : 0 < x12 := ps p _ p0 (by rw [← hx12]; exact h.P12)
  have x13p : 0 < x13 := ps p _ p0 (by rw [← hx13]; exact h.P13)
  have x02p : 0 < x02 := ps p _ p0 (by rw [← hx02']; exact neg_pos.mpr h.P02)
  have x03p : 0 < x03 := ps p _ p0 (by rw [← hx03]; exact h.P03)
  have x23p : 0 < x23 := ps p _ p0 (by rw [← hx23']; exact neg_pos.mpr h.P23)
  -- distances
  have K0 : p^2*(g*g') ≠ 0 := (mul_pos (pow_pos p0 2) (mul_pos g0 g0')).ne'
  have e01 := h.hQ 0 1 (by decide)
  have e12 := h.hQ 1 2 (by decide)
  have e13 := h.hQ 1 3 (by decide)
  have e02 := h.hQ 0 2 (by decide)
  have e03 := h.hQ 0 3 (by decide)
  have e23 := h.hQ 2 3 (by decide)
  have hc : c0 = p^2*(g*g') := by rw [← e01, hp, ← hg, ← hg']; ring
  have q12 : x12^2*(a2*b2) = 1 := by
    rw [hx12, show (A 1 - A 2)*(B 1 - B 2) = (A 2 - A 1)*(B 2 - B 1) by ring, ha2, hb2, hc] at e12
    exact mul_left_cancel₀ K0 (by linear_combination e12)
  have q13 : x13^2*(a3*b3) = 1 := by
    rw [hx13, show (A 1 - A 3)*(B 1 - B 3) = (A 3 - A 1)*(B 3 - B 1) by ring, ha3, hb3, hc] at e13
    exact mul_left_cancel₀ K0 (by linear_combination e13)
  have q02 : x02^2*((1+a2)*(1+b2)) = 1 := by
    rw [hx02, show (A 0 - A 2)*(B 0 - B 2) = ((A 2 - A 1) + (A 1 - A 0))*((B 2 - B 1) + (B 1 - B 0)) by ring, ha2, hb2,
      hg, hg', hc] at e02
    exact mul_left_cancel₀ K0 (by linear_combination e02)
  have q03 : x03^2*((1+a3)*(1+b3)) = 1 := by
    rw [hx03, show (A 0 - A 3)*(B 0 - B 3) = ((A 3 - A 1) + (A 1 - A 0))*((B 3 - B 1) + (B 1 - B 0)) by ring, ha3, hb3,
      hg, hg', hc] at e03
    exact mul_left_cancel₀ K0 (by linear_combination e03)
  have q23 : x23^2*((a3-a2)*(b3-b2)) = 1 := by
    rw [hx23, show (A 2 - A 3)*(B 2 - B 3) = ((A 3 - A 1) - (A 2 - A 1))*((B 3 - B 1) - (B 2 - B 1)) by ring, ha2, hb2,
      ha3, hb3, hc] at e23
    exact mul_left_cancel₀ K0 (by linear_combination e23)
  -- rows
  obtain ⟨rA1, rA2, rA3⟩ := rows_norm p0 g0 m1 hs hrA hp hg ha2 ha3 hx12 hx13 hx02 hx03 hx23 hL hR hl2 hl3
  obtain ⟨-, rB2, rB3⟩ := rows_norm p0 g0' m1 hs hrB hp hg' hb2 hb3 hx12 hx13 hx02 hx03 hx23 hL hR hl2 hl3
  -- sizes
  rw [hp, hL] at k3 k4
  rw [hR] at k5 k6 k7 k8
  rw [hl2] at k7
  rw [hl3] at k8
  have gg : 0 < g*g' := mul_pos g0 g0'
  have L1 : L < 1 := lt_of_mul_lt_mul_right (show L*p^3 < 1*p^3 by linarith) p3.le
  have L0 : 998/1000 ≤ L := by
    have : 1 ≤ (1+2/1000)*L := le_of_mul_le_mul_right (show 1*p^3 ≤ (1+2/1000)*L*p^3 by linarith) p3
    linarith
  have R0 : 998/1000 ≤ R := le_of_mul_le_mul_right k5 m1
  have R1 : R ≤ 1003/1000 := le_of_mul_le_mul_right k6 m1
  have l2le : l2 ≤ R/1000 := le_of_mul_le_mul_right (show l2*m 1 ≤ R/1000*m 1 by linarith) m1
  have l3le : l3 ≤ R/1000 := le_of_mul_le_mul_right (show l3*m 1 ≤ R/1000*m 1 by linarith) m1
  have l2p : 0 < l2 := ps (m 1) _ m1 (by rw [← hl2']; exact h.mpos 2)
  have l3p : 0 < l3 := ps (m 1) _ m1 (by rw [← hl3']; exact h.mpos 3)
  have h12 : (617/1000)^2 ≤ a2*b2 := by
    unfold Q at k1
    rw [hg, hg', ha2, hb2] at k1
    exact le_of_mul_le_mul_right (show (617/1000)^2*(g*g') ≤ a2*b2*(g*g') by linarith) gg
  have h13 : a3*b3 ≤ (7/10)^2 := by
    unfold Q at k2
    rw [hg, hg', ha3, hb3] at k2
    exact le_of_mul_le_mul_right (show a3*b3*(g*g') ≤ (7/10)^2*(g*g') by linarith) gg
  -- area type
  have D2 : Del A B 2 = (g*g')*(b3-a3) := by
    rw [Del2, show (A 1 - A 0)*(B 3 - B 0) - (A 3 - A 0)*(B 1 - B 0) =
      (A 1 - A 0)*(B 3 - B 1) - (A 3 - A 1)*(B 1 - B 0) by ring, hg, hg', ha3, hb3]; ring
  have D3 : Del A B 3 = (g*g')*(a2-b2) := by
    rw [Del3, show -((A 1 - A 0)*(B 2 - B 0) - (A 2 - A 0)*(B 1 - B 0)) =
      (A 2 - A 1)*(B 1 - B 0) - (A 1 - A 0)*(B 2 - B 1) by ring, hg, hg', ha2, hb2]; ring
  have sgn : (0 < a3-b3 ∧ 0 < b2-a2) ∨ (a3-b3 < 0 ∧ b2-a2 < 0) := by
    obtain ⟨e, he, -, -, t2, t3⟩ := h.hty
    rw [D2] at t2
    rw [D3] at t3
    rcases he with rfl | rfl
    · right
      have g2 := ps (g*g') (b3-a3) gg (by linarith)
      have g3 := ps (g*g') (a2-b2) gg (by linarith)
      exact ⟨by linarith, by linarith⟩
    · left
      have g2 := ps (g*g') (a3-b3) gg (by linarith)
      have g3 := ps (g*g') (b2-a2) gg (by linarith)
      exact ⟨by linarith, by linarith⟩
  have N : Norm a2 a3 b2 b3 x12 x13 x02 x03 x23 L R l2 l3 :=
    ⟨a20, by linarith, b20, by linarith, x12p, x13p, x02p, x03p, x23p, q12, q13, q02, q03, q23, rA1, rA2, rB2, rA3, rB3,
      L0, L1, R0, R1, l2p, l3p, l2le, l3le, h12, h13, sgn⟩
  obtain ⟨T, S, c, v, t, u, J, hS, ea2, eb2, ea3, eb3, ex⟩ := strip_of_norm N
  refine ⟨T, S, c, v, L, R, l2, l3, t, u, x12, x13, x02, x03, J, hS, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hR, hl2, hl3⟩⟩
  · rw [← ea2, hg]; linarith
  · rw [← eb2, hg']; linarith
  · rw [← ea3, hg]; linarith
  · rw [← eb3, hg']; linarith
  · rw [hp]; exact hx12
  · rw [hp]; exact hx13
  · rw [hp]; exact hx02
  · rw [hp]; exact hx03
  · rw [hp, hx23]; linear_combination (-p)*ex
  · rw [hp]; exact hL

/-- **S1**: the hypotheses of the full proof give the strip. -/
theorem strip_of_hyp (hD : MinkChainData epsMT_pmmppp A B m P lam c0) (h : Hyp A B m P lam c0 sig) :
    ∃ T S c v L R l2 l3 t u x12 x13 x02 x03 J : ℝ, Strip T S c v L R l2 l3 t u x12 x13 x02 x03 J ∧
      Rel A B m P lam S c v L R l2 l3 t u x12 x13 x02 x03 := by
  obtain ⟨-, -, -, -, -, hs, -, -, hrA, hrB, -⟩ := hD
  exact strip_of_rows h hs hrA hrB

end

end P32S

#print axioms P32S.strip_of_rows
#print axioms P32S.strip_of_hyp
