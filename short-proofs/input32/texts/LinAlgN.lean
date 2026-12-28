import LinAlg

set_option autoImplicit false
set_option linter.unusedVariables false

/-! # LinAlgN: the first seven equations of `linF` give `Lin` (`Lin_of_linF`), two solutions of `Lin` are equal when the layer has one solution (`lin_unique`) -/

namespace P32T
open P32L

section
variable {K : Type*} [Field K] (p : Pt K) (x : Xn K)

theorem Lin_of_linF [CharZero K] (hr : p.rho ≠ 0) (h12 : p.a12 ≠ 0) (h13 : p.a13 ≠ 0) (q2 q3 h0 : K) (h : ∀ i < 7, linF p x q2 q3 h0 i = 0) :
    Lin p (rhsH q2 q3 h0) (un p x) := by
  have e0 := h 0 (by norm_num)
  have e1 := h 1 (by norm_num)
  have e2 := h 2 (by norm_num)
  have e3 := h 3 (by norm_num)
  have e4 := h 4 (by norm_num)
  have e5 := h 5 (by norm_num)
  have e6 := h 6 (by norm_num)
  simp only [linF] at e0 e1 e2 e3 e4 e5 e6
  have hU : (un p x).U = p.S * x.U1 + p.v * x.U2 := rfl
  have hQ : (un p x).Q = x.Q := rfl
  have hG : (un p x).G = x.G := rfl
  have hW : (un p x).W = x.W := rfl
  have hLa : (un p x).La = p.S * x.L1 + p.v * x.L2 := rfl
  obtain ⟨A, hA⟩ : ∃ A, A = 2 * (p.a12 * (un p x).U + (1 + p.t) * (X2 p (un p x) - 3 * p.ue3 * (un p x).Q)) + (1 + p.t) * (p.S * q2) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 2 * (p.a13 * (un p x).U + (1 + p.t) * (X3 p (un p x) + 3 * p.ve2 * (un p x).Q)) + (1 + p.t) * (p.S * q3) := ⟨_, rfl⟩
  have k1 : p.v * p.a13 * A + p.u * p.a12 * B = 0 := by
    rw [hA, hB, X2_un, X3_un, hU, hQ]
    simp only [Pt.ve2, Pt.ue3, Pt.rho] at e0 e1 ⊢
    linear_combination p.S * e0 + 2 * p.v * e1
  have k2 : p.a13 * A - p.a12 * B = 0 := by
    rw [hA, hB, hQ]
    simp only [Pt.ve2, Pt.ue3, Pt.rho] at e4 ⊢
    linear_combination (1 + p.t) * e4
  have zA : A = 0 := by
    have h1 : (p.rho * p.a13) * A = 0 := by
      simp only [Pt.rho]
      linear_combination k1 + p.u * k2
    exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hr h13)
  have zB : B = 0 := by
    have h1 : (p.rho * p.a12) * B = 0 := by
      simp only [Pt.rho]
      linear_combination k1 - p.v * k2
    exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hr h12)
  rw [zA] at hA
  rw [zB] at hB
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show p.a12 * (un p x).U + (1 + p.t) * (X2 p (un p x) - 3 * p.ue3 * (un p x).Q) = (1 + p.t) * (p.S * (-q2 / 2))
    linear_combination (-(1 / 2) : K) * hA
  · show p.a13 * (un p x).U + (1 + p.t) * (X3 p (un p x) + 3 * p.ve2 * (un p x).Q) = (1 + p.t) * (p.S * (-q3 / 2))
    linear_combination (-(1 / 2) : K) * hB
  · show p.a12 * (un p x).G - (1 + p.t) * (p.u * (3 * p.R * p.x02^5 * K20 p (un p x) - 3 * p.x12^5 * K21 p (un p x)) + 3 * p.ue3 * (un p x).Q) = (1 + p.t) * (q2 / 2)
    rw [hG, hQ]
    linear_combination (1 / 2 : K) * e5
  · show p.a13 * (un p x).G - (1 + p.t) * (p.v * (3 * p.R * p.x03^5 * K30 p (un p x) + 3 * p.x13^5 * K31 p (un p x)) - 3 * p.ve2 * (un p x).Q) = (1 + p.t) * (q3 / 2)
    rw [hG, hQ]
    linear_combination (1 / 2 : K) * e6
  · show (2 + p.L) * (un p x).La + p.ve2 * (p.a02 * ((un p x).U + p.u * (un p x).W + oL p (un p x)) - 3 * p.x02^5 * (1 + p.s2) * K20 p (un p x))
        + p.ue3 * (p.a03 * ((un p x).U - p.v * (un p x).W + oL p (un p x)) + 3 * p.x03^5 * (1 + p.s3) * K30 p (un p x)) = p.S * (-h0 / 2)
    rw [K20_un, K30_un, oL_un, hU, hW, hLa]
    simp only [P2p, P2, P3p, P3, d02, d03, Pt.ve2] at e2 e3 ⊢
    linear_combination (p.S / 2) * e2 + p.v * e3

theorem lin_sub {r : Rhs K} {y z : Un K} (hy : Lin p r y) (hz : Lin p r z) : Lin p ⟨0, 0, 0, 0, 0⟩ (uL y z (-1)) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := hy
  obtain ⟨b1, b2, b3, b4, b5⟩ := hz
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [X2_line]
    simp only [uL]
    linear_combination a1 - b1
  · rw [X3_line]
    simp only [uL]
    linear_combination a2 - b2
  · rw [K20_line, K21_line]
    simp only [uL]
    linear_combination a3 - b3
  · rw [K30_line, K31_line]
    simp only [uL]
    linear_combination a4 - b4
  · rw [K20_line, K30_line, oL_line]
    simp only [uL]
    linear_combination a5 - b5

theorem lin_unique (hU : ∀ z : Un K, Lin p ⟨0, 0, 0, 0, 0⟩ z → z = ⟨0, 0, 0, 0, 0⟩) {r : Rhs K} {y z : Un K} (hy : Lin p r y) (hz : Lin p r z) : y = z := by
  have h := hU _ (lin_sub p hy hz)
  simp only [uL, Un.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact Un.ext (by linear_combination h1) (by linear_combination h2) (by linear_combination h3) (by linear_combination h4) (by linear_combination h5)
end

end P32T

#print axioms P32T.Lin_of_linF
#print axioms P32T.lin_unique
