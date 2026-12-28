import TileLetters

set_option autoImplicit false
set_option linter.unusedVariables false

/-! # LinAlg: the split of the linear layer

`linF` is affine in the split unknowns (`linF_line`). Every `z : Un` is `un p x` with the equations 0 and 2 (`split`), and then the
equations of `Lin` give all others (`linF_of_Lin`). `HH_eq`: `HH = S^2 oB + v oA`. `posF_map`: ring homomorphisms. -/

namespace P32T
open P32L

/-! ## Ring homomorphisms -/

section map
variable {K L : Type*} [Field K] [Field L] (f : K →+* L)

def ptMap (p : Pt K) : Pt L := ⟨f p.S, f p.c, f p.v, f p.L, f p.R, f p.t, f p.u, f p.x12, f p.x13, f p.x02, f p.x03, f p.J⟩

def tlMap (q : TL K) : TL L where
  toPt := ptMap f q.toPt
  T := f q.T
  y2 := f q.y2
  y3 := f q.y3
  y0h := f q.y0h
  y1h := f q.y1h
  rr := f q.rr
  mh := f q.mh
  mu := f q.mu
  y0 := f q.y0
  y1 := f q.y1
  eJ := f q.eJ
  N1 := f q.N1
  Mp := f q.Mp
  Y1S := f q.Y1S
  s2c := f q.s2c
  s3c := f q.s3c
  t2c := f q.t2c
  t3c := f q.t3c

theorem posF_map (q : TL K) {i : ℕ} (hi : i < 15) : posF (tlMap f q) i = f (posF q i) := by
  interval_cases i <;>
  simp only [posF, tlMap, ptMap, Pt.a12, Pt.a13, Pt.a02, Pt.a03, Pt.ve2, Pt.ue3, TL.a2, TL.a3, TL.Sg, TL.Sp, map_add, map_sub, map_mul, map_pow,
    map_one, map_ofNat]

theorem outF_map (q : TL K) {i : ℕ} (hi : i < 11) : outF (tlMap f q) i = f (outF q i) := by
  interval_cases i <;>
  simp only [outF, tlMap, ptMap, Pt.rho, Pt.a12, Pt.a13, Pt.a02, Pt.a03, Pt.ve2, Pt.ue3, TL.a2, TL.a3, TL.Sp, map_add, map_sub, map_mul, map_pow,
    map_one, map_ofNat, map_neg]

theorem nhv_map (p : Pt K) : nhv (ptMap f p) = f (nhv p) := by
  simp only [nhv, RNH, RDs, RDe, ptMap, Pt.rho, Pt.om, Pt.a12, Pt.a13, Pt.a02, Pt.a03, Pt.ve2, Pt.ue3, map_add, map_sub, map_mul, map_pow,
    map_one, map_ofNat]
end map

/-! ## The linear functions -/

section
variable {K : Type*} [Field K] (p : Pt K)

def uL (z w : Un K) (e : K) : Un K := ⟨z.U + e * w.U, z.La + e * w.La, z.W + e * w.W, z.G + e * w.G, z.Q + e * w.Q⟩
def xL (x d : Xn K) (e : K) : Xn K :=
  ⟨x.U1 + e * d.U1, x.U2 + e * d.U2, x.L1 + e * d.L1, x.L2 + e * d.L2, x.W + e * d.W, x.G + e * d.G, x.Q + e * d.Q, x.oA + e * d.oA, x.oB + e * d.oB⟩

variable (z w : Un K) (x d : Xn K) (e : K)

theorem un_line : un p (xL x d e) = uL (un p x) (un p d) e := by
  simp only [un, uL, xL, Un.mk.injEq]
  exact ⟨by ring, by ring, trivial, trivial, trivial⟩
theorem Vv_line : Vv p (uL z w e) = Vv p z + e * Vv p w := by simp only [Vv, uL]; ring
theorem oL_line : oL p (uL z w e) = oL p z + e * oL p w := by simp only [oL, uL]; ring
theorem Nu2_line : Nu2 p (uL z w e) = Nu2 p z + e * Nu2 p w := by simp only [Nu2, Vv_line]; simp only [uL]; ring
theorem Nu3_line : Nu3 p (uL z w e) = Nu3 p z + e * Nu3 p w := by simp only [Nu3, Vv_line]; simp only [uL]; ring
theorem K20_line : K20 p (uL z w e) = K20 p z + e * K20 p w := by simp only [K20, Nu2_line, oL_line]; simp only [uL]; ring
theorem K21_line : K21 p (uL z w e) = K21 p z + e * K21 p w := by simp only [K21, Nu2_line]; simp only [uL]; ring
theorem K30_line : K30 p (uL z w e) = K30 p z + e * K30 p w := by simp only [K30, Nu3_line, oL_line]; simp only [uL]; ring
theorem K31_line : K31 p (uL z w e) = K31 p z + e * K31 p w := by simp only [K31, Nu3_line]; simp only [uL]; ring
theorem X2_line : X2 p (uL z w e) = X2 p z + e * X2 p w := by simp only [X2, K20_line, K21_line, oL_line]; ring
theorem X3_line : X3 p (uL z w e) = X3 p z + e * X3 p w := by simp only [X3, K30_line, K31_line, oL_line]; ring

theorem V4_line : V4 p (xL x d e) = V4 p x + e * V4 p d := by simp only [V4, xL]; ring
theorem K20a_line : K20a p (xL x d e) = K20a p x + e * K20a p d := by simp only [K20a, xL]; ring
theorem K21a_line : K21a p (xL x d e) = K21a p x + e * K21a p d := by simp only [K21a, xL]; ring
theorem K30a_line : K30a p (xL x d e) = K30a p x + e * K30a p d := by simp only [K30a, xL]; ring
theorem K31a_line : K31a p (xL x d e) = K31a p x + e * K31a p d := by simp only [K31a, xL]; ring
theorem X2a_line : X2a p (xL x d e) = X2a p x + e * X2a p d := by simp only [X2a, K20a_line, K21a_line]; simp only [xL]; ring
theorem X3a_line : X3a p (xL x d e) = X3a p x + e * X3a p d := by simp only [X3a, K30a_line, K31a_line]; simp only [xL]; ring
theorem P2_line : P2 p (xL x d e) = P2 p x + e * P2 p d := by simp only [P2, xL]; ring
theorem P2p_line : P2p p (xL x d e) = P2p p x + e * P2p p d := by simp only [P2p, P2_line]; simp only [xL]; ring
theorem P3_line : P3 (xL x d e) = P3 x + e * P3 d := by simp only [P3, xL]; ring
theorem P3p_line : P3p p (xL x d e) = P3p p x + e * P3p p d := by simp only [P3p, P3_line]; simp only [xL]; ring
theorem K20b_line : K20b p (xL x d e) = K20b p x + e * K20b p d := by simp only [K20b, P2p_line, V4_line]; ring
theorem K21b_line : K21b p (xL x d e) = K21b p x + e * K21b p d := by simp only [K21b, P2_line, V4_line]; ring
theorem K30b_line : K30b p (xL x d e) = K30b p x + e * K30b p d := by simp only [K30b, P3p_line, V4_line]; ring
theorem K31b_line : K31b p (xL x d e) = K31b p x + e * K31b p d := by simp only [K31b, P3_line, V4_line]; ring
theorem Y2_line : Y2 p (xL x d e) = Y2 p x + e * Y2 p d := by simp only [Y2, K20b_line, K21b_line]; simp only [xL]; ring
theorem Y3_line : Y3 p (xL x d e) = Y3 p x + e * Y3 p d := by simp only [Y3, K30b_line, K31b_line]; simp only [xL]; ring

/-- the homogeneous part of `linF`: no constants, the coefficients of the outputs (7 and 8) stay -/
def linH (p : Pt K) (d : Xn K) (q2 q3 h0 : K) (i : ℕ) : K := if i < 7 then linF p d 0 0 0 i else linF p d q2 q3 h0 i

theorem linF_line (q2 q3 h0 : K) {i : ℕ} (hi : i < 9) :
    linF p (xL x d e) q2 q3 h0 i = linF p x q2 q3 h0 i + e * linH p d q2 q3 h0 i := by
  interval_cases i
  · simp only [linH, linF, X2a_line, X3a_line, show (0 : ℕ) < 7 from by norm_num, if_true]; simp only [xL]; ring
  · simp only [linH, linF, Y2_line, Y3_line, show (1 : ℕ) < 7 from by norm_num, if_true]; simp only [xL]; ring
  · simp only [linH, linF, K20a_line, K30a_line, show (2 : ℕ) < 7 from by norm_num, if_true]; simp only [xL]; ring
  · simp only [linH, linF, P2p_line, P3p_line, K20b_line, K30b_line, show (3 : ℕ) < 7 from by norm_num, if_true]; simp only [xL]; ring
  · simp only [linH, linF, un_line, X2_line, X3_line, show (4 : ℕ) < 7 from by norm_num, if_true]; simp only [xL]; ring
  · simp only [linH, linF, un_line, K20_line, K21_line, show (5 : ℕ) < 7 from by norm_num, if_true]; simp only [xL]; ring
  · simp only [linH, linF, un_line, K30_line, K31_line, show (6 : ℕ) < 7 from by norm_num, if_true]; simp only [xL]; ring
  · simp only [linH, linF, V4_line, show ¬(7 : ℕ) < 7 from by norm_num, if_false]; simp only [xL]; ring
  · simp only [linH, linF, show ¬(8 : ℕ) < 7 from by norm_num, if_false]; simp only [xL]; ring

/-! ## The split -/

theorem row0 (q2 q3 h0 : K) : linF p x q2 q3 h0 0 = dA p * x.U1 + dB p * x.L1 +
    (1 + p.t) * (p.v * p.a13 * (2 * ((p.R * d02 p - d12 p) * (p.u * p.S * x.G)) + q2) +
      p.u * p.a12 * (2 * ((p.R * d03 p + d13 p) * (p.v * p.S * x.G)) + q3)) := by
  simp only [linF, X2a, X3a, K20a, K21a, K30a, K31a, dA, dB]
  ring

theorem row2 (q2 q3 h0 : K) : linF p x q2 q3 h0 2 = dC p * x.U1 + dD p * x.L1 +
    (2 * (p.ve2 * (-(d02 p * (p.u * p.S * x.G))) + p.ue3 * (-(d03 p * (p.v * p.S * x.G)))) + h0) := by
  simp only [linF, K20a, K30a, dC, dD]
  ring

theorem cramer (a b c d r s : K) (h : a * d - b * c ≠ 0) : ∃ x y : K, a * x + b * y + r = 0 ∧ c * x + d * y + s = 0 := by
  have he : (a * d - b * c) * (a * d - b * c)⁻¹ = 1 := mul_inv_cancel₀ h
  exact ⟨(b * s - d * r) * (a * d - b * c)⁻¹, (c * r - a * s) * (a * d - b * c)⁻¹, by linear_combination (-r) * he, by linear_combination (-s) * he⟩

theorem split (hv : p.v ≠ 0) (hdet : dA p * dD p - dB p * dC p ≠ 0) (q2 q3 h0 k2 k3 k0 : K) :
    ∃ x : Xn K, un p x = z ∧ linF p x q2 q3 h0 0 = 0 ∧ linF p x q2 q3 h0 2 = 0 ∧ linF p x k2 k3 k0 7 = 0 ∧ linF p x k2 k3 k0 8 = 0 := by
  obtain ⟨U1, L1, e0, e2⟩ := cramer (dA p) (dB p) (dC p) (dD p)
    ((1 + p.t) * (p.v * p.a13 * (2 * ((p.R * d02 p - d12 p) * (p.u * p.S * z.G)) + q2) +
      p.u * p.a12 * (2 * ((p.R * d03 p + d13 p) * (p.v * p.S * z.G)) + q3)))
    (2 * (p.ve2 * (-(d02 p * (p.u * p.S * z.G))) + p.ue3 * (-(d03 p * (p.v * p.S * z.G)))) + h0) hdet
  have hv' : p.v * p.v⁻¹ = 1 := mul_inv_cancel₀ hv
  refine ⟨⟨U1, (z.U - p.S * U1) * p.v⁻¹, L1, (z.La - p.S * L1) * p.v⁻¹, z.W, z.G, z.Q,
    p.u * (p.a13 * p.J * k2 - p.a12 * p.J * k3) * ((z.W + p.c^2 * z.Q) + p.S * z.W) + p.S * (p.ve2 * k2 + p.ue3 * k3) * ((z.U - p.S * U1) * p.v⁻¹)
      - p.S * (p.R * p.om * k0) * ((z.La - p.S * L1) * p.v⁻¹),
    (p.ve2 * k2 + p.ue3 * k3) * (U1 + z.G) - p.R * p.om * k0 * L1⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine Un.ext ?_ ?_ rfl rfl rfl
    · show p.S * U1 + p.v * ((z.U - p.S * U1) * p.v⁻¹) = z.U
      linear_combination (z.U - p.S * U1) * hv'
    · show p.S * L1 + p.v * ((z.La - p.S * L1) * p.v⁻¹) = z.La
      linear_combination (z.La - p.S * L1) * hv'
  · rw [row0]
    exact e0
  · rw [row2]
    exact e2
  · simp only [linF, V4]
    ring
  · simp only [linF]
    ring

/-! the parts of the unsplit functions -/

theorem oL_un : oL p (un p x) = p.S * (p.om * x.L1) + p.v * (p.om * x.L2) := by simp only [oL, un]; ring
theorem K20_un : K20 p (un p x) = p.S * K20a p x + K20b p x := by
  simp only [K20, Nu2, Vv, oL_un, K20a, K20b, P2p, P2, V4]; simp only [un]; ring
theorem K21_un : K21 p (un p x) = p.S * K21a p x + K21b p x := by
  simp only [K21, Nu2, Vv, K21a, K21b, P2, V4]; simp only [un]; ring
theorem K30_un : K30 p (un p x) = p.S * K30a p x + p.v * K30b p x := by
  simp only [K30, Nu3, Vv, oL_un, K30a, K30b, P3p, P3, V4]; simp only [un]; ring
theorem K31_un : K31 p (un p x) = p.S * K31a p x + p.v * K31b p x := by
  simp only [K31, Nu3, Vv, K31a, K31b, P3, V4]; simp only [un]; ring
theorem X2_un : X2 p (un p x) = p.S * X2a p x + Y2 p x := by
  simp only [X2, K20_un, K21_un, oL_un, X2a, Y2, d02, d12]; ring
theorem X3_un : X3 p (un p x) = p.S * X3a p x + p.v * Y3 p x := by
  simp only [X3, K30_un, K31_un, oL_un, X3a, Y3, d03, d13]; ring

/-- the right side of `Lin` from `q2 = ph_2, q3 = ph_3, h0 = ph_0/om` -/
def rhsH (q2 q3 h0 : K) : Rhs K := ⟨-q2 / 2, -q3 / 2, q2 / 2, q3 / 2, -h0 / 2⟩

theorem linF_of_Lin [CharZero K] (hv : p.v ≠ 0) (ht : 1 + p.t ≠ 0) (q2 q3 h0 : K) (h : Lin p (rhsH q2 q3 h0) (un p x))
    (e0 : linF p x q2 q3 h0 0 = 0) (e2 : linF p x q2 q3 h0 2 = 0) {i : ℕ} (hi : i < 7) : linF p x q2 q3 h0 i = 0 := by
  obtain ⟨s2, s3, n2, n3, z0⟩ := h
  simp only [rhsH] at s2 s3 n2 n3 z0
  have hU : (un p x).U = p.S * x.U1 + p.v * x.U2 := rfl
  have hQ : (un p x).Q = x.Q := rfl
  have hG : (un p x).G = x.G := rfl
  have hW : (un p x).W = x.W := rfl
  have hLa : (un p x).La = p.S * x.L1 + p.v * x.L2 := rfl
  have h2v : (2 : K) * p.v ≠ 0 := mul_ne_zero two_ne_zero hv
  interval_cases i
  · exact e0
  · refine (mul_eq_zero.mp (?_ : 2 * p.v * linF p x q2 q3 h0 1 = 0)).resolve_left h2v
    simp only [linF] at e0 ⊢
    rw [X2_un, hU, hQ] at s2
    rw [X3_un, hU, hQ] at s3
    simp only [Pt.ve2, Pt.ue3, Pt.rho] at s2 s3 e0 ⊢
    linear_combination 2 * p.v * p.a13 * s2 + 2 * p.u * p.a12 * s3 - p.S * e0
  · exact e2
  · refine (mul_eq_zero.mp (?_ : 2 * p.v * linF p x q2 q3 h0 3 = 0)).resolve_left h2v
    simp only [linF, P2p, P2, P3p, P3] at e2 ⊢
    rw [K20_un, K30_un, oL_un, hU, hW, hLa] at z0
    simp only [d02, d03, Pt.ve2] at z0 e2 ⊢
    linear_combination 2 * z0 - p.S * e2
  · refine (mul_eq_zero.mp (?_ : (1 + p.t) * linF p x q2 q3 h0 4 = 0)).resolve_left ht
    simp only [linF]
    rw [hQ] at s2 s3
    simp only [Pt.ve2, Pt.ue3, Pt.rho] at s2 s3 ⊢
    linear_combination 2 * p.a13 * s2 - 2 * p.a12 * s3
  · simp only [linF]
    rw [hG, hQ] at n2
    linear_combination 2 * n2
  · simp only [linF]
    rw [hG, hQ] at n3
    linear_combination 2 * n3

/-- `H` in the split letters -/
theorem HH_eq (q2 q3 h0 : K) (e7 : linF p x q2 q3 h0 7 = 0) (e8 : linF p x q2 q3 h0 8 = 0) :
    HH p (un p x) (p.om * h0) q2 q3 = p.v * x.oA + p.S^2 * x.oB := by
  simp only [linF, V4] at e7 e8
  simp only [HH, Vv]
  simp only [un, Pt.ve2, Pt.ue3] at e7 e8 ⊢
  linear_combination p.v * e7 + p.S^2 * e8

end

end P32T

#print axioms P32T.linF_line
#print axioms P32T.split
#print axioms P32T.linF_of_Lin
#print axioms P32T.HH_eq
