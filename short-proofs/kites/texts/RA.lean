import L1

set_option autoImplicit false

/-!
# RA.lean: the facts of a kite on the branch of the boxes

`Br k`: `x3 < x2`, `a2 > 0`, `u < 0 < v`, `T b2 < 0`, `pi < 1` (from `Tyr`; `pi` may be negative). `facts`: then `X_j = xi B_j`, `Y_j = (T K - xi) B_j` with `B2 > B3 > 0`, `xi > 0`,
`S = sqrt S22 > 0`, `g S (B2 - B3) = B2`, `g > 1`, and the masses in these numbers.
-/

namespace KSL

open KS

theorem pos_l {a b : ℝ} (ha : 0 < a) (h : 0 < a * b) : 0 < b := (mul_pos_iff_of_pos_left ha).mp h
theorem neg_l {a b : ℝ} (ha : 0 < a) (h : a * b < 0) : b < 0 := by
  by_contra h1
  have h2 := mul_nonneg ha.le (not_lt.mp h1)
  linarith
theorem pos_n {a b : ℝ} (ha : a < 0) (h : a * b < 0) : 0 < b := by
  by_contra h1
  have h2 := mul_nonneg (neg_nonneg.mpr ha.le) (neg_nonneg.mpr (not_lt.mp h1))
  linarith
theorem neg_n {a b : ℝ} (ha : a < 0) (h : 0 < a * b) : b < 0 := by
  by_contra h1
  have h2 := mul_nonneg (neg_nonneg.mpr ha.le) (not_lt.mp h1)
  linarith

/-- the branch: the fields of `Tyr` that are needed -/
structure Br (k : KD) : Prop where
  hx : k.x3 < k.x2
  a2 : 0 < k.a2
  u : k.u < 0
  v : 0 < k.v
  b2 : k.T * k.b2 < 0
  p1 : k.pi < 1

structure Fx (k : KD) (xi S : ℝ) : Prop where
  K0 : 0 < k.K
  E0 : 0 < k.E
  t0 : k.t0 < 0
  g1 : 1 < k.g
  B2 : 0 < k.B2
  B3 : 0 < k.B3
  d : 0 < k.B2 - k.B3
  xi0 : 0 < xi
  et0 : k.T * k.K - xi < 0
  X2 : k.X2 = xi * k.B2
  X3 : k.X3 = xi * k.B3
  Y2 : k.Y2 = (k.T * k.K - xi) * k.B2
  Y3 : k.Y3 = (k.T * k.K - xi) * k.B3
  L : k.x2 - k.x3 = xi * (k.B2 - k.B3)
  LW : k.W2 - k.W3 = (k.T * k.K - xi) * (k.B2 - k.B3)
  S0 : 0 < S
  S2 : S ^ 2 = k.S22
  KS : k.K * k.S22 = xi * (xi - k.T * k.K) * k.B2 ^ 2
  gd : k.g * S * (k.B2 - k.B3) = k.B2
  md : k.m * (k.g ^ 3 - 1) * (k.B2 - k.B3) = 2 * k.v * k.B3
  nd : k.n * (k.g ^ 3 - 1) * (k.B2 - k.B3) = -(2 * k.u * k.B2)
  mu : k.m * k.u * (k.E * (k.B2 - k.B3)) = 2 * k.t0 * k.B3
  nv : k.n * k.v * (k.E * (k.B2 - k.B3)) = -(2 * k.t0 * k.B2)

theorem facts {k : KD} (h : Br k) : ∃ xi, Fx k xi (Real.sqrt k.S22) := by
  have K0 := k.K_pos
  have E0 := k.E_pos
  have hL : 0 < k.x2 - k.x3 := by linarith [h.hx]
  have t0 : k.t0 < 0 := by
    have h5 : 0 < k.pi ^ 2 + k.pi + 1 := by nlinarith only [sq_nonneg (k.pi + 1 / 2)]
    have h6 : k.t0 = (k.pi ^ 2 + k.pi + 1) * (k.pi - 1) := by unfold KD.t0; ring
    rw [h6]; exact mul_neg_of_pos_of_neg h5 (by linarith [h.p1])
  have huv : k.u * k.v < 0 := mul_neg_of_neg_of_pos h.u h.v
  have t3 : 0 < k.t3 := pos_n t0 (by rw [k.t03]; exact mul_neg_of_neg_of_pos huv E0)
  have g1 : 0 < k.g - 1 := by
    have h5 : 0 < k.g ^ 2 + k.g + 1 := by nlinarith only [sq_nonneg (k.g + 1 / 2)]
    apply pos_l h5
    have h6 : (k.g ^ 2 + k.g + 1) * (k.g - 1) = k.t3 := by unfold KD.t3; ring
    rw [h6]; exact t3
  have n0 : 0 < k.n * k.t3 := mul_pos k.hn t3
  have m0 : 0 < k.m * k.t3 := mul_pos k.hm t3
  have X2 : 0 < k.X2 := pos_n h.u (by have h1 := k.r2z; have h2 := mul_pos n0 hL; linarith)
  have X3 : 0 < k.X3 := pos_l h.v (by have h1 := k.r3z; have h2 := mul_pos m0 hL; linarith)
  have hL' : k.W2 - k.W3 < 0 := neg_l hL k.xw_neg
  have Y2 : k.Y2 < 0 := neg_n h.u (by have h1 := k.r2w; have h2 := mul_neg_of_pos_of_neg n0 hL'; linarith)
  have B2 : 0 < k.B2 := by
    have h1 := k.d2r
    have h2 := k.d2i
    have h3 : (k.a2 ^ 2 + k.b2 ^ 2) ^ 2 * (k.x2 + k.W2) = -(2 * k.K * k.a2 * k.b2) := by
      unfold KD.K
      linear_combination (2 * k.a2 * k.b2) * h1 - (k.a2 ^ 2 - k.b2 ^ 2) * h2
    have h4 : (k.a2 ^ 2 + k.b2 ^ 2) ^ 2 * (k.T * (k.X2 + k.Y2)) = 2 * k.K * (k.a2 * -(k.T * k.b2)) + 2 * k.T ^ 2 * (k.a2 ^ 2 + k.b2 ^ 2) ^ 2 := by
      unfold KD.X2 KD.Y2
      linear_combination k.T * h3
    have h5 : 0 < (k.a2 ^ 2 + k.b2 ^ 2) ^ 2 := by have := h.a2; positivity
    have h7 : 0 < k.T * (k.X2 + k.Y2) := by
      apply pos_l h5
      have h8 := mul_pos (mul_pos two_pos K0) (mul_pos h.a2 (neg_pos.mpr h.b2))
      have h9 : 0 ≤ 2 * k.T ^ 2 * (k.a2 ^ 2 + k.b2 ^ 2) ^ 2 := by positivity
      rw [h4]; linarith
    have h10 : k.T * (k.X2 + k.Y2) = (k.T ^ 2 * k.K) * k.B2 := by rw [← k.hB2]; ring
    have h11 : 0 < k.T ^ 2 * k.K := mul_pos (by have := k.hT; positivity) K0
    exact pos_l h11 (by rw [← h10]; exact h7)
  obtain ⟨xi, hX2⟩ : ∃ xi : ℝ, k.X2 = xi * k.B2 := ⟨k.X2 / k.B2, (div_mul_cancel₀ _ B2.ne').symm⟩
  have xi0 : 0 < xi := pos_l B2 (by rw [mul_comm, ← hX2]; exact X2)
  have hX3 : k.X3 = xi * k.B3 := mul_right_cancel₀ B2.ne' (by linear_combination k.B3 * hX2 - k.XB)
  have B3 : 0 < k.B3 := pos_l xi0 (by rw [← hX3]; exact X3)
  have hY2 : k.Y2 = (k.T * k.K - xi) * k.B2 := by linear_combination -hX2 - k.hB2
  have hY3 : k.Y3 = (k.T * k.K - xi) * k.B3 := by linear_combination -hX3 - k.hB3
  have et0 : k.T * k.K - xi < 0 := neg_l B2 (by rw [mul_comm, ← hY2]; exact Y2)
  have L : k.x2 - k.x3 = xi * (k.B2 - k.B3) := by rw [← k.X23]; linear_combination hX2 - hX3
  have LW : k.W2 - k.W3 = (k.T * k.K - xi) * (k.B2 - k.B3) := by rw [← k.Y23]; linear_combination hY2 - hY3
  have d : 0 < k.B2 - k.B3 := pos_l xi0 (by rw [← L]; exact hL)
  have hKS : k.K * k.S22 = xi * (xi - k.T * k.K) * k.B2 ^ 2 := by rw [k.hS22, hX2, hY2]; ring
  have S22 : 0 < k.S22 := pos_l K0 (by rw [k.hS22]; linarith [mul_neg_of_pos_of_neg X2 Y2])
  have S0 : 0 < Real.sqrt k.S22 := Real.sqrt_pos.mpr S22
  have S2 : Real.sqrt k.S22 ^ 2 = k.S22 := Real.sq_sqrt S22.le
  have hg : 0 < k.g := by linarith
  have gd : k.g * Real.sqrt k.S22 * (k.B2 - k.B3) = k.B2 := by
    have h2 : (k.g * Real.sqrt k.S22 * (k.B2 - k.B3)) ^ 2 = k.B2 ^ 2 := by
      have h3 : (k.g * Real.sqrt k.S22 * (k.B2 - k.B3)) ^ 2 = k.g ^ 2 * Real.sqrt k.S22 ^ 2 * (k.B2 - k.B3) ^ 2 := by ring
      rw [h3, S2]
      have h4 := k.d23
      rw [L, LW] at h4
      have h5 : k.K = 4 * k.pi ^ 2 := rfl
      apply mul_left_cancel₀ K0.ne'
      linear_combination (k.g ^ 2 * (k.B2 - k.B3) ^ 2) * hKS - k.B2 ^ 2 * h4 - k.B2 ^ 2 * h5
    exact (pow_left_inj₀ (mul_pos (mul_pos hg S0) d).le B2.le two_ne_zero).mp h2
  have h03 : k.t0 * (k.g ^ 3 - 1) = k.u * k.v * k.E := k.t03
  have md : k.m * (k.g ^ 3 - 1) * (k.B2 - k.B3) = 2 * k.v * k.B3 := by
    apply mul_left_cancel₀ xi0.ne'
    have h1 : k.m * (k.g ^ 3 - 1) * (k.x2 - k.x3) = 2 * k.v * k.X3 := k.r3z
    rw [L, hX3] at h1
    linear_combination h1
  have nd : k.n * (k.g ^ 3 - 1) * (k.B2 - k.B3) = -(2 * k.u * k.B2) := by
    apply mul_left_cancel₀ xi0.ne'
    have h1 : k.n * (k.g ^ 3 - 1) * (k.x2 - k.x3) = -(2 * k.u * k.X2) := k.r2z
    rw [L, hX2] at h1
    linear_combination h1
  have mu : k.m * k.u * (k.E * (k.B2 - k.B3)) = 2 * k.t0 * k.B3 := by
    apply mul_left_cancel₀ h.v.ne'
    linear_combination k.t0 * md - (k.m * (k.B2 - k.B3)) * h03
  have nv : k.n * k.v * (k.E * (k.B2 - k.B3)) = -(2 * k.t0 * k.B2) := by
    apply mul_left_cancel₀ k.hu
    linear_combination k.t0 * nd - (k.n * (k.B2 - k.B3)) * h03
  exact ⟨xi, ⟨K0, E0, t0, by linarith, B2, B3, d, xi0, et0, hX2, hX3, hY2, hY3, L, LW, S0, S2, hKS, gd, md, nd, mu, nv⟩⟩

end KSL

#print axioms KSL.facts
