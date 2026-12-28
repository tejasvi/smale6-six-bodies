import KF

set_option autoImplicit false

/-!
# L1.lean: the linear algebra of the 3 x 3 form, real numbers only

For a displacement `v = (a, b, q; a', b', q')` (`dz02 ~ a + i q`, `dz03 ~ b + i q`, `dw02 ~ a' + i q'`, `dw03 ~ b' + i q'`) the vector `x = X(v)` (`IsX`).
`Rows x f2 f3 f0`: the rows of the linearized core for a vector with the forcing `(f2, f3, f0)` in the rows W.
* `rows_Xe, rows_Xw, rows_Xa, rows_F2, rows_F3`: the five basis vectors satisfy rows.
* `Q_adj`: `Q (X(v)) y = 3/2 (2 q f0 + m a f2 + n b f3)` for every `y` with rows and forcing `f` (so `0` for `Xe, Xw, Xa`).
* `main_identity` (Cramer): the value of the form of the forcings times `D3` is the bordered determinant.
* `homog`: `D3 /= 0` and no forcing leave only the scaling.
-/

namespace KS

namespace KD

variable (k : KD)

/-! ### relations of the chart -/

theorem pi_ne : k.pi ≠ 0 := by
  intro h2
  have h3 := k.d2r
  have h4 := k.d2i
  rw [h2] at h3
  have h5 : (k.a2 ^ 2 + k.b2 ^ 2) ^ 2 * ((1 + k.x2 ^ 2) * (1 + k.W2 ^ 2)) = 0 := by
    linear_combination ((k.a2 ^ 2 - k.b2 ^ 2) * (k.x2 * k.W2 - 1) + 2 * k.a2 * k.b2 * (k.x2 + k.W2)) * h3 +
      (2 * k.a2 * k.b2 * (k.x2 * k.W2 - 1) - (k.a2 ^ 2 - k.b2 ^ 2) * (k.x2 + k.W2)) * h4
  have h6 : (1 + k.x2 ^ 2) * (1 + k.W2 ^ 2) ≠ 0 := by positivity
  have h7 : k.a2 ^ 2 + k.b2 ^ 2 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp ((mul_eq_zero.mp h5).resolve_right h6)
  have h8 : k.a2 = 0 := by nlinarith only [sq_nonneg k.a2, sq_nonneg k.b2, h7]
  have h9 : k.b2 = 0 := by nlinarith only [sq_nonneg k.a2, sq_nonneg k.b2, h7]
  have h10 := k.c2r
  have h11 := k.c2i
  rw [h8, h9] at h10 h11
  have h12 : k.u = -1 := by linarith
  rw [h12] at h11
  exact k.hT (by linarith)

theorem K_pos : 0 < k.K := by
  have := k.pi_ne
  unfold K; positivity

theorem E_pos : 0 < k.E := by unfold E; positivity

theorem g_ne : k.g ≠ 0 := by
  intro h
  have h1 := k.d23
  have h2 := k.K_pos
  unfold K at h2
  rw [h] at h1
  norm_num at h1
  exact k.pi_ne h1

theorem N2_ne : k.a2 ^ 2 + k.b2 ^ 2 ≠ 0 := by
  intro h7
  have h8 : k.a2 = 0 := by nlinarith only [sq_nonneg k.a2, sq_nonneg k.b2, h7]
  have h9 : k.b2 = 0 := by nlinarith only [sq_nonneg k.a2, sq_nonneg k.b2, h7]
  have h1 := k.d2r
  have h2 := k.K_pos
  unfold K at h2
  rw [h8, h9] at h1
  linarith

theorem N3_ne : k.a3 ^ 2 + k.b3 ^ 2 ≠ 0 := by
  intro h7
  have h8 : k.a3 = 0 := by nlinarith only [sq_nonneg k.a3, sq_nonneg k.b3, h7]
  have h9 : k.b3 = 0 := by nlinarith only [sq_nonneg k.a3, sq_nonneg k.b3, h7]
  have h1 := k.d3r
  have h2 := k.K_pos
  unfold K at h2
  rw [h8, h9] at h1
  linarith

theorem xw_neg : (k.x2 - k.x3) * (k.W2 - k.W3) < 0 := by
  by_contra h
  have h1 : 0 ≤ k.g ^ 2 * ((k.x2 - k.x3) * (k.W2 - k.W3)) := mul_nonneg (sq_nonneg _) (not_lt.mp h)
  have h2 := k.K_pos
  unfold K at h2
  have h3 := k.d23
  linarith

theorem x23_ne : k.x2 - k.x3 ≠ 0 := by
  intro h; have h1 := k.xw_neg; rw [h, zero_mul] at h1; exact lt_irrefl 0 h1

theorem W23_ne : k.W2 - k.W3 ≠ 0 := by
  intro h; have h1 := k.xw_neg; rw [h, mul_zero] at h1; exact lt_irrefl 0 h1

theorem t0_ne : k.t0 ≠ 0 := k.ht0
theorem t3_ne : k.t3 ≠ 0 := k.ht3

theorem X23 : k.X2 - k.X3 = k.x2 - k.x3 := by unfold X2 X3; ring
theorem Y23 : k.Y2 - k.Y3 = k.W2 - k.W3 := by unfold Y2 Y3; ring
theorem X23_ne : k.X2 - k.X3 ≠ 0 := by rw [k.X23]; exact k.x23_ne
theorem Y23_ne : k.Y2 - k.Y3 ≠ 0 := by rw [k.Y23]; exact k.W23_ne

theorem r2z : k.n * k.t3 * (k.x2 - k.x3) = -(2 * k.u * k.X2) := by unfold t3 X2; linear_combination k.f2z
theorem r2w : k.n * k.t3 * (k.W2 - k.W3) = -(2 * k.u * k.Y2) := by unfold t3 Y2; linear_combination k.f2w
theorem r3z : k.m * k.t3 * (k.x2 - k.x3) = 2 * k.v * k.X3 := by unfold t3 X3; linear_combination -k.f3z
theorem r3w : k.m * k.t3 * (k.W2 - k.W3) = 2 * k.v * k.Y3 := by unfold t3 Y3; linear_combination -k.f3w
theorem t03 : k.t0 * k.t3 = k.u * k.v * k.E := by unfold t0 t3 E; exact k.ht

theorem X2_ne : k.X2 ≠ 0 := by
  intro h; have h1 := k.r2z; rw [h, mul_zero, neg_zero] at h1
  exact mul_ne_zero (mul_ne_zero k.hn.ne' k.t3_ne) k.x23_ne h1
theorem Y2_ne : k.Y2 ≠ 0 := by
  intro h; have h1 := k.r2w; rw [h, mul_zero, neg_zero] at h1
  exact mul_ne_zero (mul_ne_zero k.hn.ne' k.t3_ne) k.W23_ne h1

/-- `X2 / Y2 = X3 / Y3` -/
theorem XY : k.X2 * k.Y3 = k.X3 * k.Y2 := by
  have h : 2 * k.u * k.v * (k.X2 * k.Y3 - k.X3 * k.Y2) * (2 * (k.x2 - k.x3)) = 0 := by
    have e1 : 2 * k.u * k.X2 * (k.W2 - k.W3) = 2 * k.u * k.Y2 * (k.x2 - k.x3) := by
      linear_combination (k.W2 - k.W3) * k.r2z - (k.x2 - k.x3) * k.r2w
    have e2 := k.X23
    have e3 := k.Y23
    rw [← e2, ← e3] at e1
    linear_combination (-2 * k.v * (k.x2 - k.x3)) * e1
  have h1 : 2 * k.u * k.v * (2 * (k.x2 - k.x3)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero k.hu) k.hv) (mul_ne_zero two_ne_zero k.x23_ne)
  have h2 : 2 * k.u * k.v * (2 * (k.x2 - k.x3)) * (k.X2 * k.Y3 - k.X3 * k.Y2) = 0 := by linear_combination h
  have h3 := (mul_eq_zero.mp h2).resolve_left h1
  linarith

/-- `X2 /= Y2`, because the differences of the `x` and of the `W` have opposite signs -/
theorem d2_ne : k.x2 - k.W2 ≠ 0 := by
  intro h
  have h1 : k.Y2 = k.X2 := by unfold X2 Y2; linarith
  have h2 : k.X2 * (k.Y3 - k.X3) = 0 := by have := k.XY; rw [h1] at this; linear_combination this
  have h3 := (mul_eq_zero.mp h2).resolve_left k.X2_ne
  have h4 : k.W2 - k.W3 = k.x2 - k.x3 := by rw [← k.X23, ← k.Y23]; linarith
  have h5 := k.xw_neg
  rw [h4] at h5
  linarith [mul_self_nonneg (k.x2 - k.x3)]

/-! ### `m u`, `n v` -/

/-- `2 t0 / (E (X2 - X3))` -/
noncomputable def rr : ℝ := 2 * k.t0 / (k.E * (k.X2 - k.X3))
noncomputable def ss : ℝ := 2 * k.t0 / (k.E * (k.Y2 - k.Y3))

theorem rr_t0 : k.rr * (k.X2 - k.X3) = 2 * k.t0 / k.E := by
  have h1 := k.E_pos.ne'
  have h2 := k.X23_ne
  unfold rr; field_simp
theorem ss_t0 : k.ss * (k.Y2 - k.Y3) = 2 * k.t0 / k.E := by
  have h1 := k.E_pos.ne'
  have h2 := k.Y23_ne
  unfold ss; field_simp
theorem t0E : 2 * k.t0 / k.E * k.E = 2 * k.t0 := by
  have h1 := k.E_pos.ne'
  field_simp

theorem mu_rr : k.m * k.u = k.rr * k.X3 := by
  have h1 := k.E_pos.ne'
  have h2 := k.X23_ne
  have h : k.t3 * ((k.x2 - k.x3) * k.E * (k.m * k.u) - 2 * k.t0 * k.X3) = 0 := by
    linear_combination (k.u * k.E) * k.r3z - 2 * k.X3 * k.t03
  have h3 := (mul_eq_zero.mp h).resolve_left k.t3_ne
  unfold rr
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero h1 h2), k.X23]
  linear_combination h3
theorem nv_rr : k.n * k.v = -(k.rr * k.X2) := by
  have h1 := k.E_pos.ne'
  have h2 := k.X23_ne
  have h : k.t3 * ((k.x2 - k.x3) * k.E * (k.n * k.v) + 2 * k.t0 * k.X2) = 0 := by
    linear_combination (k.v * k.E) * k.r2z + 2 * k.X2 * k.t03
  have h3 := (mul_eq_zero.mp h).resolve_left k.t3_ne
  unfold rr
  rw [div_mul_eq_mul_div, ← neg_div, eq_div_iff (mul_ne_zero h1 h2), k.X23]
  linear_combination h3
theorem mu_ss : k.m * k.u = k.ss * k.Y3 := by
  have h1 := k.E_pos.ne'
  have h2 := k.Y23_ne
  have h : k.t3 * ((k.W2 - k.W3) * k.E * (k.m * k.u) - 2 * k.t0 * k.Y3) = 0 := by
    linear_combination (k.u * k.E) * k.r3w - 2 * k.Y3 * k.t03
  have h3 := (mul_eq_zero.mp h).resolve_left k.t3_ne
  unfold ss
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero h1 h2), k.Y23]
  linear_combination h3
theorem nv_ss : k.n * k.v = -(k.ss * k.Y2) := by
  have h1 := k.E_pos.ne'
  have h2 := k.Y23_ne
  have h : k.t3 * ((k.W2 - k.W3) * k.E * (k.n * k.v) + 2 * k.t0 * k.Y2) = 0 := by
    linear_combination (k.v * k.E) * k.r2w + 2 * k.Y2 * k.t03
  have h3 := (mul_eq_zero.mp h).resolve_left k.t3_ne
  unfold ss
  rw [div_mul_eq_mul_div, ← neg_div, eq_div_iff (mul_ne_zero h1 h2), k.Y23]
  linear_combination h3

/-! ### `B2`, `B3` -/

theorem hB2 : k.T * k.K * k.B2 = k.X2 + k.Y2 := by
  have h1 := k.hT
  have h2 := k.K_pos.ne'
  unfold B2; field_simp
theorem hB3 : k.T * k.K * k.B3 = k.X3 + k.Y3 := by
  have h1 := k.hT
  have h2 := k.K_pos.ne'
  unfold B3; field_simp
theorem hS22 : k.K * k.S22 = -(k.X2 * k.Y2) := by
  have h2 := k.K_pos.ne'
  unfold S22; field_simp
theorem XB : k.X2 * k.B3 = k.X3 * k.B2 := by
  apply mul_left_cancel₀ (mul_ne_zero k.hT k.K_pos.ne')
  linear_combination k.X2 * k.hB3 - k.X3 * k.hB2 + k.XY
theorem YB : k.Y2 * k.B3 = k.Y3 * k.B2 := by
  apply mul_left_cancel₀ (mul_ne_zero k.hT k.K_pos.ne')
  linear_combination k.Y2 * k.hB3 - k.Y3 * k.hB2 - k.XY
theorem B3_of_B2 (h : k.B2 = 0) : k.B3 = 0 := by
  have h1 := k.XB
  rw [h, mul_zero] at h1
  exact (mul_eq_zero.mp h1).resolve_left k.X2_ne

/-! ### the two linear functions behind `AC` -/

noncomputable def dZ (x : Vec) : ℝ := x.al - k.T * x.eps + k.X2 * k.B3 * x.om
noncomputable def dW (x : Vec) : ℝ := x.al - k.T * x.eps + k.Y2 * k.B3 * x.om

theorem AC_eq (x y : Vec) : k.AC x y = (k.dZ x * k.dW y + k.dW x * k.dZ y) / 2 := by
  unfold AC dZ dW
  linear_combination (k.B3 / 2 * (x.al * y.om + x.om * y.al) - k.T * k.B3 / 2 * (x.eps * y.om + x.om * y.eps)) * k.hB2 -
    (k.B3 ^ 2 * (x.om * y.om)) * k.hS22

theorem Q_symm (x y : Vec) : k.Q x y = k.Q y x := by
  unfold Q AC; ring

/-! ### rows -/

/-- the rows of the linearized core for the vector `x`, forcing `(f2, f3, f0)` in the rows W -/
structure Rows (x : Vec) (f2 f3 f0 : ℝ) : Prop where
  z2 : 2 * (x.r02 * k.x2 + x.j02) + k.n * x.e23 * (k.x2 - k.x3) = 2 * k.u * k.dZ x
  z3 : 2 * (x.r03 * k.x3 + x.j03) - k.m * x.e23 * (k.x2 - k.x3) = 2 * k.v * k.dZ x
  z0 : 2 * x.e01 + k.m * (x.r02 - x.j02 * k.x2) + k.n * (x.r03 - x.j03 * k.x3) = 2 * k.t0 / k.E * k.T * k.dZ x
  w2 : 2 * (x.r02 * k.W2 + x.j02) + k.n * x.e23 * (k.W2 - k.W3) = 2 * k.u * k.dW x - f2
  w3 : 2 * (x.r03 * k.W3 + x.j03) - k.m * x.e23 * (k.W2 - k.W3) = 2 * k.v * k.dW x - f3
  w0 : 2 * x.e01 + k.m * (x.r02 - x.j02 * k.W2) + k.n * (x.r03 - x.j03 * k.W3) = 2 * k.t0 / k.E * k.T * k.dW x - f0

theorem hx2 : k.x2 = k.X2 - k.T := by unfold X2; ring
theorem hx3 : k.x3 = k.X3 - k.T := by unfold X3; ring
theorem hW2 : k.W2 = k.Y2 - k.T := by unfold Y2; ring
theorem hW3 : k.W3 = k.Y3 - k.T := by unfold Y3; ring
theorem hE : k.E = 1 + k.T ^ 2 := rfl

theorem rows_Xe : k.Rows k.Xe 0 0 0 := by
  constructor <;> simp only [Xe, dZ, dW]
  · have h := k.r2z; rw [k.hx2, k.hx3] at h ⊢; linear_combination h
  · have h := k.r3z; rw [k.hx2, k.hx3] at h ⊢; linear_combination -h
  · linear_combination k.mu_rr + k.nv_rr - k.rr_t0
  · have h := k.r2w; rw [k.hW2, k.hW3] at h ⊢; linear_combination h
  · have h := k.r3w; rw [k.hW2, k.hW3] at h ⊢; linear_combination -h
  · linear_combination k.mu_ss + k.nv_ss - k.ss_t0

theorem rows_Xa : k.Rows k.Xa 0 0 0 := by
  constructor <;> simp only [Xa, dZ, dW]
  · ring
  · ring
  · rw [k.hx2, k.hx3]; linear_combination -(k.X2 - k.T) * k.mu_rr - (k.X3 - k.T) * k.nv_rr - k.T * k.rr_t0
  · ring
  · ring
  · rw [k.hW2, k.hW3]; linear_combination -(k.Y2 - k.T) * k.mu_ss - (k.Y3 - k.T) * k.nv_ss - k.T * k.ss_t0

theorem rows_Xw : k.Rows k.Xw 0 0 0 := by
  constructor <;> simp only [Xw, dZ, dW]
  · rw [k.hx2, k.hx3]; ring
  · rw [k.hx2, k.hx3]; linear_combination -(2 * k.v) * k.XB
  · rw [k.hx2, k.hx3]
    linear_combination -(k.B2 + k.B3) * k.t0E + k.B3 * (1 - k.T * (k.X2 - k.T)) * k.mu_rr + k.B2 * (1 - k.T * (k.X3 - k.T)) * k.nv_rr -
      (k.E * (k.B2 + k.B3) - k.T * k.X2 * k.B3) * k.rr_t0 + k.rr * (k.X2 - k.X3) * (k.B2 + k.B3) * k.hE + k.rr * (1 + k.T ^ 2 - k.T * k.X2) * k.XB
  · rw [k.hW2, k.hW3]; ring
  · rw [k.hW2, k.hW3]; linear_combination -(2 * k.v) * k.YB
  · rw [k.hW2, k.hW3]
    linear_combination -(k.B2 + k.B3) * k.t0E + k.B3 * (1 - k.T * (k.Y2 - k.T)) * k.mu_ss + k.B2 * (1 - k.T * (k.Y3 - k.T)) * k.nv_ss -
      (k.E * (k.B2 + k.B3) - k.T * k.Y2 * k.B3) * k.ss_t0 + k.ss * (k.Y2 - k.Y3) * (k.B2 + k.B3) * k.hE + k.ss * (1 + k.T ^ 2 - k.T * k.Y2) * k.YB

theorem rows_F2 : k.Rows k.F2 (2 * (k.x2 - k.W2)) 0 (k.m * k.x2 * (k.x2 - k.W2)) := by
  constructor <;> simp only [F2, dZ, dW] <;> ring

theorem rows_F3 : k.Rows k.F3 0 (2 * (k.x3 - k.W3)) (k.n * k.x3 * (k.x3 - k.W3)) := by
  constructor <;> simp only [F3, dZ, dW] <;> ring

/-! ### the vector of a displacement -/

/-- real and imaginary part of `(a + i b)^5` -/
noncomputable def p5r (a b : ℝ) : ℝ := a ^ 5 - 10 * a ^ 3 * b ^ 2 + 5 * a * b ^ 4
noncomputable def p5i (a b : ℝ) : ℝ := 5 * a ^ 4 * b - 10 * a ^ 2 * b ^ 3 + b ^ 5

/-- `x = X(v)`: `2 K e_ij = 3 Ph_ij^5 (omega_ij dz_ij + zeta_ij dw_ij)`, and the two linear functions `dZ`, `dW` -/
structure IsX (x : Vec) (a b q a' b' q' : ℝ) : Prop where
  e01 : k.K * x.e01 = -6 * k.pi ^ 5 * (q + q')
  r02 : 2 * k.K * x.r02 = 3 * (p5r k.a2 k.b2 * -(k.W2 * a + q + k.x2 * a' + q') - p5i k.a2 k.b2 * (a - k.W2 * q + a' - k.x2 * q'))
  j02 : 2 * k.K * x.j02 = 3 * (p5r k.a2 k.b2 * (a - k.W2 * q + a' - k.x2 * q') + p5i k.a2 k.b2 * -(k.W2 * a + q + k.x2 * a' + q'))
  r03 : 2 * k.K * x.r03 = 3 * (p5r k.a3 k.b3 * -(k.W3 * b + q + k.x3 * b' + q') - p5i k.a3 k.b3 * (b - k.W3 * q + b' - k.x3 * q'))
  j03 : 2 * k.K * x.j03 = 3 * (p5r k.a3 k.b3 * (b - k.W3 * q + b' - k.x3 * q') + p5i k.a3 k.b3 * -(k.W3 * b + q + k.x3 * b' + q'))
  e23 : 2 * k.K * x.e23 = 3 * k.g ^ 5 * ((k.W2 - k.W3) * (b - a) + (k.x2 - k.x3) * (b' - a'))
  dz : (k.X2 - k.X3) * k.dZ x = k.X2 * b - k.X3 * a - k.T * q * (k.X2 - k.X3)
  dw : (k.Y2 - k.Y3) * k.dW x = k.Y2 * b' - k.Y3 * a' - k.T * q' * (k.Y2 - k.Y3)

theorem p5_sq (a b : ℝ) : p5r a b ^ 2 + p5i a b ^ 2 = (a ^ 2 + b ^ 2) ^ 5 := by unfold p5r p5i; ring

theorem k5_inv {a b K r j S U : ℝ} (hN : a ^ 2 + b ^ 2 ≠ 0) (hr : 2 * K * r = 3 * (p5r a b * S - p5i a b * U))
    (hj : 2 * K * j = 3 * (p5r a b * U + p5i a b * S)) :
    K * (r * k5r a b - j * k5i a b) = 3 / 2 * S ∧ K * (r * k5i a b + j * k5r a b) = 3 / 2 * U := by
  have hN5 : (a ^ 2 + b ^ 2) ^ 5 ≠ 0 := pow_ne_zero 5 hN
  have e1 : k5r a b = p5r a b / (a ^ 2 + b ^ 2) ^ 5 := rfl
  have e2 : k5i a b = -p5i a b / (a ^ 2 + b ^ 2) ^ 5 := rfl
  have e3 := p5_sq a b
  rw [e1, e2]
  constructor
  · have h : K * (r * p5r a b + j * p5i a b) = 3 / 2 * S * (a ^ 2 + b ^ 2) ^ 5 := by
      linear_combination (p5r a b / 2) * hr + (p5i a b / 2) * hj + (3 / 2 * S) * e3
    have h2 : K * (r * (p5r a b / (a ^ 2 + b ^ 2) ^ 5) - j * (-p5i a b / (a ^ 2 + b ^ 2) ^ 5)) = K * (r * p5r a b + j * p5i a b) / (a ^ 2 + b ^ 2) ^ 5 := by ring
    rw [h2, h, mul_div_assoc, div_self hN5, mul_one]
  · have h : K * (r * -p5i a b + j * p5r a b) = 3 / 2 * U * (a ^ 2 + b ^ 2) ^ 5 := by
      linear_combination (-p5i a b / 2) * hr + (p5r a b / 2) * hj + (3 / 2 * U) * e3
    have h2 : K * (r * (-p5i a b / (a ^ 2 + b ^ 2) ^ 5) + j * (p5r a b / (a ^ 2 + b ^ 2) ^ 5)) = K * (r * -p5i a b + j * p5r a b) / (a ^ 2 + b ^ 2) ^ 5 := by ring
    rw [h2, h, mul_div_assoc, div_self hN5, mul_one]

variable {k}

/-- **the adjoint identity** -/
theorem Q_adj {x y : Vec} {a b q a' b' q' f2 f3 f0 : ℝ} (hx : k.IsX x a b q a' b' q') (hy : k.Rows y f2 f3 f0) :
    k.Q x y = 3 / 2 * (2 * q * f0 + k.m * a * f2 + k.n * b * f3) := by
  have hpi5 : k.pi ^ 5 ≠ 0 := pow_ne_zero 5 k.pi_ne
  have hg5 : k.g ^ 5 ≠ 0 := pow_ne_zero 5 k.g_ne
  obtain ⟨s2, s2'⟩ := k5_inv k.N2_ne hx.r02 hx.j02
  obtain ⟨s3, s3'⟩ := k5_inv k.N3_ne hx.r03 hx.j03
  have t1 : k.K * (x.e01 * y.e01 / k.pi ^ 5) = -6 * (q + q') * y.e01 := by
    have h : k.K * (x.e01 * y.e01 / k.pi ^ 5) = k.K * x.e01 * y.e01 / k.pi ^ 5 := by ring
    have hp := k.pi_ne
    rw [h, hx.e01]; field_simp
  have t4 : k.K * (k.m * k.n / k.g ^ 5 * (x.e23 * y.e23)) =
      3 / 2 * (k.m * k.n * ((k.W2 - k.W3) * (b - a) + (k.x2 - k.x3) * (b' - a')) * y.e23) := by
    have h : k.K * (k.m * k.n / k.g ^ 5 * (x.e23 * y.e23)) = 2 * k.K * x.e23 * (k.m * k.n * y.e23) / (2 * k.g ^ 5) := by field_simp
    have hg := k.g_ne
    rw [h, hx.e23]; field_simp
  -- the two sums over the pairs with the bodies 0, 1
  have E1 : k.m * k.u * a + k.n * k.v * b = -(2 * k.t0 / k.E) * (k.dZ x + k.T * q) := by
    linear_combination a * k.mu_rr + b * k.nv_rr + k.rr * hx.dz - (k.dZ x + k.T * q) * k.rr_t0
  have E2 : k.m * k.u * a' + k.n * k.v * b' = -(2 * k.t0 / k.E) * (k.dW x + k.T * q') := by
    linear_combination a' * k.mu_ss + b' * k.nv_ss + k.ss * hx.dw - (k.dW x + k.T * q') * k.ss_t0
  unfold Q
  rw [k.AC_eq]
  linear_combination t1 + 2 * k.m * (y.r02 * s2 - y.j02 * s2') + 2 * k.n * (y.r03 * s3 - y.j03 * s3') + t4 -
    3 * q * hy.w0 - 3 * q' * hy.z0 - 3 / 2 * k.m * a * hy.w2 - 3 / 2 * k.n * b * hy.w3 - 3 / 2 * k.m * a' * hy.z2 - 3 / 2 * k.n * b' * hy.z3 -
    3 * k.dW y * E1 - 3 * k.dZ y * E2

variable (k)

/-! ### combinations of the five vectors -/

noncomputable def comb (c1 c2 c3 c4 c5 : ℝ) : Vec where
  e01 := c1 * k.Xe.e01 + c2 * k.Xw.e01 + c3 * k.Xa.e01 + c4 * k.F2.e01 + c5 * k.F3.e01
  r02 := c1 * k.Xe.r02 + c2 * k.Xw.r02 + c3 * k.Xa.r02 + c4 * k.F2.r02 + c5 * k.F3.r02
  j02 := c1 * k.Xe.j02 + c2 * k.Xw.j02 + c3 * k.Xa.j02 + c4 * k.F2.j02 + c5 * k.F3.j02
  r03 := c1 * k.Xe.r03 + c2 * k.Xw.r03 + c3 * k.Xa.r03 + c4 * k.F2.r03 + c5 * k.F3.r03
  j03 := c1 * k.Xe.j03 + c2 * k.Xw.j03 + c3 * k.Xa.j03 + c4 * k.F2.j03 + c5 * k.F3.j03
  e23 := c1 * k.Xe.e23 + c2 * k.Xw.e23 + c3 * k.Xa.e23 + c4 * k.F2.e23 + c5 * k.F3.e23
  eps := c1 * k.Xe.eps + c2 * k.Xw.eps + c3 * k.Xa.eps + c4 * k.F2.eps + c5 * k.F3.eps
  om := c1 * k.Xe.om + c2 * k.Xw.om + c3 * k.Xa.om + c4 * k.F2.om + c5 * k.F3.om
  al := c1 * k.Xe.al + c2 * k.Xw.al + c3 * k.Xa.al + c4 * k.F2.al + c5 * k.F3.al

theorem dZ_comb (c1 c2 c3 c4 c5 : ℝ) : k.dZ (k.comb c1 c2 c3 c4 c5) = c1 * k.dZ k.Xe + c2 * k.dZ k.Xw + c3 * k.dZ k.Xa + c4 * k.dZ k.F2 + c5 * k.dZ k.F3 := by
  simp only [dZ, comb]; ring
theorem dW_comb (c1 c2 c3 c4 c5 : ℝ) : k.dW (k.comb c1 c2 c3 c4 c5) = c1 * k.dW k.Xe + c2 * k.dW k.Xw + c3 * k.dW k.Xa + c4 * k.dW k.F2 + c5 * k.dW k.F3 := by
  simp only [dW, comb]; ring

theorem Q_comb (c1 c2 c3 c4 c5 : ℝ) (y : Vec) :
    k.Q (k.comb c1 c2 c3 c4 c5) y = c1 * k.Q k.Xe y + c2 * k.Q k.Xw y + c3 * k.Q k.Xa y + c4 * k.Q k.F2 y + c5 * k.Q k.F3 y := by
  unfold Q
  rw [k.AC_eq, k.AC_eq, k.AC_eq, k.AC_eq, k.AC_eq, k.AC_eq, dZ_comb, dW_comb]
  simp only [comb]; ring

theorem rows_comb (c1 c2 c3 c4 c5 : ℝ) :
    k.Rows (k.comb c1 c2 c3 c4 c5) (2 * (k.x2 - k.W2) * c4) (2 * (k.x3 - k.W3) * c5)
      (k.m * k.x2 * (k.x2 - k.W2) * c4 + k.n * k.x3 * (k.x3 - k.W3) * c5) := by
  have h1 := k.rows_Xe
  have h2 := k.rows_Xw
  have h3 := k.rows_Xa
  have h4 := k.rows_F2
  have h5 := k.rows_F3
  constructor
  · rw [dZ_comb]; simp only [comb]
    linear_combination c1 * h1.z2 + c2 * h2.z2 + c3 * h3.z2 + c4 * h4.z2 + c5 * h5.z2
  · rw [dZ_comb]; simp only [comb]
    linear_combination c1 * h1.z3 + c2 * h2.z3 + c3 * h3.z3 + c4 * h4.z3 + c5 * h5.z3
  · rw [dZ_comb]; simp only [comb]
    linear_combination c1 * h1.z0 + c2 * h2.z0 + c3 * h3.z0 + c4 * h4.z0 + c5 * h5.z0
  · rw [dW_comb]; simp only [comb]
    linear_combination c1 * h1.w2 + c2 * h2.w2 + c3 * h3.w2 + c4 * h4.w2 + c5 * h5.w2
  · rw [dW_comb]; simp only [comb]
    linear_combination c1 * h1.w3 + c2 * h2.w3 + c3 * h3.w3 + c4 * h4.w3 + c5 * h5.w3
  · rw [dW_comb]; simp only [comb]
    linear_combination c1 * h1.w0 + c2 * h2.w0 + c3 * h3.w0 + c4 * h4.w0 + c5 * h5.w0

/-- the values of the two linear functions on the five vectors -/
theorem dZ_vals : k.dZ k.Xe = -k.T ∧ k.dZ k.Xw = k.X2 * k.B3 ∧ k.dZ k.Xa = 1 ∧ k.dZ k.F2 = 0 ∧ k.dZ k.F3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [dZ, Xe, Xw, Xa, F2, F3] <;> ring
theorem dW_vals : k.dW k.Xe = -k.T ∧ k.dW k.Xw = k.Y2 * k.B3 ∧ k.dW k.Xa = 1 ∧ k.dW k.F2 = 0 ∧ k.dW k.F3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [dW, Xe, Xw, Xa, F2, F3] <;> ring
theorem e23_vals : k.Xe.e23 = k.t3 ∧ k.Xw.e23 = 0 ∧ k.Xa.e23 = 0 ∧ k.F2.e23 = 0 ∧ k.F3.e23 = 0 := ⟨rfl, rfl, rfl, rfl, rfl⟩

variable {k}

/-- a vector with rows is determined by `e23`, `dZ`, `dW` and the forcing `f2, f3` -/
theorem rows_unique {x y : Vec} {f2 f3 f0 g0 : ℝ} (hx : k.Rows x f2 f3 f0) (hy : k.Rows y f2 f3 g0) (h23 : x.e23 = y.e23)
    (hZ : k.dZ x = k.dZ y) (hW : k.dW x = k.dW y) (hd3 : k.x3 - k.W3 ≠ 0) :
    x.e01 = y.e01 ∧ x.r02 = y.r02 ∧ x.j02 = y.j02 ∧ x.r03 = y.r03 ∧ x.j03 = y.j03 := by
  have hd2 := k.d2_ne
  have a1 := hx.z2
  have a2 := hx.z3
  have a3 := hx.z0
  have a4 := hx.w2
  have a5 := hx.w3
  rw [h23, hZ] at a1 a2
  rw [hZ] at a3
  rw [h23, hW] at a4 a5
  have b1 : (k.x2 - k.W2) * (x.r02 - y.r02) = 0 := by linear_combination (a1 - hy.z2 - a4 + hy.w2) / 2
  have b2 : (k.x3 - k.W3) * (x.r03 - y.r03) = 0 := by linear_combination (a2 - hy.z3 - a5 + hy.w3) / 2
  have c1 : x.r02 = y.r02 := sub_eq_zero.mp ((mul_eq_zero.mp b1).resolve_left hd2)
  have c2 : x.r03 = y.r03 := sub_eq_zero.mp ((mul_eq_zero.mp b2).resolve_left hd3)
  have c3 : x.j02 = y.j02 := by rw [c1] at a1; linear_combination (a1 - hy.z2) / 2
  have c4 : x.j03 = y.j03 := by rw [c2] at a2; linear_combination (a2 - hy.z3) / 2
  refine ⟨?_, c1, c3, c2, c4⟩
  rw [c1, c2, c3, c4] at a3
  linear_combination (a3 - hy.z0) / 2

theorem Q_congr {x y : Vec} (h1 : x.e01 = y.e01) (h2 : x.r02 = y.r02) (h3 : x.j02 = y.j02) (h4 : x.r03 = y.r03) (h5 : x.j03 = y.j03)
    (h6 : x.e23 = y.e23) (hZ : k.dZ x = k.dZ y) (hW : k.dW x = k.dW y) (z : Vec) : k.Q x z = k.Q y z := by
  unfold Q
  rw [k.AC_eq, k.AC_eq, h1, h2, h3, h4, h5, h6, hZ, hW]

variable (k)

/-- `X3 /= Y3` -/
theorem d3_ne : k.x3 - k.W3 ≠ 0 := k.swap.d2_ne

theorem Bne_of_D3 (h : k.D3 ≠ 0) : k.B3 ≠ 0 := by
  intro h3
  have h2 : k.B2 = 0 := by
    have h1 := k.XB
    rw [h3, mul_zero] at h1
    have hX3 : k.X3 ≠ 0 := by
      intro h; have h4 := k.r3z; rw [h, mul_zero] at h4
      exact mul_ne_zero (mul_ne_zero k.hm.ne' k.t3_ne) k.x23_ne h4
    exact (mul_eq_zero.mp h1.symm).resolve_left hX3
  apply h
  have hz : ∀ x : Vec, k.Q k.Xw x = 0 := by
    intro x
    unfold Q
    rw [k.AC_eq, (k.dZ_vals).2.1, (k.dW_vals).2.1]
    simp only [Xw, h2, h3]; ring
  unfold D3
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.empty_val', Matrix.cons_val_fin_one]
  rw [hz, hz, hz]; ring

/-! ### Cramer -/

theorem det4 (a11 a12 a13 a14 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44 : ℝ) :
    Matrix.det !![a11, a12, a13, a14; a21, a22, a23, a24; a31, a32, a33, a34; a41, a42, a43, a44] =
      -(a41 * (a12 * (a23 * a34 - a24 * a33) - a13 * (a22 * a34 - a24 * a32) + a14 * (a22 * a33 - a23 * a32))) +
      a42 * (a11 * (a23 * a34 - a24 * a33) - a13 * (a21 * a34 - a24 * a31) + a14 * (a21 * a33 - a23 * a31)) -
      a43 * (a11 * (a22 * a34 - a24 * a32) - a12 * (a21 * a34 - a24 * a31) + a14 * (a21 * a32 - a22 * a31)) +
      a44 * (a11 * (a22 * a33 - a23 * a32) - a12 * (a21 * a33 - a23 * a31) + a13 * (a21 * a32 - a22 * a31)) := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, Matrix.submatrix]
  ring

theorem det3 (a11 a12 a13 a21 a22 a23 a31 a32 a33 : ℝ) :
    Matrix.det !![a11, a12, a13; a21, a22, a23; a31, a32, a33] =
      a11 * (a22 * a33 - a23 * a32) - a12 * (a21 * a33 - a23 * a31) + a13 * (a21 * a32 - a22 * a31) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.empty_val', Matrix.cons_val_fin_one]
  ring

/-- expansion of the bordered determinants along a relation of the rows -/
theorem cram {a11 a12 a13 a21 a22 a23 a31 a32 a33 b1 b2 b3 d1 d2 d3 e1 e2 e3 s t c1 c2 c3 c4 c5 v : ℝ}
    (h1 : c1 * a11 + c2 * a21 + c3 * a31 + c4 * d1 + c5 * e1 = 0) (h2 : c1 * a12 + c2 * a22 + c3 * a32 + c4 * d2 + c5 * e2 = 0)
    (h3 : c1 * a13 + c2 * a23 + c3 * a33 + c4 * d3 + c5 * e3 = 0) (hv : c1 * b1 + c2 * b2 + c3 * b3 + c4 * s + c5 * t = v) :
    c4 * Matrix.det !![a11, a12, a13, b1; a21, a22, a23, b2; a31, a32, a33, b3; d1, d2, d3, s] +
      c5 * Matrix.det !![a11, a12, a13, b1; a21, a22, a23, b2; a31, a32, a33, b3; e1, e2, e3, t] =
      Matrix.det !![a11, a12, a13; a21, a22, a23; a31, a32, a33] * v := by
  rw [det4, det4, det3]
  linear_combination -(a12 * (a23 * b3 - b2 * a33) - a13 * (a22 * b3 - b2 * a32) + b1 * (a22 * a33 - a23 * a32)) * h1 +
    (a11 * (a23 * b3 - b2 * a33) - a13 * (a21 * b3 - b2 * a31) + b1 * (a21 * a33 - a23 * a31)) * h2 -
    (a11 * (a22 * b3 - b2 * a32) - a12 * (a21 * b3 - b2 * a31) + b1 * (a21 * a32 - a22 * a31)) * h3 +
    (a11 * (a22 * a33 - a23 * a32) - a12 * (a21 * a33 - a23 * a31) + a13 * (a21 * a32 - a22 * a31)) * hv

theorem cram0 {a11 a12 a13 a21 a22 a23 a31 a32 a33 c1 c2 c3 : ℝ}
    (h1 : c1 * a11 + c2 * a21 + c3 * a31 = 0) (h2 : c1 * a12 + c2 * a22 + c3 * a32 = 0) (h3 : c1 * a13 + c2 * a23 + c3 * a33 = 0)
    (hd : Matrix.det !![a11, a12, a13; a21, a22, a23; a31, a32, a33] ≠ 0) : c1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
  rw [det3] at hd
  refine ⟨?_, ?_, ?_⟩
  · apply (mul_eq_zero.mp (?_ : (a11 * (a22 * a33 - a23 * a32) - a12 * (a21 * a33 - a23 * a31) + a13 * (a21 * a32 - a22 * a31)) * c1 = 0)).resolve_left hd
    linear_combination (a22 * a33 - a23 * a32) * h1 - (a21 * a33 - a23 * a31) * h2 + (a21 * a32 - a22 * a31) * h3
  · apply (mul_eq_zero.mp (?_ : (a11 * (a22 * a33 - a23 * a32) - a12 * (a21 * a33 - a23 * a31) + a13 * (a21 * a32 - a22 * a31)) * c2 = 0)).resolve_left hd
    linear_combination -(a12 * a33 - a13 * a32) * h1 + (a11 * a33 - a13 * a31) * h2 - (a11 * a32 - a12 * a31) * h3
  · apply (mul_eq_zero.mp (?_ : (a11 * (a22 * a33 - a23 * a32) - a12 * (a21 * a33 - a23 * a31) + a13 * (a21 * a32 - a22 * a31)) * c3 = 0)).resolve_left hd
    linear_combination (a12 * a23 - a13 * a22) * h1 - (a11 * a23 - a13 * a21) * h2 + (a11 * a22 - a12 * a21) * h3

theorem N_symm (x y : Vec) : k.N x y = k.N y x := by
  unfold N
  rw [det4, det4, k.Q_symm k.Xw k.Xe, k.Q_symm k.Xa k.Xe, k.Q_symm k.Xa k.Xw, k.Q_symm y k.Xe, k.Q_symm y k.Xw, k.Q_symm y k.Xa,
    k.Q_symm x k.Xe, k.Q_symm x k.Xw, k.Q_symm x k.Xa, k.Q_symm x y]
  ring

variable {k}

/-- a vector `X(v)` with rows is a combination of the five vectors, as far as the form is concerned -/
theorem exists_comb {x : Vec} {f2 f3 f0 : ℝ} (hB3 : k.B3 ≠ 0) (hr : k.Rows x f2 f3 f0) :
    ∃ c1 c2 c3 : ℝ, k.dZ x = -k.T * c1 + k.X2 * k.B3 * c2 + c3 ∧ k.dW x = -k.T * c1 + k.Y2 * k.B3 * c2 + c3 ∧ x.e23 = c1 * k.t3 ∧
      let y := k.comb c1 c2 c3 (f2 / (2 * (k.x2 - k.W2))) (f3 / (2 * (k.x3 - k.W3)))
      (∀ z, k.Q x z = k.Q y z) ∧ x.e01 = y.e01 ∧ x.r02 = y.r02 ∧ x.j02 = y.j02 ∧ x.r03 = y.r03 ∧ x.j03 = y.j03 := by
  have ht3 := k.t3_ne
  have hd2 := k.d2_ne
  have hd3 := k.d3_ne
  have hXY : k.X2 - k.Y2 ≠ 0 := by have : k.X2 - k.Y2 = k.x2 - k.W2 := by unfold X2 Y2; ring
                                   rw [this]; exact hd2
  obtain ⟨c1, h1⟩ : ∃ c, x.e23 = c * k.t3 := ⟨x.e23 / k.t3, by field_simp⟩
  obtain ⟨c2, h2⟩ : ∃ c, k.dZ x - k.dW x = (k.X2 - k.Y2) * k.B3 * c := ⟨(k.dZ x - k.dW x) / ((k.X2 - k.Y2) * k.B3), by field_simp⟩
  obtain ⟨c3, h3⟩ : ∃ c, c = k.dZ x + k.T * c1 - k.X2 * k.B3 * c2 := ⟨_, rfl⟩
  obtain ⟨z1, z2, z3, z4, z5⟩ := k.dZ_vals
  obtain ⟨w1, w2, w3, w4, w5⟩ := k.dW_vals
  have eZ : k.dZ x = -k.T * c1 + k.X2 * k.B3 * c2 + c3 := by linear_combination -h3
  have eW : k.dW x = -k.T * c1 + k.Y2 * k.B3 * c2 + c3 := by linear_combination -h3 - h2
  refine ⟨c1, c2, c3, eZ, eW, h1, ?_⟩
  intro y
  have yZ : k.dZ x = k.dZ y := by rw [eZ, k.dZ_comb, z1, z2, z3, z4, z5]; ring
  have yW : k.dW x = k.dW y := by rw [eW, k.dW_comb, w1, w2, w3, w4, w5]; ring
  have y23 : x.e23 = y.e23 := by
    rw [h1]; change _ = c1 * k.t3 + c2 * 0 + c3 * 0 + _ * 0 + _ * 0; ring
  have hy := k.rows_comb c1 c2 c3 (f2 / (2 * (k.x2 - k.W2))) (f3 / (2 * (k.x3 - k.W3)))
  have g2 : 2 * (k.x2 - k.W2) * (f2 / (2 * (k.x2 - k.W2))) = f2 := by field_simp
  have g3 : 2 * (k.x3 - k.W3) * (f3 / (2 * (k.x3 - k.W3))) = f3 := by field_simp
  rw [g2, g3] at hy
  obtain ⟨u1, u2, u3, u4, u5⟩ := rows_unique hr hy y23 yZ yW hd3
  exact ⟨fun z => Q_congr u1 u2 u3 u4 u5 y23 yZ yW z, u1, u2, u3, u4, u5⟩

/-- **Cramer's rule for the form of the forcings.** `x = X(v)` has rows with the forcing `(f2, f3, f0)`. -/
theorem main_identity {x : Vec} {a b q a' b' q' f2 f3 f0 : ℝ} (hB3 : k.B3 ≠ 0) (hx : k.IsX x a b q a' b' q') (hr : k.Rows x f2 f3 f0) (g2 g3 : ℝ) :
    k.D3 * (3 * (k.m * (k.x2 - k.W2) * g2 * (a + k.x2 * q) + k.n * (k.x3 - k.W3) * g3 * (b + k.x3 * q))) =
      f2 / (2 * (k.x2 - k.W2)) * g2 * k.N k.F2 k.F2 + (f2 / (2 * (k.x2 - k.W2)) * g3 + f3 / (2 * (k.x3 - k.W3)) * g2) * k.N k.F2 k.F3 +
        f3 / (2 * (k.x3 - k.W3)) * g3 * k.N k.F3 k.F3 := by
  obtain ⟨c1, c2, c3, -, -, -, hQ, -⟩ := exists_comb hB3 hr
  set c4 := f2 / (2 * (k.x2 - k.W2))
  set c5 := f3 / (2 * (k.x3 - k.W3))
  have q1 := Q_adj hx k.rows_Xe
  have q2 := Q_adj hx k.rows_Xw
  have q3 := Q_adj hx k.rows_Xa
  have q4 := Q_adj hx k.rows_F2
  have q5 := Q_adj hx k.rows_F3
  rw [hQ, k.Q_comb] at q1 q2 q3 q4 q5
  have r1 := cram (v := 3 * (k.m * (k.x2 - k.W2) * (a + k.x2 * q))) (by rw [q1]; ring) (by rw [q2]; ring) (by rw [q3]; ring) (by rw [q4]; ring)
  have r2 := cram (v := 3 * (k.n * (k.x3 - k.W3) * (b + k.x3 * q))) (by rw [q1]; ring) (by rw [q2]; ring) (by rw [q3]; ring) (by rw [q5]; ring)
  change c4 * k.N k.F2 k.F2 + c5 * k.N k.F2 k.F3 = k.D3 * _ at r1
  change c4 * k.N k.F3 k.F2 + c5 * k.N k.F3 k.F3 = k.D3 * _ at r2
  rw [k.N_symm k.F3 k.F2] at r2
  linear_combination -g2 * r1 - g3 * r2

/-- **no forcing**: `D3 /= 0` leaves only the scaling. -/
theorem homog {x : Vec} {a b q a' b' q' f0 : ℝ} (hD : k.D3 ≠ 0) (hx : k.IsX x a b q a' b' q') (hr : k.Rows x 0 0 f0) :
    q' = -q ∧ a = -k.x2 * q ∧ b = -k.x3 * q ∧ a' = k.W2 * q ∧ b' = k.W3 * q := by
  have hB3 := k.Bne_of_D3 hD
  obtain ⟨c1, c2, c3, -, -, -, hQ, u1, u2, u3, u4, u5⟩ := exists_comb hB3 hr
  have q1 := Q_adj hx k.rows_Xe
  have q2 := Q_adj hx k.rows_Xw
  have q3 := Q_adj hx k.rows_Xa
  rw [hQ, k.Q_comb] at q1 q2 q3
  simp only [zero_div, zero_mul, add_zero, mul_zero] at q1 q2 q3 u1 u2 u3 u4 u5
  obtain ⟨d1, d2, d3⟩ := cram0 q1 q2 q3 hD
  simp only [comb, d1, d2, d3, zero_mul, add_zero] at u1 u2 u3 u4 u5
  have hpi := k.pi_ne
  have k1 := hx.e01
  have k2 := hx.r02
  have k3 := hx.j02
  have k4 := hx.r03
  have k5 := hx.j03
  rw [u1, mul_zero] at k1
  rw [u2, mul_zero] at k2
  rw [u3, mul_zero] at k3
  rw [u4, mul_zero] at k4
  rw [u5, mul_zero] at k5
  have hq : q' = -q := by
    have h1 : k.pi ^ 5 * (q + q') = 0 := by linear_combination (-1 / 6) * k1.symm
    have h2 := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 5 hpi)
    linarith
  have two : ∀ {a b S U : ℝ}, a ^ 2 + b ^ 2 ≠ 0 → 0 = 3 * (p5r a b * S - p5i a b * U) → 0 = 3 * (p5r a b * U + p5i a b * S) → S = 0 ∧ U = 0 := by
    intro a b S U hN h1 h2
    have hN5 : (a ^ 2 + b ^ 2) ^ 5 ≠ 0 := pow_ne_zero 5 hN
    have e3 := p5_sq a b
    constructor
    · apply (mul_eq_zero.mp (?_ : (a ^ 2 + b ^ 2) ^ 5 * S = 0)).resolve_left hN5
      linear_combination -(p5r a b / 3) * h1 - (p5i a b / 3) * h2 - S * e3
    · apply (mul_eq_zero.mp (?_ : (a ^ 2 + b ^ 2) ^ 5 * U = 0)).resolve_left hN5
      linear_combination (p5i a b / 3) * h1 - (p5r a b / 3) * h2 - U * e3
  obtain ⟨s1, s2⟩ := two k.N2_ne k2 k3
  obtain ⟨s3, s4⟩ := two k.N3_ne k4 k5
  rw [hq] at s1 s2 s3 s4
  have ha : a = -k.x2 * q := by
    have h1 : (k.x2 - k.W2) * (a + k.x2 * q) = 0 := by linear_combination s1 + k.x2 * s2
    have h2 := (mul_eq_zero.mp h1).resolve_left k.d2_ne
    linarith
  have hb : b = -k.x3 * q := by
    have h1 : (k.x3 - k.W3) * (b + k.x3 * q) = 0 := by linear_combination s3 + k.x3 * s4
    have h2 := (mul_eq_zero.mp h1).resolve_left k.d3_ne
    linarith
  exact ⟨hq, ha, hb, by rw [ha] at s2; linarith, by rw [hb] at s4; linarith⟩

end KD

end KS

#print axioms KS.KD.main_identity
#print axioms KS.KD.homog
