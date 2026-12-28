import PartA2

set_option autoImplicit false

/-! # PartA3 (INPUT 32, part A): from the four-body core (units `m 0 = 1`, `lam = 1`) to the reduced system

`Core`: gaps `a b c` of `A` and `a' b' c'` of `B` seen from bodies 0 and 1 (`a = A1-A0`, `b = A2-A1`, `c = A3-A1`), inverse
distances `e x y z v w` of the pairs 01, 12, 13, 23, 02, 03, their inverse cubes `E X Y Z V W`, barycentric weights
`α0 α2 α3` of body 1, mass ratios `μ1 μ2 μ3`, and the six Dziobek equations.  `Core.red`: steps 0 to 7 of the hand proof. -/

namespace P32A

/-- Cauchy-Schwarz for `sqrt (g g')`: the triangle inequality of step 0. -/
theorem tri {a b a' b' e x v : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a') (hb' : 0 < b') (he : 0 < e) (hx : 0 < x)
    (hv : 0 < v) (h1 : a*a' = e^2) (h2 : b*b' = x^2) (h3 : (a+b)*(a'+b') = v^2) : e + x ≤ v := by
  have h4 : (2*(e*x))^2 ≤ (a*b' + b*a')^2 := by
    have : (e*x)^2 = (a*b')*(b*a') := by rw [mul_pow, ← h1, ← h2]; ring
    nlinarith [sq_nonneg (a*b' - b*a')]
  have h5 : 2*(e*x) ≤ a*b' + b*a' := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h4
  have h6 : (e+x)^2 ≤ v^2 := by nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) hv.le two_ne_zero).mp h6

/-- The four-body core in units `m 0 = 1`, `lam = 1`. -/
structure Core (e x y z v w E X Y Z V W a b c a' b' c' α0 α2 α3 μ1 μ2 μ3 T : ℝ) : Prop where
  e0 : 0 < e
  x0 : 0 < x
  y0 : 0 < y
  z0 : 0 < z
  v0 : 0 < v
  w0 : 0 < w
  hE : E*e^3 = 1
  hX : X*x^3 = 1
  hY : Y*y^3 = 1
  hZ : Z*z^3 = 1
  hV : V*v^3 = 1
  hW : W*w^3 = 1
  a0 : 0 < a
  b0 : 0 < b
  bc : b < c
  a0' : 0 < a'
  b0' : 0 < b'
  bc' : b' < c'
  g01 : a*a' = e^2
  g12 : b*b' = x^2
  g13 : c*c' = y^2
  g23 : (c-b)*(c'-b') = z^2
  g02 : (a+b)*(a'+b') = v^2
  g03 : (a+c)*(a'+c') = w^2
  al0 : 0 < α0
  al2 : 0 < α2
  al3 : 0 < α3
  als : α0 + α2 + α3 = 1
  bar : α0*a = α2*b + α3*c
  bar' : α0*a' = α2*b' + α3*c'
  m1 : 0 < μ1
  m2 : 0 < μ2
  m3 : 0 < μ3
  T0 : 0 < T
  d01 : μ1*(E-1) = α0*T
  d12 : μ1*μ2*(X-1) = α2*T
  d13 : μ1*μ3*(Y-1) = α3*T
  d02 : μ2*(1+V) = α0*α2*T
  d03 : μ3*(1-W) = α0*α3*T
  d23 : μ2*μ3*(1+Z) = α2*α3*T

section
variable {e x y z v w E X Y Z V W a b c a' b' c' α0 α2 α3 μ1 μ2 μ3 T : ℝ}

theorem inv_pos_of {d D : ℝ} (hd : 0 < d) (h : D*d^3 = 1) : 0 < D := by
  by_contra hc
  push Not at hc
  have : D*d^3 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (pow_pos hd 3).le
  linarith

/-- larger distance, smaller inverse cube -/
theorem inv_lt_of {d D d1 D1 : ℝ} (hd : 0 < d) (h : D*d^3 = 1) (h1 : D1*d1^3 = 1) (hlt : d < d1) : D1 < D := by
  have hd1 : 0 < d1 := hd.trans hlt
  have hD1 := inv_pos_of hd1 h1
  have h3 : d^3 < d1^3 := pow_lt_pow_left₀ hlt hd.le (by norm_num)
  have h4 : D1*d^3 < D*d^3 := by
    rw [h, ← h1]
    exact mul_lt_mul_of_pos_left h3 hD1
  exact lt_of_mul_lt_mul_right h4 (pow_pos hd 3).le

theorem lt_of_inv_lt {d D d1 D1 : ℝ} (hd1 : 0 < d1) (h : D*d^3 = 1) (h1 : D1*d1^3 = 1) (hlt : D1 < D) : d < d1 := by
  by_contra hc
  push Not at hc
  rcases hc.lt_or_eq with h3 | h3
  · exact absurd (inv_lt_of hd1 h1 h h3) (not_lt.mpr hlt.le)
  · subst h3
    have : D = D1 := mul_right_cancel₀ (pow_pos hd1 3).ne' (h.trans h1.symm)
    linarith

namespace Core
variable (h : Core e x y z v w E X Y Z V W a b c a' b' c' α0 α2 α3 μ1 μ2 μ3 T)
include h

theorem c0 : 0 < c := h.b0.trans h.bc
theorem c0' : 0 < c' := h.b0'.trans h.bc'

theorem tri_v : e + x ≤ v := tri h.a0 h.b0 h.a0' h.b0' h.e0 h.x0 h.v0 h.g01 h.g12 h.g02
theorem tri_w : e + y ≤ w := tri h.a0 h.c0 h.a0' h.c0' h.e0 h.y0 h.w0 h.g01 h.g13 h.g03
theorem tri_y : x + z ≤ y := by
  refine tri h.b0 (sub_pos.mpr h.bc) h.b0' (sub_pos.mpr h.bc') h.x0 h.z0 h.y0 h.g12 h.g23 ?_
  rw [← h.g13]; ring

theorem E1 : 1 < E := by
  have := pos_of_mul_pos_right (a := μ1) (b := E - 1) (by rw [h.d01]; exact mul_pos h.al0 h.T0) h.m1.le
  linarith
theorem X1 : 1 < X := by
  have := pos_of_mul_pos_right (a := μ1*μ2) (b := X - 1) (by rw [h.d12]; exact mul_pos h.al2 h.T0) (mul_pos h.m1 h.m2).le
  linarith
theorem Y1 : 1 < Y := by
  have := pos_of_mul_pos_right (a := μ1*μ3) (b := Y - 1) (by rw [h.d13]; exact mul_pos h.al3 h.T0) (mul_pos h.m1 h.m3).le
  linarith
theorem V0 : 0 < V := inv_pos_of h.v0 h.hV
theorem Z0 : 0 < Z := inv_pos_of h.z0 h.hZ
theorem W0 : 0 < W := inv_pos_of h.w0 h.hW

/-- `zeta = (E-1)/(X-1) = (1-W)/(1+Z)` is `α0 μ2/α2`. -/
theorem zeta_X : E - 1 = α0*μ2/α2*(X-1) := by
  have h2 := h.al2.ne'
  have h1 : μ1*(α2*(E-1)) = μ1*(α0*μ2*(X-1)) := by
    linear_combination α2*h.d01 - α0*h.d12
  have h3 := mul_left_cancel₀ h.m1.ne' h1
  field_simp
  linarith
theorem zeta_Z : 1 - W = α0*μ2/α2*(1+Z) := by
  have h2 := h.al2.ne'
  have h1 : μ3*(α2*(1-W)) = μ3*(α0*μ2*(1+Z)) := by
    linear_combination α2*h.d03 - α0*h.d23
  have h3 := mul_left_cancel₀ h.m3.ne' h1
  field_simp
  linarith
/-- `eta = (E-1)/(Y-1) = (1+V)/(1+Z)` is `α0 μ3/α3`. -/
theorem eta_Y : E - 1 = α0*μ3/α3*(Y-1) := by
  have h2 := h.al3.ne'
  have h1 : μ1*(α3*(E-1)) = μ1*(α0*μ3*(Y-1)) := by
    linear_combination α3*h.d01 - α0*h.d13
  have h3 := mul_left_cancel₀ h.m1.ne' h1
  field_simp
  linarith
theorem eta_Z : 1 + V = α0*μ3/α3*(1+Z) := by
  have h2 := h.al3.ne'
  have h1 : μ2*(α3*(1+V)) = μ2*(α0*μ3*(1+Z)) := by
    linear_combination α3*h.d02 - α0*h.d23
  have h3 := mul_left_cancel₀ h.m2.ne' h1
  field_simp
  linarith
/-- the mass ratio `m1/m0`, both forms -/
theorem mass1_X : μ1*α0*(X-1) = 1 + V := by
  have h1 : μ2*(μ1*α0*(X-1)) = μ2*(1+V) := by linear_combination α0*h.d12 - h.d02
  exact mul_left_cancel₀ h.m2.ne' h1
theorem mass1_Y : μ1*α0*(Y-1) = 1 - W := by
  have h1 : μ3*(μ1*α0*(Y-1)) = μ3*(1-W) := by linear_combination α0*h.d13 - h.d03
  exact mul_left_cancel₀ h.m3.ne' h1

theorem zeta0 : 0 < α0*μ2/α2 := div_pos (mul_pos h.al0 h.m2) h.al2
theorem eta0 : 0 < α0*μ3/α3 := div_pos (mul_pos h.al0 h.m3) h.al3

/-- the three products of Dziobek -/
theorem prod12 : (E-1)*(1+Z) = (1+V)*(Y-1) := by rw [h.eta_Y, h.eta_Z]; ring
theorem prod13 : (E-1)*(1+Z) = (1-W)*(X-1) := by rw [h.zeta_X, h.zeta_Z]; ring

/-- step 1: `E < Y`. -/
theorem EY : E < Y := by
  have hzy : z < y := by have := h.tri_y; have := h.x0; linarith
  have hev : e < v := by have := h.tri_v; have := h.x0; linarith
  have hYZ : Y < Z := inv_lt_of h.z0 h.hZ h.hY hzy
  have hVE : V < E := inv_lt_of h.e0 h.hE h.hV hev
  have hY1 := h.Y1
  have hE1 := h.E1
  have h1 : (1+V)*(Y-1) < (1+E)*(Y-1) := mul_lt_mul_of_pos_right (by linarith) (by linarith)
  have h2 : (E-1)*(1+Y) < (E-1)*(1+Z) := mul_lt_mul_of_pos_left (by linarith) (by linarith)
  have h3 := h.prod12
  nlinarith
theorem YX : Y < X := inv_lt_of h.x0 h.hX h.hY (by have := h.tri_y; have := h.z0; linarith)
theorem xy : x < y := by have := h.tri_y; have := h.z0; linarith
theorem ye : y < e := lt_of_inv_lt h.e0 h.hY h.hE h.EY
theorem e1 : e < 1 := by
  refine lt_of_inv_lt (D1 := 1) one_pos h.hE (by norm_num) h.E1

theorem eta1 : α0*μ3/α3 < 1 := by
  have h1 := h.eta_Y
  have hY1 := h.Y1
  have hEY := h.EY
  by_contra hc
  push Not at hc
  have : 1*(Y-1) ≤ α0*μ3/α3*(Y-1) := mul_le_mul_of_nonneg_right hc (by linarith)
  linarith
theorem zeta_eta : α0*μ2/α2 ≤ α0*μ3/α3 := by
  have h1 := h.eta_Y
  have h2 := h.zeta_X
  have hY1 := h.Y1
  have hYX := h.YX
  have h0 := h.zeta0
  by_contra hc
  push Not at hc
  have h3 : α0*μ3/α3*(Y-1) < α0*μ2/α2*(Y-1) := mul_lt_mul_of_pos_right hc (by linarith)
  have h4 : α0*μ2/α2*(Y-1) ≤ α0*μ2/α2*(X-1) := mul_le_mul_of_nonneg_left (by linarith) h0.le
  linarith

/-- step 7, lower: `x (1-α0) ≤ α0 e`. -/
theorem al_lower : (1-α0)*x ≤ α0*e := by
  have h0 : 0 < 1 - α0 := by have := h.als; have := h.al2; have := h.al3; linarith
  have e0 : 1 - α0 = α2 + α3 := by linarith [h.als]
  have h1 : (1-α0)*b ≤ α0*a := by
    rw [h.bar, e0]; have := mul_lt_mul_of_pos_left h.bc h.al3; linarith
  have h2 : (1-α0)*b' ≤ α0*a' := by
    rw [h.bar', e0]; have := mul_lt_mul_of_pos_left h.bc' h.al3; linarith
  have h3 : ((1-α0)*x)^2 ≤ (α0*e)^2 := by
    calc ((1-α0)*x)^2 = ((1-α0)*b)*((1-α0)*b') := by rw [mul_pow, ← h.g12]; ring
      _ ≤ (α0*a)*(α0*a') := mul_le_mul h1 h2 (mul_pos h0 h.b0').le (mul_pos h.al0 h.a0).le
      _ = (α0*e)^2 := by rw [mul_pow, ← h.g01]; ring
  exact (pow_le_pow_iff_left₀ (mul_pos h0 h.x0).le (mul_pos h.al0 h.e0).le two_ne_zero).mp h3
/-- step 10: `α0 e ≤ (1-α0) y`. -/
theorem al_upper : α0*e ≤ (1-α0)*y := by
  have h0 : 0 < 1 - α0 := by have := h.als; have := h.al2; have := h.al3; linarith
  have e0 : 1 - α0 = α2 + α3 := by linarith [h.als]
  have h1 : α0*a ≤ (1-α0)*c := by
    rw [h.bar, e0]; have := mul_lt_mul_of_pos_left h.bc h.al2; linarith
  have h2 : α0*a' ≤ (1-α0)*c' := by
    rw [h.bar', e0]; have := mul_lt_mul_of_pos_left h.bc' h.al2; linarith
  have h3 : (α0*e)^2 ≤ ((1-α0)*y)^2 := by
    calc (α0*e)^2 = (α0*a)*(α0*a') := by rw [mul_pow, ← h.g01]; ring
      _ ≤ ((1-α0)*c)*((1-α0)*c') := mul_le_mul h1 h2 (mul_pos h.al0 h.a0').le (mul_pos h0 h.c0).le
      _ = ((1-α0)*y)^2 := by rw [mul_pow, ← h.g13]; ring
  exact (pow_le_pow_iff_left₀ (mul_pos h.al0 h.e0).le (mul_pos h0 h.y0).le two_ne_zero).mp h3

theorem al2b : α2*b ≤ α0*a := by rw [h.bar]; have := mul_pos h.al3 h.c0; linarith
theorem al2b' : α2*b' ≤ α0*a' := by rw [h.bar']; have := mul_pos h.al3 h.c0'; linarith
theorem al3c : α3*c ≤ α0*a := by rw [h.bar]; have := mul_pos h.al2 h.b0; linarith
theorem al3c' : α3*c' ≤ α0*a' := by rw [h.bar']; have := mul_pos h.al2 h.b0'; linarith
theorem al2x : α2*x ≤ α0*e := by
  have h3 : (α2*x)^2 ≤ (α0*e)^2 := by
    calc (α2*x)^2 = (α2*b)*(α2*b') := by rw [mul_pow, ← h.g12]; ring
      _ ≤ (α0*a)*(α0*a') := mul_le_mul h.al2b h.al2b' (mul_pos h.al2 h.b0').le (mul_pos h.al0 h.a0).le
      _ = (α0*e)^2 := by rw [mul_pow, ← h.g01]; ring
  exact (pow_le_pow_iff_left₀ (mul_pos h.al2 h.x0).le (mul_pos h.al0 h.e0).le two_ne_zero).mp h3
theorem al3y : α3*y ≤ α0*e := by
  have h3 : (α3*y)^2 ≤ (α0*e)^2 := by
    calc (α3*y)^2 = (α3*c)*(α3*c') := by rw [mul_pow, ← h.g13]; ring
      _ ≤ (α0*a)*(α0*a') := mul_le_mul h.al3c h.al3c' (mul_pos h.al3 h.c0').le (mul_pos h.al0 h.a0).le
      _ = (α0*e)^2 := by rw [mul_pow, ← h.g01]; ring
  exact (pow_le_pow_iff_left₀ (mul_pos h.al3 h.y0).le (mul_pos h.al0 h.e0).le two_ne_zero).mp h3

/-- step 3: body 1 lies to the right of the centre of mass. -/
theorem N1_ge : (1-α0*μ3/α3)*a ≤ a - μ2*b - μ3*c := by
  have h2 := h.al2.ne'
  have h3 := h.al3.ne'
  have h0 := h.al0
  have e2 : α0*(μ2*b) = α0*μ2/α2*(α2*b) := by field_simp
  have e3 : α0*(μ3*c) = α0*μ3/α3*(α3*c) := by field_simp
  have h4 : α0*μ2/α2*(α2*b) ≤ α0*μ3/α3*(α2*b) := mul_le_mul_of_nonneg_right h.zeta_eta (mul_pos h.al2 h.b0).le
  have h5 : α0*(μ2*b+μ3*c) ≤ α0*(α0*μ3/α3*a) := by
    calc α0*(μ2*b+μ3*c) = α0*μ2/α2*(α2*b) + α0*μ3/α3*(α3*c) := by rw [← e2, ← e3]; ring
      _ ≤ α0*μ3/α3*(α2*b) + α0*μ3/α3*(α3*c) := by linarith
      _ = α0*μ3/α3*(α0*a) := by rw [h.bar]; ring
      _ = α0*(α0*μ3/α3*a) := by ring
  have h6 := le_of_mul_le_mul_left h5 h0
  linarith
theorem N1_pos : 0 < a - μ2*b - μ3*c :=
  lt_of_lt_of_le (mul_pos (sub_pos.mpr h.eta1) h.a0) h.N1_ge

end Core
end

end P32A
