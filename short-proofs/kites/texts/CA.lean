import PEC
import RB

set_option autoImplicit false

/-!
# CA.lean: one body of a chart

`Ph0j = a + i b`, `t = b / (T a)`. `body_ok`: the stage `body` gives `w = a`, `u`, `i = Im Ph0j^-2 / T`, `J = Re Ph0j^-2 - T Im Ph0j^-2`.
`ij_vals`: at a kite `i_j = B_j - 2/K`, `J_j = c B_j^2 + E/K` with `c = nu^2 > 0`. `bodyE_ok`: the stage `bodyE` gives `Ph0j^-5 = R + i T L` and `et`.
-/

namespace KSL

open KS

theorem rroot3_of {a q : ℝ} (ha : 0 < a) (h : a ^ 3 * q = 1) : rroot 3 q = a := by
  have h1 : q = (a⁻¹) ^ 3 := by rw [inv_pow]; exact eq_inv_of_mul_eq_one_right h
  have h2 : (0 : ℝ) ≤ a⁻¹ := (inv_pos.mpr ha).le
  have h3 : q ^ (1 / 3 : ℝ) = a⁻¹ := by
    rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul h2]; norm_num
  have h4 : rroot 3 q = (q ^ (1 / 3 : ℝ))⁻¹ := by unfold rroot; simp
  rw [h4, h3, inv_inv]

/-- the numbers of the stage `body` for `Ph0j = a + i b` -/
structure PB (T a b u : ℝ) (o : SBody ℝ) : Prop where
  w : o.w = a
  u : o.u = u
  q : a ^ 3 * o.q = 1
  z : o.z * a ^ 2 = b ^ 2
  rr : o.rr * a = 1
  rr3 : o.rr ^ 3 = o.q
  D0 : 0 < o.D
  gD : o.iD * o.D = 1
  g : o.iD * (a ^ 2 + b ^ 2) = a ^ 2
  ea : o.e * a = o.iD
  eN : o.e * (a ^ 2 + b ^ 2) = a
  i : T * o.i * (a ^ 2 + b ^ 2) ^ 2 = -(2 * a * b)
  J : o.J * (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 - b ^ 2 + 2 * T * a * b

theorem body_ok {T a b u t : ℝ} {o : SBody ℝ} (ha : 0 < a) (hT : T ≠ 0) (ht : t * (T * a) = b) (cr : a ^ 3 - 3 * a * b ^ 2 = 1 + u) (ci : 3 * a ^ 2 * b - b ^ 3 = u * T)
    (e : Ebody (T * T) t o) : PB T a b u o := by
  have ha3 : a ^ 3 ≠ 0 := (pow_pos ha 3).ne'
  have ha2 : 0 < a ^ 2 := pow_pos ha 2
  have hN : 0 < a ^ 2 + b ^ 2 := by positivity
  have z : o.z * a ^ 2 = b ^ 2 := by rw [e.z, e.st, ← ht]; ring
  have h1 : 3 * a ^ 3 * t - a * b ^ 2 * t = u := by
    apply mul_left_cancel₀ hT
    linear_combination (3 * a ^ 2 - b ^ 2) * ht + ci
  have q : a ^ 3 * o.q = 1 := by rw [e.q]; linear_combination (-3 * a + a * t) * z + cr - h1
  have w : o.w = a := by rw [e.w]; exact rroot3_of ha q
  have rr : o.rr * a = 1 := by rw [e.rr, e.w2, w]; linear_combination q
  have rr3 : o.rr ^ 3 = o.q := by
    apply mul_right_cancel₀ ha3
    linear_combination ((o.rr * a) ^ 2 + o.rr * a + 1) * rr - q
  have hD : o.D * a ^ 2 = a ^ 2 + b ^ 2 := by rw [e.D]; linear_combination z
  have D0 : 0 < o.D := pos_l ha2 (by rw [mul_comm, hD]; exact hN)
  have gD : o.iD * o.D = 1 := by rw [e.iD]; exact inv_mul_cancel₀ D0.ne'
  have g : o.iD * (a ^ 2 + b ^ 2) = a ^ 2 := by linear_combination a ^ 2 * gD - o.iD * hD
  have ea : o.e * a = o.iD := by rw [e.e]; linear_combination o.iD * rr
  have eN : o.e * (a ^ 2 + b ^ 2) = a := by
    apply mul_right_cancel₀ ha.ne'
    linear_combination (a ^ 2 + b ^ 2) * ea + g
  refine ⟨w, ?_, q, z, rr, rr3, D0, gD, g, ea, eN, ?_, ?_⟩
  · rw [e.u, e.w2, w]; linear_combination h1 - (a * t) * z
  · rw [e.i, e.ee]; linear_combination (-2 * T * t * (o.e * (a ^ 2 + b ^ 2) + a)) * eN - 2 * a * ht
  · rw [e.J, e.ee, e.La, e.st]
    linear_combination ((o.e * (a ^ 2 + b ^ 2) + a) * (1 + 2 * (T * T * t) - o.z)) * eN + (2 * T * a) * ht - z

/-! ### the numbers `i_j`, `J_j` at a kite -/

/-- the distance equations solved for `x + W` and `x W` -/
theorem xW_vals {a b x W K : ℝ} (h1 : (a ^ 2 - b ^ 2) * (x * W - 1) + 2 * a * b * (x + W) = -K) (h2 : 2 * a * b * (x * W - 1) - (a ^ 2 - b ^ 2) * (x + W) = 0) :
    (a ^ 2 + b ^ 2) ^ 2 * (x + W) = -(2 * K * a * b) ∧ (a ^ 2 + b ^ 2) ^ 2 * (x * W - 1) = -(K * (a ^ 2 - b ^ 2)) :=
  ⟨by linear_combination (2 * a * b) * h1 - (a ^ 2 - b ^ 2) * h2, by linear_combination (a ^ 2 - b ^ 2) * h1 + (2 * a * b) * h2⟩

theorem ij_one {T a b x W K E B i J : ℝ} (hK : K ≠ 0) (hT : T ≠ 0) (hN : a ^ 2 + b ^ 2 ≠ 0) (hE : E = 1 + T ^ 2)
    (h1 : (a ^ 2 - b ^ 2) * (x * W - 1) + 2 * a * b * (x + W) = -K) (h2 : 2 * a * b * (x * W - 1) - (a ^ 2 - b ^ 2) * (x + W) = 0)
    (hB : T * K * B = (x + T) + (W + T)) (hi : T * i * (a ^ 2 + b ^ 2) ^ 2 = -(2 * a * b)) (hJ : J * (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 - b ^ 2 + 2 * T * a * b) :
    i = B - 2 * K⁻¹ ∧ K * J = -((x + T) * (W + T)) + E := by
  obtain ⟨g1, g2⟩ := xW_vals h1 h2
  have hk : K * K⁻¹ = 1 := mul_inv_cancel₀ hK
  have hN2 : (a ^ 2 + b ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hN
  constructor
  · apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hT hK) hN2)
    linear_combination K * hi - (a ^ 2 + b ^ 2) ^ 2 * hB - g1 + (2 * T * (a ^ 2 + b ^ 2) ^ 2) * hk
  · apply mul_left_cancel₀ hN2
    rw [hE]
    linear_combination K * hJ + g2 + T * g1

/-- `i_j = B_j - 2/K`, `J_j = c B_j^2 + E/K` -/
theorem ij_vals {k : KD} {xi S : ℝ} (h : Fx k xi S) {i2 J2 i3 J3 : ℝ} (hi2 : k.T * i2 * (k.a2 ^ 2 + k.b2 ^ 2) ^ 2 = -(2 * k.a2 * k.b2))
    (hJ2 : J2 * (k.a2 ^ 2 + k.b2 ^ 2) ^ 2 = k.a2 ^ 2 - k.b2 ^ 2 + 2 * k.T * k.a2 * k.b2) (hi3 : k.T * i3 * (k.a3 ^ 2 + k.b3 ^ 2) ^ 2 = -(2 * k.a3 * k.b3))
    (hJ3 : J3 * (k.a3 ^ 2 + k.b3 ^ 2) ^ 2 = k.a3 ^ 2 - k.b3 ^ 2 + 2 * k.T * k.a3 * k.b3) :
    ∃ c : ℝ, 0 < c ∧ i2 = k.B2 - 2 * k.K⁻¹ ∧ i3 = k.B3 - 2 * k.K⁻¹ ∧ J2 = c * k.B2 ^ 2 + k.E * k.K⁻¹ ∧ J3 = c * k.B3 ^ 2 + k.E * k.K⁻¹ ∧ k.S22 = c * k.B2 ^ 2 := by
  have hK := h.K0.ne'
  have hk : k.K * k.K⁻¹ = 1 := mul_inv_cancel₀ hK
  have e2r : (k.a2 ^ 2 - k.b2 ^ 2) * (k.x2 * k.W2 - 1) + 2 * k.a2 * k.b2 * (k.x2 + k.W2) = -k.K := by have := k.d2r; unfold KD.K; linear_combination this
  have e3r : (k.a3 ^ 2 - k.b3 ^ 2) * (k.x3 * k.W3 - 1) + 2 * k.a3 * k.b3 * (k.x3 + k.W3) = -k.K := by have := k.d3r; unfold KD.K; linear_combination this
  obtain ⟨u2, v2⟩ := ij_one hK k.hT k.N2_ne rfl e2r k.d2i k.hB2 hi2 hJ2
  obtain ⟨u3, v3⟩ := ij_one hK k.hT k.N3_ne rfl e3r k.d3i k.hB3 hi3 hJ3
  have w2 : k.K * J2 = -(k.X2 * k.Y2) + k.E := v2
  have w3 : k.K * J3 = -(k.X3 * k.Y3) + k.E := v3
  rw [h.X2, h.Y2] at w2
  rw [h.X3, h.Y3] at w3
  refine ⟨xi * (xi - k.T * k.K) * k.K⁻¹, mul_pos (mul_pos h.xi0 (by linarith [h.et0])) (inv_pos.mpr h.K0), u2, u3, ?_, ?_, ?_⟩
  · linear_combination k.K⁻¹ * w2 - J2 * hk
  · linear_combination k.K⁻¹ * w3 - J3 * hk
  · linear_combination k.K⁻¹ * h.KS - k.S22 * hk

/-! ### `Ph0j^-5` -/

theorem k5_vals {T a b u t : ℝ} {x : SBody ℝ} {o : SBodyE ℝ} (ha : 0 < a) (ht : t * (T * a) = b) (h : PB T a b u x) (ex : Ebody (T * T) t x) (e : EbodyE x t o) :
    o.R = KD.k5r a b ∧ T * o.L = KD.k5i a b ∧ T ^ 2 * o.et = u * KD.k5r a b + 3 / 2 * x.i := by
  have hN : (a ^ 2 + b ^ 2) ≠ 0 := by positivity
  have hN5 : (a ^ 2 + b ^ 2) ^ 5 ≠ 0 := pow_ne_zero 5 hN
  have eN := h.eN
  have z := h.z
  have e5 : x.e ^ 5 * (a ^ 2 + b ^ 2) ^ 5 = a ^ 5 := by rw [← mul_pow, eN]
  have hR : o.R = KD.k5r a b := by
    unfold KD.k5r
    rw [eq_div_iff hN5, e.R, e.e5, e.zz, ex.ee]
    linear_combination (1 - 10 * x.z + 5 * x.z ^ 2) * e5 + (-10 * a ^ 3 + 5 * a * (x.z * a ^ 2 + b ^ 2)) * z
  have hL : T * o.L = KD.k5i a b := by
    unfold KD.k5i
    rw [eq_div_iff hN5, e.L, e.e5, e.zz, ex.ee]
    linear_combination -(T * t * (5 - 10 * x.z + x.z ^ 2)) * e5 - (a ^ 4 * (5 - 10 * x.z + x.z ^ 2)) * ht - b * (-10 * a ^ 2 + (x.z * a ^ 2 + b ^ 2)) * z
  refine ⟨hR, hL, ?_⟩
  -- with `g = iD = 1 / (1 + z)`: `e = g rr`, `u = t (3 - z) a^3`
  have hu : u = t * (3 - x.z) * a ^ 3 := by rw [← h.u, ex.u, ex.w2, h.w]; ring
  have he : x.e = x.rr * x.iD := ex.e
  have hg : x.iD * (1 + x.z) = 1 := by rw [← ex.D]; exact h.gD
  have hz : x.z = T ^ 2 * t ^ 2 := by rw [ex.z, ex.st]; ring
  have hra := h.rr
  have g3 : (x.iD * (1 + x.z)) ^ 3 = 1 := by rw [hg, one_pow]
  rw [← hR, e.R, e.et, e.e5, e.zz, ex.i, ex.ee, he, hu]
  have k1 : x.rr ^ 5 * a ^ 3 = x.rr ^ 2 := by linear_combination (x.rr ^ 2 * ((x.rr * a) ^ 2 + x.rr * a + 1)) * hra
  linear_combination (-8 * t * (x.rr ^ 2 * x.iD ^ 5) * (5 - 2 * x.z + x.z ^ 2)) * (-hz) -
    (t * (3 - x.z) * x.iD ^ 5 * (1 - 10 * x.z + 5 * x.z ^ 2)) * k1 - (3 * t * x.rr ^ 2 * x.iD ^ 2) * g3

end KSL

#print axioms KSL.body_ok
#print axioms KSL.ij_vals
#print axioms KSL.k5_vals
