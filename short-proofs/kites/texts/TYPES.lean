import KD
import TY4

set_option autoImplicit false

/-!
# TYPES.lean: `KD.types`
Under HoldC a symmetric kite has principal cube roots, body 2 of type A, body 3 of type B, `Ph01 < 1`.
The case `T > 0` goes to `T < 0` by `T, b, x, W -> -T, -b, -W, -x`.
-/

namespace KS

theorem body_ne {a b u T x W P : ℝ} (hT : T ≠ 0) (c1 : a ^ 3 - 3 * a * b ^ 2 = 1 + u) (c2 : 3 * a ^ 2 * b - b ^ 3 = u * T)
    (d1 : (a ^ 2 - b ^ 2) * (x * W - 1) + 2 * a * b * (x + W) = -4 * P ^ 2) (d2 : 2 * a * b * (x * W - 1) - (a ^ 2 - b ^ 2) * (x + W) = 0) :
    0 < 4 * P ^ 2 := by
  by_contra h1
  push Not at h1
  have h2 : 4 * P ^ 2 = 0 := le_antisymm h1 (by positivity)
  have e1 : (a ^ 2 - b ^ 2) * (x * W - 1) + 2 * a * b * (x + W) = 0 := by linarith
  have e3 : ((a ^ 2 + b ^ 2) ^ 2) * ((1 + x ^ 2) * (1 + W ^ 2)) = 0 := by
    linear_combination ((a ^ 2 - b ^ 2) * (x * W - 1) + 2 * a * b * (x + W)) * e1 + (2 * a * b * (x * W - 1) - (a ^ 2 - b ^ 2) * (x + W)) * d2
  have e4 : 0 < (1 + x ^ 2) * (1 + W ^ 2) := by positivity
  have e5 : (a ^ 2 + b ^ 2) ^ 2 = 0 := (mul_eq_zero.mp e3).resolve_right e4.ne'
  have e6 : a ^ 2 + b ^ 2 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp e5
  have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  rw [ha, hb] at c1 c2
  have e9 : u = -1 := by linarith
  rw [e9] at c2
  exact hT (by linarith)

theorem KD.x3_pos (k : KD) (hx : k.x3 < k.x2) : 0 < k.x3 := by
  nlinarith [k.kz3, mul_pos k.hm (sub_pos.mpr hx)]

/-- the kite with `T < 0` in the frame -/
theorem KD.prn (k : KD) (hx : k.x3 < k.x2) (hT : k.T < 0) :
    Pr k.m k.n k.pi k.g (-k.T) k.u k.v k.a2 (-k.b2) k.a3 (-k.b3) k.x2 k.x3 k.W2 k.W3 where
  hm := k.hm
  hn := k.hn
  ht := by linarith
  hu := k.hu
  hv := k.hv
  ht0 := k.ht0
  ht3 := k.ht3
  c2r := by linear_combination k.c2r
  c2i := by linear_combination -k.c2i
  c3r := by linear_combination k.c3r
  c3i := by linear_combination -k.c3i
  htt := by linear_combination k.ht
  d2r := by linear_combination -k.d2r
  d2i := by linear_combination k.d2i
  d3r := by linear_combination -k.d3r
  d3i := by linear_combination k.d3i
  d23 := by linear_combination -k.d23
  f2z := by linear_combination k.f2z
  f2w := by linear_combination k.f2w
  f3z := by linear_combination k.f3z
  f3w := by linear_combination k.f3w
  hx := hx
  hx3 := k.x3_pos hx
  hH := k.hH

/-- the kite with `T > 0` in the frame, `x` and `W` exchanged -/
theorem KD.prp (k : KD) (hx : k.x3 < k.x2) (hT : 0 < k.T) :
    Pr k.m k.n k.pi k.g k.T k.u k.v k.a2 k.b2 k.a3 k.b3 (-k.W2) (-k.W3) (-k.x2) (-k.x3) := by
  have hK := body_ne hT.ne' k.c2r k.c2i k.d2r k.d2i
  have hL : 0 < k.x2 - k.x3 := sub_pos.mpr hx
  have hW : 0 < k.W3 - k.W2 := by
    have h1 : 0 < k.g ^ 2 * ((k.x2 - k.x3) * (k.W3 - k.W2)) := by
      have : k.g ^ 2 * ((k.x2 - k.x3) * (k.W3 - k.W2)) = 4 * k.pi ^ 2 := by linear_combination -k.d23
      rw [this]; exact hK
    have h2 : 0 < (k.x2 - k.x3) * (k.W3 - k.W2) := by
      by_contra h3
      push Not at h3
      nlinarith [mul_nonneg (sq_nonneg k.g) (neg_nonneg.mpr h3)]
    exact pos_l h2 hL
  have hX3 : 0 < k.x3 + k.T := by linarith [k.x3_pos hx]
  have hY3 : k.W3 + k.T < 0 := by
    have h1 : (2 * k.v) ^ 2 * ((k.x3 + k.T) * (k.W3 + k.T)) = -((k.m * (k.g ^ 3 - 1)) ^ 2 * ((k.x2 - k.x3) * (k.W3 - k.W2))) := by
      linear_combination (2 * k.v * (k.W3 + k.T)) * k.f3z + (k.m * (k.g ^ 3 - 1) * (k.x2 - k.x3)) * k.f3w
    have h2 : 0 < (k.m * (k.g ^ 3 - 1)) ^ 2 * ((k.x2 - k.x3) * (k.W3 - k.W2)) := by
      have := mul_ne_zero k.hm.ne' k.ht3
      have := mul_pos hL hW
      positivity
    have h3 : 0 < (2 * k.v) ^ 2 := by have := k.hv; positivity
    exact neg_l (neg_l (by linarith) h3) hX3
  exact {
    hm := k.hm
    hn := k.hn
    ht := hT
    hu := k.hu
    hv := k.hv
    ht0 := k.ht0
    ht3 := k.ht3
    c2r := k.c2r
    c2i := k.c2i
    c3r := k.c3r
    c3i := k.c3i
    htt := k.ht
    d2r := by linear_combination -k.d2r
    d2i := by linear_combination -k.d2i
    d3r := by linear_combination -k.d3r
    d3i := by linear_combination -k.d3i
    d23 := by linear_combination -k.d23
    f2z := by linear_combination -k.f2w
    f2w := by linear_combination -k.f2z
    f3z := by linear_combination -k.f3w
    f3w := by linear_combination -k.f3z
    hx := by linarith
    hx3 := by linarith
    hH := k.hH }

/-- THE TYPES -/
theorem KD.types (k : KD) (hx : k.x3 < k.x2) :
    0 < k.a2 ∧ 0 < k.a3 ∧ k.u < 0 ∧ 0 < k.v ∧ k.T * k.b2 < 0 ∧ 0 < k.T * k.b3 ∧ 3 * (k.T * k.b3) < k.T ^ 2 * k.a3 ∧ k.pi < 1 := by
  rcases lt_or_gt_of_ne k.hT with hT | hT
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := (k.prn hx hT).main
    have hT' : 0 < -k.T := by linarith
    refine ⟨h1, h2, h3, h4, ?_, ?_, ?_, h8⟩
    · nlinarith [mul_neg_of_pos_of_neg hT' h5]
    · nlinarith [mul_pos hT' h6]
    · nlinarith [mul_lt_mul_of_pos_left h7 hT']
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := (k.prp hx hT).main
    refine ⟨h1, h2, h3, h4, ?_, ?_, ?_, h8⟩
    · exact mul_neg_of_pos_of_neg hT h5
    · exact mul_pos hT h6
    · nlinarith [mul_lt_mul_of_pos_left h7 hT]

end KS

#print axioms KS.KD.types
