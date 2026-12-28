import Mathlib

set_option autoImplicit false

/-!
# KD.lean: the kite data in the frame of the new chart

A symmetric core (two bodies of mass 1 at `Z0`, `conj Z0`, masses `m`, `n` on the axis), scaled: `Ph = M^(1/3) P`, `M = 2 + m + n`,
positions `z -> (z - Re Z0) / Im Z0`, `w -> (w - Re W0) / Im W0`, so `Z0 = W0 = i`, `Z1 = W1 = -i`, `Z2 = x2`, `Z3 = x3`, `W2`, `W3` real.
`Ph01 = pi`, `Ph23 = g` real, `Ph02 = a2 + i b2`, `Ph03 = a3 + i b3`, `K = 4 pi^2`. Dziobek: `Ph02^3 = 1 + u (1 + i T)`, `Ph03^3 = 1 + v (1 + i T)`,
`Ph01^3 = 1 + t0`, `Ph23^3 = 1 + t3`, `t0 t3 = u v (1 + T^2)`.
This structure is the interface between the full proof's definitions (files B1 to BSw), the exclusion of the other branches (files TY0 to TYPES2) and the boxes.
-/

namespace KS

structure KD where
  m : ℝ
  n : ℝ
  pi : ℝ
  g : ℝ
  T : ℝ
  u : ℝ
  v : ℝ
  a2 : ℝ
  b2 : ℝ
  a3 : ℝ
  b3 : ℝ
  x2 : ℝ
  x3 : ℝ
  W2 : ℝ
  W3 : ℝ
  hm : 0 < m
  hn : 0 < n
  hT : T ≠ 0
  hu : u ≠ 0
  hv : v ≠ 0
  ht0 : pi ^ 3 - 1 ≠ 0
  ht3 : g ^ 3 - 1 ≠ 0
  /-- `Ph02^3 = 1 + u (1 + i T)` -/
  c2r : a2 ^ 3 - 3 * a2 * b2 ^ 2 = 1 + u
  c2i : 3 * a2 ^ 2 * b2 - b2 ^ 3 = u * T
  c3r : a3 ^ 3 - 3 * a3 * b3 ^ 2 = 1 + v
  c3i : 3 * a3 ^ 2 * b3 - b3 ^ 3 = v * T
  /-- `t0 t3 = u v (1 + T^2)` -/
  ht : (pi ^ 3 - 1) * (g ^ 3 - 1) = u * v * (1 + T ^ 2)
  /-- `Ph02^2 (i - x2) (i - W2) = -4 pi^2` -/
  d2r : (a2 ^ 2 - b2 ^ 2) * (x2 * W2 - 1) + 2 * a2 * b2 * (x2 + W2) = -4 * pi ^ 2
  d2i : 2 * a2 * b2 * (x2 * W2 - 1) - (a2 ^ 2 - b2 ^ 2) * (x2 + W2) = 0
  d3r : (a3 ^ 2 - b3 ^ 2) * (x3 * W3 - 1) + 2 * a3 * b3 * (x3 + W3) = -4 * pi ^ 2
  d3i : 2 * a3 * b3 * (x3 * W3 - 1) - (a3 ^ 2 - b3 ^ 2) * (x3 + W3) = 0
  d23 : g ^ 2 * ((x2 - x3) * (W2 - W3)) = -4 * pi ^ 2
  /-- the force rows of the bodies 2 and 3 -/
  f2z : 2 * u * (x2 + T) + n * (g ^ 3 - 1) * (x2 - x3) = 0
  f2w : 2 * u * (W2 + T) + n * (g ^ 3 - 1) * (W2 - W3) = 0
  f3z : 2 * v * (x3 + T) - m * (g ^ 3 - 1) * (x2 - x3) = 0
  f3w : 2 * v * (W3 + T) - m * (g ^ 3 - 1) * (W2 - W3) = 0
  /-- the bodies 2 and 3 on the positive side of the centre of mass: `M Z2`, `M Z3` -/
  kz2 : 0 < 2 * x2 + n * (x2 - x3)
  kz3 : 0 < 2 * x3 - m * (x2 - x3)
  /-- HoldC: `sum m m Ph > sum m m` -/
  hH : 1 + 2 * m + 2 * n + m * n < pi + 2 * m * a2 + 2 * n * a3 + m * n * g

/-- exchange of the bodies 2 and 3 -/
def KD.swap (k : KD) : KD where
  m := k.n
  n := k.m
  pi := k.pi
  g := k.g
  T := k.T
  u := k.v
  v := k.u
  a2 := k.a3
  b2 := k.b3
  a3 := k.a2
  b3 := k.b2
  x2 := k.x3
  x3 := k.x2
  W2 := k.W3
  W3 := k.W2
  hm := k.hn
  hn := k.hm
  hT := k.hT
  hu := k.hv
  hv := k.hu
  ht0 := k.ht0
  ht3 := k.ht3
  c2r := k.c3r
  c2i := k.c3i
  c3r := k.c2r
  c3i := k.c2i
  ht := by have := k.ht; linarith
  d2r := k.d3r
  d2i := k.d3i
  d3r := k.d2r
  d3i := k.d2i
  d23 := by have := k.d23; linarith
  f2z := by have := k.f3z; linarith
  f2w := by have := k.f3w; linarith
  f3z := by have := k.f2z; linarith
  f3w := by have := k.f2w; linarith
  kz2 := by have := k.kz3; linarith
  kz3 := by have := k.kz2; linarith
  hH := by have := k.hH; linarith

theorem KD.x_ne (k : KD) : k.x2 ≠ k.x3 := by
  intro h
  have h1 := k.d23
  rw [h, sub_self, zero_mul, mul_zero] at h1
  have h2 : k.pi = 0 := by
    have : k.pi ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  -- pi = 0 : then both distances of body 2 force P02 = 0 or x2, W2 = +-i, excluded by the real equations
  have h3 := k.d2r
  have h4 := k.d2i
  rw [h2] at h3
  have h5 : ((k.a2 ^ 2 - k.b2 ^ 2) ^ 2 + (2 * k.a2 * k.b2) ^ 2) * ((k.x2 * k.W2 - 1) ^ 2 + (k.x2 + k.W2) ^ 2) = 0 := by
    have e1 : (k.a2 ^ 2 - k.b2 ^ 2) * (k.x2 * k.W2 - 1) + 2 * k.a2 * k.b2 * (k.x2 + k.W2) = 0 := by linarith
    nlinarith [e1, h4]
  rcases mul_eq_zero.mp h5 with h6 | h6
  · have h7 : k.a2 ^ 2 + k.b2 ^ 2 = 0 := by nlinarith [sq_nonneg (k.a2 ^ 2 + k.b2 ^ 2)]
    have h8 : k.a2 = 0 := by nlinarith [sq_nonneg k.a2, sq_nonneg k.b2]
    have h9 : k.b2 = 0 := by nlinarith [sq_nonneg k.a2, sq_nonneg k.b2]
    have h10 := k.c2r
    have h11 := k.c2i
    rw [h8, h9] at h10 h11
    have h12 : k.u = -1 := by linarith
    rw [h12] at h11
    exact k.hT (by linarith)
  · nlinarith [sq_nonneg (k.x2 * k.W2 - 1), sq_nonneg (k.x2 + k.W2), sq_nonneg (k.x2 - k.W2), sq_nonneg (k.x2 * k.W2 + 1)]

end KS
