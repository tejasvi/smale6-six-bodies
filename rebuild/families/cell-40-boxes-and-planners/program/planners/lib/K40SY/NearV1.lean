import K40SY.TubG3

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-!
# `K40SY.NearV1` (k40Leaf1, 2026-12-24): the root of a quartic that is nearest to one of four approximate roots

`c4 (w - a) (w - b1) (w - b2) (w - b3) = E0 + E1 d + E2 d^2 + E3 d^3` with `d = w - a` if `w` is a root and the four numbers are approximate roots (small `E`). If `a` is the nearest of the four to `w`, then `|d|` is at most
about `|E0| / (|c4| s1 s2 s3)`, `s_k` = distances of `a` to the others. No radius, no isolation of the root is needed before.
* **`near0`**: the first bound `2 R / (c m1 m2 m3)`, `m_k = s_k / 2`; **`near1`**: a better bound from an old one; `prodE`: the identity.
-/

namespace K40SY

/-- the product of the four distances against the quartic -/
theorem prodE {c4 c3 c2 c1 c0 w a b1 b2 b3 : ℂ} (hw : (((c4 * w + c3) * w + c2) * w + c1) * w + c0 = 0) :
    c4 * (w - a) * (w - b1) * (w - b2) * (w - b3) =
      -((((c4 * a + c3) * a + c2) * a + c1) * a + c0) + (c4 * ((a - b1) * (a - b2) * (a - b3)) - (4 * c4 * a ^ 3 + 3 * c3 * a ^ 2 + 2 * c2 * a + c1)) * (w - a) +
        (c4 * ((a - b1) * (a - b2) + (a - b1) * (a - b3) + (a - b2) * (a - b3)) - (6 * c4 * a ^ 2 + 3 * c3 * a + c2)) * (w - a) ^ 2 +
        (c4 * ((a - b1) + (a - b2) + (a - b3)) - (4 * c4 * a + c3)) * (w - a) ^ 3 := by
  linear_combination hw

/-- the distance to another approximate root, if `a` is the nearest -/
theorem half_le {w a b : ℂ} {s : ℝ} (hs : s ≤ ‖a - b‖) (hn : ‖w - a‖ ≤ ‖w - b‖) : s / 2 ≤ ‖w - b‖ := by
  have t : ‖a - b‖ ≤ ‖w - a‖ + ‖w - b‖ := by
    have := norm_sub_le (w - b) (w - a)
    rw [sub_sub_sub_cancel_left] at this
    linarith
  linarith

/-- **the first bound**: no radius is known before -/
theorem near0 {c R E1 E2 E3 D M1 M2 M3 m1 m2 m3 : ℝ} (hc : 0 < c) (h1 : 0 < m1) (h2 : 0 < m2) (h3 : 0 < m3) (hD : 0 ≤ D) (d1 : D ≤ M1) (d2 : D ≤ M2) (_d3 : D ≤ M3) (k1 : m1 ≤ M1) (k2 : m2 ≤ M2) (k3 : m3 ≤ M3)
    (e1 : 6 * E1 ≤ c * (m1 * m2 * m3)) (e2 : 6 * E2 ≤ c * (m2 * m3)) (e3 : 6 * E3 ≤ c * m3) (h : c * D * M1 * M2 * M3 ≤ R + E1 * D + E2 * D ^ 2 + E3 * D ^ 3) : D * (c * (m1 * m2 * m3)) ≤ 2 * R := by
  have p1 : 0 < M1 := h1.trans_le k1
  have p2 : 0 < M2 := h2.trans_le k2
  have p3 : 0 < M3 := h3.trans_le k3
  obtain ⟨P, hP⟩ : ∃ P, P = c * D * M1 * M2 * M3 := ⟨_, rfl⟩
  have q1 : 6 * (E1 * D) ≤ P := by
    have a := mul_le_mul_of_nonneg_right e1 hD
    have b : m1 * m2 * m3 ≤ M1 * M2 * M3 := mul_le_mul (mul_le_mul k1 k2 h2.le p1.le) k3 h3.le (by positivity)
    have b' := mul_le_mul_of_nonneg_left b (mul_nonneg hc.le hD)
    rw [hP]; nlinarith
  have q2 : 6 * (E2 * D ^ 2) ≤ P := by
    have a := mul_le_mul_of_nonneg_right e2 (sq_nonneg D)
    have b : D * (m2 * m3) ≤ M1 * (M2 * M3) := mul_le_mul d1 (mul_le_mul k2 k3 h3.le p2.le) (by positivity) p1.le
    have b' := mul_le_mul_of_nonneg_left b (mul_nonneg hc.le hD)
    rw [hP]; nlinarith
  have q3 : 6 * (E3 * D ^ 3) ≤ P := by
    have a := mul_le_mul_of_nonneg_right e3 (pow_nonneg hD 3)
    have b : D * (D * m3) ≤ M1 * (M2 * M3) := mul_le_mul d1 (mul_le_mul d2 k3 h3.le p2.le) (by positivity) p1.le
    have b' := mul_le_mul_of_nonneg_left b (mul_nonneg hc.le hD)
    rw [hP]; nlinarith
  have q : P ≤ 2 * R := by rw [← hP] at h; linarith
  have b : m1 * m2 * m3 ≤ M1 * M2 * M3 := mul_le_mul (mul_le_mul k1 k2 h2.le p1.le) k3 h3.le (by positivity)
  have b' := mul_le_mul_of_nonneg_left b (mul_nonneg hc.le hD)
  calc D * (c * (m1 * m2 * m3)) = c * D * (m1 * m2 * m3) := by ring
    _ ≤ c * D * (M1 * M2 * M3) := b'
    _ = P := by rw [hP]; ring
    _ ≤ 2 * R := q

/-- **a better bound from an old one** `x`, smaller than the distances `s_k` -/
theorem near1 {c R E1 E2 E3 D M1 M2 M3 s1 s2 s3 x : ℝ} (hc : 0 < c) (hD : 0 ≤ D) (hx : D ≤ x) (x1 : x < s1) (x2 : x < s2) (x3 : x < s3) (k1 : s1 - D ≤ M1) (k2 : s2 - D ≤ M2) (k3 : s3 - D ≤ M3)
    (n1 : 0 ≤ E1) (n2 : 0 ≤ E2) (n3 : 0 ≤ E3) (h : c * D * M1 * M2 * M3 ≤ R + E1 * D + E2 * D ^ 2 + E3 * D ^ 3) :
    D * (c * ((s1 - x) * (s2 - x) * (s3 - x))) ≤ R + E1 * x + E2 * x ^ 2 + E3 * x ^ 3 := by
  have y1 : 0 < s1 - x := by linarith
  have y2 : 0 < s2 - x := by linarith
  have y3 : 0 < s3 - x := by linarith
  have z1 : s1 - x ≤ M1 := by linarith
  have z2 : s2 - x ≤ M2 := by linarith
  have z3 : s3 - x ≤ M3 := by linarith
  have b : (s1 - x) * (s2 - x) * (s3 - x) ≤ M1 * M2 * M3 := mul_le_mul (mul_le_mul z1 z2 y2.le (y1.le.trans z1)) z3 y3.le (mul_nonneg (y1.le.trans z1) (y2.le.trans z2))
  have b' := mul_le_mul_of_nonneg_left b (mul_nonneg hc.le hD)
  have w1 := mul_le_mul_of_nonneg_left hx n1
  have w2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD hx 2) n2
  have w3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD hx 3) n3
  calc D * (c * ((s1 - x) * (s2 - x) * (s3 - x))) = c * D * ((s1 - x) * (s2 - x) * (s3 - x)) := by ring
    _ ≤ c * D * (M1 * M2 * M3) := b'
    _ = c * D * M1 * M2 * M3 := by ring
    _ ≤ _ := h
    _ ≤ _ := by linarith

end K40SY

#print axioms K40SY.prodE
#print axioms K40SY.near0
#print axioms K40SY.near1
