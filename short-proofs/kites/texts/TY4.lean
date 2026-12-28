import TY3

set_option autoImplicit false

/-!
# TY4.lean: the remaining pairs and the theorem in the frame `T = -t < 0`
-/

namespace KS

namespace Pr

variable {m n pi g t u v a2 b2 a3 b3 x2 x3 W2 W3 : ℝ} (h : Pr m n pi g t u v a2 b2 a3 b3 x2 x3 W2 W3)
include h

/-- `m |u| X2 = n |v| |X3|` -/
theorem uv : m * u * (x2 - t) = -(n * v * (x3 - t)) := by
  have h1 : 2 * (m * u * (x2 - t) + n * v * (x3 - t)) = 0 := by linear_combination m * h.f2z + n * h.f3z
  linarith

theorem c_CmCm (ha2 : a2 < 0) (hb2 : b2 < 0) (hu : u < 0) (ha3 : a3 < 0) (hb3 : b3 < 0) (hv : v < 0) : False := by
  have hn := h.hn
  have hm := h.hm
  have hL := h.hL
  have ht := h.ht
  have s3 := h.s3n hu
  have s2 := h.s2n hv
  have ht0 : 0 < pi ^ 3 - 1 := by
    have : 0 < (pi ^ 3 - 1) * (x2 - x3) := by linarith
    exact pos_r this hL
  have hp := cube_gt ht0
  have hX3 : x3 - t < 0 := neg_l s3 ht0
  have hX2 : 0 < x2 - t := pos_l s2 ht0
  have hW3 : t < W3 := by
    by_contra h1
    push Not at h1
    nlinarith [h.XY3, mul_nonneg (neg_nonneg.mpr hX3.le) (sub_nonneg.mpr h1)]
  have hg : 1 < g := h.t3sign_p (mul_pos ht0 (mul_pos_of_neg_of_neg hu hv))
  have hpi : 1 ≤ pi ^ 2 := by nlinarith
  have hp3 : 1 - x3 * W3 ≤ 4 * pi ^ 2 := by nlinarith [mul_pos h.hx3 (lt_trans ht hW3)]
  rcases le_or_gt (1 - x2 * W2) (4 * pi ^ 2) with hp2 | hp2
  · exact h.c_H0 hpi hp2 hp3 (by nlinarith)
  · obtain ⟨_, h1, h2⟩ := h.B2.Cr ha2 hb2 hp2
    obtain ⟨_, _, h3, _⟩ := h.B3.Cm ha3 hb3 hv (h.B3.neg_type h.hx3 (by linarith)).2
    have hr := h.r1
    have hU : 0 < m * (-u) := mul_pos hm (by linarith)
    have hV : 0 < n * (-v) := mul_pos hn (by linarith)
    have h4 : 3 * (pi - 1) ≤ m * (-u) + n * (-v) := by
      have e1 : (pi - 1) * 3 ≤ (pi - 1) * (1 + pi + pi ^ 2) := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
      have e2 : 2 * ((pi - 1) * (1 + pi + pi ^ 2)) = (1 + t ^ 2) * (m * (-u) + n * (-v)) := by linear_combination hr
      have e3 : (1 + t ^ 2) * (m * (-u) + n * (-v)) ≤ 2 * (m * (-u) + n * (-v)) := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
      linarith
    have h5 : m * n * (g ^ 3 - 1) ≤ 2 * (m * (-u)) := by
      have e1 : (m * n * (g ^ 3 - 1)) * (x2 - x3) = 2 * (m * (-u)) * (x2 - t) := by linear_combination m * h.f2z
      have e2 : 2 * (m * (-u)) * (x2 - t) ≤ 2 * (m * (-u)) * (x2 - x3) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      rw [← e1] at e2
      exact le_of_mul_le_mul_right e2 hL
    have h6 : m * n * (g ^ 3 - 1) ≤ 2 * (n * (-v)) := by
      have e1 : (m * n * (g ^ 3 - 1)) * (x2 - x3) = 2 * (n * (-v)) * (t - x3) := by linear_combination -n * h.f3z
      have e2 : 2 * (n * (-v)) * (t - x3) ≤ 2 * (n * (-v)) * (x2 - x3) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      rw [← e1] at e2
      exact le_of_mul_le_mul_right e2 hL
    have h7 : 3 * (m * n * (g - 1)) ≤ m * n * (g ^ 3 - 1) := by
      have e1 : m * n * (g ^ 3 - 1) = m * n * (g - 1) * (1 + g + g ^ 2) := by ring
      rw [e1]
      have e2 : m * n * (g - 1) * 3 ≤ m * n * (g - 1) * (1 + g + g ^ 2) := mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg (mul_pos hm hn).le (by linarith))
      linarith
    nlinarith [h.hH, mul_pos hm (neg_pos.mpr ha2), mul_pos hn (neg_pos.mpr ha3), mul_pos hm (sub_pos.mpr h1), mul_nonneg hn.le (sub_nonneg.mpr h3)]

theorem c_BCp (ha2 : 0 < a2) (hu : 0 < u) (ha3 : a3 < 0) (hb3 : b3 < 0) (hv : 0 < v) (hc3 : 3 * a3 ^ 2 < b3 ^ 2) : False := by
  have hn := h.hn
  have hm := h.hm
  have hL := h.hL
  have ht := h.ht
  have hK := h.hK
  have hX2 := h.X2pos ha2
  have ht0 : pi ^ 3 - 1 < 0 := neg_r (h.s2p hv) hX2
  have hp := cube_lt ht0
  have hX3 : x3 - t < 0 := by
    by_contra h1
    push Not at h1
    nlinarith [h.s3p hu, mul_nonneg (neg_nonneg.mpr ht0.le) h1]
  have hg : g < 1 := h.t3sign_n (mul_neg_of_neg_of_pos ht0 (mul_pos hu hv))
  obtain ⟨_, _, _, hK4⟩ := h.B3.Cp ha3 hv hc3
  have hp1 : pi < -1 := by nlinarith
  have hW3 : 0 < W3 := by
    by_contra h1
    push Not at h1
    nlinarith [h.XY3, mul_pos (neg_pos.mpr hX3) (by linarith : 0 < t - W3)]
  have q1 := h.B3.P1 ha3 hb3 hv hc3 h.hx3 hW3
  have q2 := h.B2.P2 hu (by linarith)
  have hr := h.r1
  have huv := h.uv
  have hU := mul_pos hm hu
  have hV := mul_pos hn hv
  have h1 : (1 - pi) + 2 * n < 2 * m * (a2 - 1) := by
    nlinarith [h.hH, mul_pos hn (neg_pos.mpr ha3), mul_pos (mul_pos hm hn) (sub_pos.mpr hg)]
  -- `2 E (U + V) < K (1 - pi)`
  have h2 : 2 * ((1 + t ^ 2) * (m * u + n * v)) < 4 * pi ^ 2 * (1 - pi) := by
    have e1 : 2 * ((1 + t ^ 2) * (m * u + n * v)) = (1 - pi) * (4 * (1 + pi + pi ^ 2)) := by linear_combination 2 * hr
    rw [e1]
    nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - pi) (by linarith : 0 < -1 - pi)]
  have h3 : t * (4 * pi ^ 2) * ((1 - pi) + 2 * n) < 2 * m * (t * (4 * pi ^ 2 * (a2 - 1))) := by
    have := mul_lt_mul_of_pos_left h1 (mul_pos ht hK)
    linarith
  have h4 : 2 * m * (t * (4 * pi ^ 2 * (a2 - 1))) < 2 * m * (u * ((1 + t ^ 2) * x2 + 4 * pi ^ 2 * (x2 - t))) := mul_lt_mul_of_pos_left q2 (by linarith)
  have h5 : t * (2 * ((1 + t ^ 2) * (m * u + n * v))) < t * (4 * pi ^ 2 * (1 - pi)) := mul_lt_mul_of_pos_left h2 ht
  have h6 : m * u * (x2 - t) ≤ n * t := by
    rw [huv]
    have := mul_le_mul_of_nonneg_left q1 hn.le
    linarith
  have h7 : 2 * (4 * pi ^ 2) * (m * u * (x2 - t)) ≤ 2 * (4 * pi ^ 2) * (n * t) := mul_le_mul_of_nonneg_left h6 (by linarith)
  have h8 : 0 < (1 + t ^ 2) * (m * u * x2 - t * (m * u + n * v)) := by nlinarith
  have h9 := pos_l h8 (by positivity)
  have h10 : m * u * x2 < t * (m * u + n * v) := by
    have : m * u * x2 = m * u * t + n * v * (t - x3) := by linear_combination huv
    rw [this]
    nlinarith [mul_pos hV h.hx3]
  linarith

/-- (A, C-), first part: the energy in the numbers `U = m |u|`, `V = n |v|`, `y = E / (2 D)` -/
theorem ac1 (ha2 : 0 < a2) (hu : u < 0) (hv : v < 0) (hp : 1 < pi) (hX2 : 0 < x2 - t) (hg : 1 < g) :
    ∃ y : ℝ, 0 < y ∧ y * (2 * (1 + pi + pi ^ 2)) = 1 + t ^ 2 ∧
      2 * n * (1 - a3) < m * (-u) * (y - 1 / 3) + (2 / 3 + y) * (n * (-v)) := by
  have hn := h.hn
  have hm := h.hm
  have hL := h.hL
  have a6 := h.B2.A6 ha2 hu
  have hr := h.r1
  have hV : 0 < n * (-v) := mul_pos hn (by linarith)
  have hD : 0 < 1 + pi + pi ^ 2 := by positivity
  refine ⟨(1 + t ^ 2) / (2 * (1 + pi + pi ^ 2)), by positivity, by field_simp, ?_⟩
  have hy : (1 + t ^ 2) / (2 * (1 + pi + pi ^ 2)) * (2 * (1 + pi + pi ^ 2)) = 1 + t ^ 2 := by field_simp
  generalize (1 + t ^ 2) / (2 * (1 + pi + pi ^ 2)) = y at hy ⊢
  have h1 : pi - 1 = y * (m * (-u) + n * (-v)) := by
    have e1 : (1 + pi + pi ^ 2) * ((pi - 1) - y * (m * (-u) + n * (-v))) = 0 := by
      linear_combination (1 / 2) * hr - (1 / 2) * (m * (-u) + n * (-v)) * hy
    have := (mul_eq_zero.mp e1).resolve_left hD.ne'
    linarith
  have h2 : 3 * (m * n * (g - 1)) ≤ 2 * (n * (-v)) := by
    have e0 : m * n * (g ^ 3 - 1) ≤ 2 * (n * (-v)) := by
      have e1 : (m * n * (g ^ 3 - 1)) * (x2 - x3) = 2 * (n * (-v)) * (t - x3) := by linear_combination -n * h.f3z
      have e2 : 2 * (n * (-v)) * (t - x3) ≤ 2 * (n * (-v)) * (x2 - x3) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      rw [← e1] at e2
      exact le_of_mul_le_mul_right e2 hL
    have e1 : m * n * (g ^ 3 - 1) = m * n * (g - 1) * (1 + g + g ^ 2) := by ring
    have e2 : m * n * (g - 1) * 3 ≤ m * n * (g - 1) * (1 + g + g ^ 2) := mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg (mul_pos hm hn).le (by linarith))
    linarith
  have h3 : m * (-u) ≤ 6 * (m * (1 - a2)) := by
    have := mul_le_mul_of_nonneg_left a6 hm.le
    linarith
  have h5 := h.hH
  have h6 : m * (-u) * (y - 1 / 3) + (2 / 3 + y) * (n * (-v)) = y * (m * (-u) + n * (-v)) - m * (-u) / 3 + 2 * (n * (-v)) / 3 := by ring
  rw [h6, ← h1]
  linarith

end Pr

/-- (A, C-), the last inequality in the numbers `K`, `y`, `t`, `S` -/
theorem ac2 {K y t S : ℝ} (hK : 4 < K) (hKE : 3 / 4 * (1 + t ^ 2) < K) (ht1 : 1 < t) (hy0 : 0 < y) (hS : 0 < S) (s1 : S ≤ 8 / 5)
    (h10 : y * (K + 8) ≤ 2 * (1 + t ^ 2)) (h9 : 4 * t ^ 2 * (1 + 2 / 5 * S) < (K - t * S) * (y - 1 / 3) + 2 * t * S * (2 / 3 + y)) : False := by
  have ht : 0 < t := by linarith
  have htS := mul_pos ht hS
  have h11 : 2 * t ^ 2 - 2 + K / 3 + y * (8 - t * S) + t * S * (8 / 5 * t - 5 / 3) < 0 := by
    have : (K - t * S) * (y - 1 / 3) + 2 * t * S * (2 / 3 + y) = y * (K + 8) - 8 * y - K / 3 + t * S * y + 5 / 3 * (t * S) := by ring
    rw [this] at h9
    have e2 : 4 * t ^ 2 * (1 + 2 / 5 * S) = 4 * t ^ 2 + 8 / 5 * (t * S * t) := by ring
    rw [e2] at h9
    have e3 : t * S * (8 / 5 * t - 5 / 3) = 8 / 5 * (t * S * t) - 5 / 3 * (t * S) := by ring
    have e4 : y * (8 - t * S) = 8 * y - t * S * y := by ring
    rw [e3, e4]
    linarith
  rcases le_or_gt (t * S) 8 with h12 | h12
  · have e1 : 0 ≤ y * (8 - t * S) := mul_nonneg hy0.le (by linarith)
    have e2 : 0 ≤ t * S * (8 / 5 * (t - 1)) := mul_nonneg htS.le (by linarith)
    have e3 : t * S * (8 / 5 * t - 5 / 3) = t * S * (8 / 5 * (t - 1)) - t * S / 15 := by ring
    have e4 : t * S ≤ t * (8 / 5) := mul_le_mul_of_nonneg_left s1 ht.le
    rw [e3] at h11
    nlinarith
  · have e1 : 5 < t := by nlinarith
    have e2 : y ≤ 8 / 3 := by
      by_contra h13
      push Not at h13
      nlinarith [mul_pos (sub_pos.mpr h13) (by linarith : 0 < K + 8)]
    have e3 : 0 ≤ t * S * (8 / 5 * t - 5 / 3 - y) := mul_nonneg htS.le (by linarith)
    have e4 : y * (8 - t * S) + t * S * (8 / 5 * t - 5 / 3) = 8 * y + t * S * (8 / 5 * t - 5 / 3 - y) := by ring
    nlinarith

namespace Pr

variable {m n pi g t u v a2 b2 a3 b3 x2 x3 W2 W3 : ℝ} (h : Pr m n pi g t u v a2 b2 a3 b3 x2 x3 W2 W3)
include h

/-- (A, C-), second part: the ray and the size of `W3` -/
theorem ac3 (hu : u < 0) (hv : v < 0) (hX3 : x3 - t < 0) (hX2 : 0 < x2 - t) (hW3 : t < W3) (hW2 : W2 < -x2) {y : ℝ} (hy1 : 1 / 3 < y)
    (h4 : 2 * n * (1 - a3) < m * (-u) * (y - 1 / 3) + (2 / 3 + y) * (n * (-v))) :
    4 * t * ((a3 ^ 2 + b3 ^ 2) * (1 - a3)) < (-v) * ((4 * pi ^ 2 - t * (a3 ^ 2 + b3 ^ 2)) * (y - 1 / 3) + 2 * t * (a3 ^ 2 + b3 ^ 2) * (2 / 3 + y)) := by
  have hn := h.hn
  have hm := h.hm
  have ht := h.ht
  have hS := h.B3.S_pos
  have hU : 0 < m * (-u) := mul_pos hm (by linarith)
  have h5 : m * (-u) * (t - W2) = n * (-v) * (W3 - t) := by
    have e1 : (t - x3) * (m * (-u) * (t - W2) - n * (-v) * (W3 - t)) = 0 := by
      linear_combination m * u * h.ray - (W3 - t) * h.uv
    have := (mul_eq_zero.mp e1).resolve_left (by linarith : t - x3 ≠ 0)
    linarith
  have h6 : 2 * t * (m * (-u)) ≤ n * (-v) * (W3 - t) := by
    rw [← h5]
    have := mul_pos hU (by linarith : 0 < (t - W2) - 2 * t)
    linarith
  have h7 : 4 * t * (1 - a3) < (-v) * ((W3 - t) * (y - 1 / 3) + 2 * t * (2 / 3 + y)) := by
    have e1 := mul_le_mul_of_nonneg_right h6 (sub_pos.mpr hy1).le
    have e2 := mul_lt_mul_of_pos_left h4 (by linarith : 0 < 2 * t)
    have e3 : n * (4 * t * (1 - a3)) < n * ((-v) * ((W3 - t) * (y - 1 / 3) + 2 * t * (2 / 3 + y))) := by linarith
    exact lt_of_mul_lt_mul_left e3 hn.le
  have hWS := h.B3.WS
  have e1 := mul_lt_mul_of_pos_left h7 hS
  have e2 : (W3 * (a3 ^ 2 + b3 ^ 2) - t * (a3 ^ 2 + b3 ^ 2)) * (y - 1 / 3) ≤ (4 * pi ^ 2 - t * (a3 ^ 2 + b3 ^ 2)) * (y - 1 / 3) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have e3 := mul_le_mul_of_nonneg_left e2 (neg_pos.mpr hv).le
  generalize a3 ^ 2 + b3 ^ 2 = Sd at *
  linarith

theorem c_ACm (ha2 : 0 < a2) (hb2 : b2 < 0) (hu : u < 0) (ha3 : a3 < 0) (hb3 : b3 < 0) (hv : v < 0) : False := by
  have hn := h.hn
  have hm := h.hm
  have ht := h.ht
  have hX2 := h.X2pos ha2
  have ht0 : 0 < pi ^ 3 - 1 := pos_r (h.s2n hv) hX2
  have hp := cube_gt ht0
  have hX3 : x3 - t < 0 := neg_l (h.s3n hu) ht0
  have hW3 : t < W3 := by
    by_contra h1
    push Not at h1
    nlinarith [h.XY3, mul_nonneg (neg_nonneg.mpr hX3.le) (sub_nonneg.mpr h1)]
  have hg : 1 < g := h.t3sign_p (mul_pos ht0 (mul_pos_of_neg_of_neg hu hv))
  have hYi := (h.B3.neg_type h.hx3 (by linarith)).2
  obtain ⟨_, _, _, k4⟩ := h.B3.Cm ha3 hb3 hv hYi
  obtain ⟨s1, s2⟩ := h.B3.CmS ha3 hb3 hv hYi
  have hS := h.B3.S_pos
  have hU : 0 < m * (-u) := mul_pos hm (by linarith)
  have hV : 0 < n * (-v) := mul_pos hn (by linarith)
  obtain ⟨y, hy0, hy, h4⟩ := h.ac1 ha2 hu hv hp hX2 hg
  rcases le_or_gt y (1 / 3) with hy1 | hy1
  · have e1 := mul_nonneg hU.le (sub_nonneg.mpr hy1)
    have e2 := mul_nonneg hV.le (sub_nonneg.mpr hy1)
    have e3 := mul_le_mul_of_nonneg_left k4 hn.le
    linarith
  · have hD : 3 < 1 + pi + pi ^ 2 := by nlinarith
    have ht1 : 1 < t := by
      by_contra h5
      push Not at h5
      nlinarith [mul_pos (sub_pos.mpr hy1) (by linarith : 0 < 1 + pi + pi ^ 2)]
    obtain ⟨hW2, hKE⟩ := h.B2.AK ha2 hb2 (by linarith) ht1
    have h8 := h.ac3 hu hv hX3 hX2 hW3 hW2 hy1 h4
    have h9 : 4 * t ^ 2 * (1 + 2 / 5 * (a3 ^ 2 + b3 ^ 2)) < (4 * pi ^ 2 - t * (a3 ^ 2 + b3 ^ 2)) * (y - 1 / 3) + 2 * t * (a3 ^ 2 + b3 ^ 2) * (2 / 3 + y) := by
      have e1 := mul_le_mul_of_nonneg_left s2 (by linarith : 0 ≤ 4 * t)
      have e2 : (-v) * (4 * t ^ 2 * (1 + 2 / 5 * (a3 ^ 2 + b3 ^ 2))) < (-v) * ((4 * pi ^ 2 - t * (a3 ^ 2 + b3 ^ 2)) * (y - 1 / 3) + 2 * t * (a3 ^ 2 + b3 ^ 2) * (2 / 3 + y)) := by
        linarith
      exact lt_of_mul_lt_mul_left e2 (neg_pos.mpr hv).le
    refine ac2 (by nlinarith) hKE ht1 hy0 hS s1 ?_ h9
    have e1 : 0 < y * (4 * (pi - 1)) := mul_pos hy0 (by linarith)
    linarith

/-- body 3 of type A forces body 2 on the same side of `q = 0` -/
theorem ordA (hX3 : 0 < x3 - t) (hq : x3 + W3 < 0) : x2 + W2 < 0 := by
  have h1 : (x3 - t) * (x2 + W2 - 2 * t) = (x2 - t) * (x3 + W3 - 2 * t) := by linear_combination -h.ray
  have h2 : (x2 - t) * (x3 + W3 - 2 * t) < (x3 - t) * (x3 + W3 - 2 * t) := by nlinarith [h.hL, h.ht]
  rw [← h1] at h2
  have := lt_of_mul_lt_mul_left h2 hX3.le
  linarith

theorem c_xA (ha3 : 0 < a3) (hb3 : b3 < 0) (hv : v < 0) : False := by
  have hX3 := h.X3pos ha3
  have hX2 : 0 < x2 - t := by linarith [h.hx]
  have ht0 : 0 < pi ^ 3 - 1 := pos_r (h.s2n hv) hX2
  have hq3 : x3 + W3 < 0 := by
    have h1 : (a3 ^ 2 + b3 ^ 2) ^ 2 * (x3 + W3) < 0 := by
      rw [h.B3.Nq]
      nlinarith [mul_pos h.hK (mul_pos ha3 (neg_pos.mpr hb3))]
    exact neg_l h1 (by have := h.B3.S_pos; positivity)
  have hq2 := h.ordA hX3 hq3
  have hab : a2 * b2 < 0 := by
    have h1 : (a2 ^ 2 + b2 ^ 2) ^ 2 * (x2 + W2) < 0 := mul_neg_of_pos_of_neg (by have := h.B2.S_pos; positivity) hq2
    rw [h.B2.Nq] at h1
    have := neg_l h1 h.hK
    linarith
  rcases h.B2.typ with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩
  · have := h.s3n h3
    nlinarith [mul_pos ht0 hX3]
  · nlinarith [mul_pos h1 h2]
  · nlinarith [mul_pos_of_neg_of_neg h1 h2]
  · nlinarith [mul_pos_of_neg_of_neg h1 h2]

/-- order on the ray: body 3 of type B, `X2 > X3 > 0`, body 2 of type C- : `b2/a2 < b3/a3` -/
theorem ordB (ha2 : a2 < 0) (hb2 : b2 < 0) (ha3 : 0 < a3) (hb3 : 0 < b3) (hba : 3 * b3 < t * a3) : 0 < b2 * a3 - a2 * b3 := by
  have hX3 := h.X3pos ha3
  have ht := h.ht
  have hK := h.hK
  have hY3 : W3 - t < 0 := neg_l h.XY3 hX3
  have hN2 : 0 < (a2 ^ 2 + b2 ^ 2) ^ 2 := by have := h.B2.S_pos; positivity
  have hN3 : 0 < (a3 ^ 2 + b3 ^ 2) ^ 2 := by have := h.B3.S_pos; positivity
  have hq3 : 0 < x3 + W3 := by
    have h1 : 0 < (a3 ^ 2 + b3 ^ 2) ^ 2 * (x3 + W3) := by rw [h.B3.Nq]; positivity
    exact pos_l h1 hN3
  have hf : 0 < 2 * t * (1 - x3 * W3) - (1 - t ^ 2) * (x3 + W3) := by
    have h1 : 0 < (a3 ^ 2 + b3 ^ 2) ^ 2 * (2 * t * (1 - x3 * W3) - (1 - t ^ 2) * (x3 + W3)) := by
      have e1 : (a3 ^ 2 + b3 ^ 2) ^ 2 * (2 * t * (1 - x3 * W3) - (1 - t ^ 2) * (x3 + W3)) = 2 * (4 * pi ^ 2) * ((t * a3 - b3) * (a3 + t * b3)) := by
        linear_combination 2 * t * h.B3.Np - (1 - t ^ 2) * h.B3.Nq
      rw [e1]
      have : 0 < t * a3 - b3 := by linarith
      positivity
    exact pos_l h1 hN3
  have h1 : (x2 + W2) * (1 - x3 * W3) < (x3 + W3) * (1 - x2 * W2) := by
    obtain ⟨l, hl⟩ : ∃ l : ℝ, x2 - t = l * (x3 - t) := ⟨(x2 - t) / (x3 - t), by field_simp⟩
    have hl2 : W2 - t = l * (W3 - t) := by
      have e1 : (x3 - t) * ((W2 - t) - l * (W3 - t)) = 0 := by linear_combination -h.ray + (W3 - t) * hl
      have := (mul_eq_zero.mp e1).resolve_left hX3.ne'
      linarith
    have hl1 : 1 < l := by
      by_contra h2
      push Not at h2
      nlinarith [h.hx]
    have e1 : x2 = t + l * (x3 - t) := by linarith
    have e2 : W2 = t + l * (W3 - t) := by linarith
    have e3 : (x3 + W3) * (1 - x2 * W2) - (x2 + W2) * (1 - x3 * W3) =
        (l - 1) * (l * ((x3 + W3) * ((x3 - t) * (t - W3))) + (2 * t * (1 - x3 * W3) - (1 - t ^ 2) * (x3 + W3))) := by
      rw [e1, e2]; ring
    have e4 : 0 < l * ((x3 + W3) * ((x3 - t) * (t - W3))) := mul_pos (by linarith) (mul_pos hq3 (mul_pos hX3 (by linarith)))
    have e5 := mul_pos (sub_pos.mpr hl1) (add_pos e4 hf)
    rw [← e3] at e5
    linarith
  have e1 : (a2 ^ 2 + b2 ^ 2) ^ 2 * (a3 ^ 2 + b3 ^ 2) ^ 2 * ((x2 + W2) * (1 - x3 * W3) - (x3 + W3) * (1 - x2 * W2)) =
      (4 * pi ^ 2) ^ 2 * 2 * ((a2 * a3 + b2 * b3) * (b2 * a3 - a2 * b3)) := by
    have n2 := h.B2.Np
    have q2 := h.B2.Nq
    have n3 := h.B3.Np
    have q3 := h.B3.Nq
    calc _ = ((a2 ^ 2 + b2 ^ 2) ^ 2 * (x2 + W2)) * ((a3 ^ 2 + b3 ^ 2) ^ 2 * (1 - x3 * W3)) - ((a3 ^ 2 + b3 ^ 2) ^ 2 * (x3 + W3)) * ((a2 ^ 2 + b2 ^ 2) ^ 2 * (1 - x2 * W2)) := by ring
      _ = _ := by rw [n2, q2, n3, q3]; ring
  have e2 : (a2 ^ 2 + b2 ^ 2) ^ 2 * (a3 ^ 2 + b3 ^ 2) ^ 2 * ((x2 + W2) * (1 - x3 * W3) - (x3 + W3) * (1 - x2 * W2)) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hN2 hN3) (by linarith)
  rw [e1] at e2
  have e3 := neg_l e2 (by positivity)
  have e4 : a2 * a3 + b2 * b3 < 0 := add_neg (mul_neg_of_neg_of_pos ha2 ha3) (mul_neg_of_neg_of_pos hb2 hb3)
  by_contra e5
  push Not at e5
  exact absurd (mul_nonneg_of_nonpos_of_nonpos e4.le e5) (not_le.mpr e3)

end Pr

/-- the cubic: type C- (`a < 0`) has the larger slope -/
theorem cub {t a b u c d v : ℝ} (ht : 0 < t) (ha : a < 0) (hb : b < 0) (hc : 0 < c) (hd : 0 < d) (hv : 0 < v)
    (a1 : a ^ 3 - 3 * a * b ^ 2 = 1 + u) (a2 : 3 * a ^ 2 * b - b ^ 3 = u * t)
    (c1 : c ^ 3 - 3 * c * d ^ 2 = 1 + v) (c2 : 3 * c ^ 2 * d - d ^ 3 = v * t) (h2 : 0 < b * c - a * d) : False := by
  obtain ⟨p, hp⟩ : ∃ p : ℝ, b = p * a := ⟨b / a, by rw [div_mul_cancel₀ _ ha.ne]⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, d = q * c := ⟨d / c, by rw [div_mul_cancel₀ _ hc.ne']⟩
  subst hp
  subst hq
  have hp0 : 0 < p := by
    by_contra e1
    push Not at e1
    exact absurd (mul_nonneg_of_nonpos_of_nonpos e1 ha.le) (not_le.mpr hb)
  have hpq : p < q := by
    have e1 : 0 < ((-a) * c) * (q - p) := by linarith
    have := pos_l e1 (mul_pos (neg_pos.mpr ha) hc)
    linarith
  have hq0 : 0 < q := lt_trans hp0 hpq
  have hc3 : 0 < c ^ 3 := by positivity
  have ha3 : 0 < (-a) ^ 3 := by have : 0 < -a := by linarith
                                positivity
  have hq1 : 3 * q ^ 2 < 1 := by
    have e1 : 0 < c ^ 3 * (1 - 3 * q ^ 2) := by
      have e2 : c ^ 3 * (1 - 3 * q ^ 2) = 1 + v := by linear_combination c1
      rw [e2]; linarith
    have := pos_l e1 hc3
    linarith
  have k2 : (-a) ^ 3 * (t * (1 - 3 * p ^ 2) - 3 * p + p ^ 3) = -t := by linear_combination -t * a1 + a2
  have k3 : c ^ 3 * (t * (1 - 3 * q ^ 2) - 3 * q + q ^ 3) = t := by linear_combination t * c1 - c2
  have r2 : t * (1 - 3 * p ^ 2) - 3 * p + p ^ 3 < 0 := neg_l (by rw [k2]; linarith) ha3
  have r3 : 0 < t * (1 - 3 * q ^ 2) - 3 * q + q ^ 3 := pos_l (by rw [k3]; exact ht) hc3
  have e6 : (t * (1 - 3 * p ^ 2) - 3 * p + p ^ 3) - (t * (1 - 3 * q ^ 2) - 3 * q + q ^ 3) = (q - p) * (3 + 3 * t * (p + q) - (p ^ 2 + p * q + q ^ 2)) := by ring
  have e8 : p * q ≤ q ^ 2 := by nlinarith
  have e9 : p ^ 2 ≤ q ^ 2 := by nlinarith
  have e7 : 0 < (q - p) * (3 + 3 * t * (p + q) - (p ^ 2 + p * q + q ^ 2)) := by
    apply mul_pos (by linarith)
    have := mul_pos ht (add_pos hp0 hq0)
    linarith
  linarith

namespace Pr

variable {m n pi g t u v a2 b2 a3 b3 x2 x3 W2 W3 : ℝ} (h : Pr m n pi g t u v a2 b2 a3 b3 x2 x3 W2 W3)
include h

theorem c_CmB (ha2 : a2 < 0) (hb2 : b2 < 0) (ha3 : 0 < a3) (hb3 : 0 < b3) (hv : 0 < v) (hba : 3 * b3 < t * a3) : False :=
  cub h.ht ha2 hb2 ha3 hb3 hv h.c2r h.c2i h.c3r h.c3i (h.ordB ha2 hb2 ha3 hb3 hba)

/-- THE TYPES in the frame `T = -t < 0`, `x2 > x3 > 0` -/
theorem main : 0 < a2 ∧ 0 < a3 ∧ u < 0 ∧ 0 < v ∧ b2 < 0 ∧ 0 < b3 ∧ 3 * b3 < t * a3 ∧ pi < 1 := by
  rcases h.B3.typ with ⟨a, b, c⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
  · exact (h.c_xA a b c).elim
  · have hX3 := h.X3pos a
    have hX2 : 0 < x2 - t := by linarith [h.hx]
    have ht0 : pi ^ 3 - 1 < 0 := neg_r (h.s2p c) hX2
    rcases h.B2.typ with ⟨a', b', c'⟩ | ⟨a', b', c', d'⟩ | ⟨a', b', c', d'⟩ | ⟨a', b', c', d'⟩
    · exact ⟨a', a, c', c, b', b, d, cube_lt ht0⟩
    · have := h.s3p c'
      nlinarith [mul_pos (neg_pos.mpr ht0) hX3]
    · exact (h.c_CmB a' b' a b c d).elim
    · have := h.s3p c'
      nlinarith [mul_pos (neg_pos.mpr ht0) hX3]
  · exfalso
    rcases h.B2.typ with ⟨a', b', c'⟩ | ⟨a', b', c', d'⟩ | ⟨a', b', c', d'⟩ | ⟨a', b', c', d'⟩
    · exact h.c_ACm a' b' c' a b c
    · exact h.c_BCm a' b' c' d' a b c
    · exact h.c_CmCm a' b' c' a b c
    · exact h.c_CpCm a' c' d' a b c
  · exfalso
    rcases h.B2.typ with ⟨a', b', c'⟩ | ⟨a', b', c', d'⟩ | ⟨a', b', c', d'⟩ | ⟨a', b', c', d'⟩
    · exact h.c_ACp a' b' c' a b c d
    · exact h.c_BCp a' c' a b c d
    · exact h.c_CmCp a' b' c' a b c d
    · have ht0 : pi ^ 3 - 1 < 0 := by
        by_contra h1
        push Not at h1
        have := h.s3p c'
        have := h.s2p c
        nlinarith [mul_nonneg h1 h.hL.le]
      exact h.c_CpCp a' a (cube_lt ht0) (h.t3sign_n (mul_neg_of_neg_of_pos ht0 (mul_pos c' c)))

end Pr

end KS
