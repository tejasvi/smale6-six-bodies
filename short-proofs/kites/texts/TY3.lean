import TY2

set_option autoImplicit false

/-!
# TY3.lean: the pairs of types, one lemma for each, and the theorem in the frame `T = -t < 0`
-/

namespace KS

namespace Pr

variable {m n pi g t u v a2 b2 a3 b3 x2 x3 W2 W3 : ℝ} (h : Pr m n pi g t u v a2 b2 a3 b3 x2 x3 W2 W3)
include h

/-- all terms of the second form of the energy are negative -/
theorem c_H0 (hK : 1 ≤ pi ^ 2) (hp2 : 1 - x2 * W2 ≤ 4 * pi ^ 2) (hp3 : 1 - x3 * W3 ≤ 4 * pi ^ 2) (hg : 1 ≤ g ^ 2) : False := by
  have h1 := h.H0
  have hm := h.hm
  have hn := h.hn
  have hD : (x2 - x3) * (W3 - W2) ≤ 4 * pi ^ 2 := by
    rw [← h.d23]
    nlinarith [mul_pos h.hL h.hD]
  nlinarith [mul_nonneg hm.le (sub_nonneg.mpr hp2), mul_nonneg hn.le (sub_nonneg.mpr hp3), mul_nonneg (mul_pos hm hn).le (sub_nonneg.mpr hD)]

theorem c_CpCp (ha2 : a2 < 0) (ha3 : a3 < 0) (hp : pi < 1) (hg : g < 1) : False := by
  have hm := h.hm
  have hn := h.hn
  nlinarith [h.hH, mul_pos hm (neg_pos.mpr ha2), mul_pos hn (neg_pos.mpr ha3), mul_pos (mul_pos hm hn) (sub_pos.mpr hg)]

/-- (Q) for body 3 -/
theorem e3 (hp : 1 < pi) (hu : 0 < u) (hv : v < 0) (ha : a3 < 0) (hb : b3 < 0) : pi - 1 < 2 * n * (1 - a3) := by
  have hq := h.B3.Q ha hb hv
  have hr := h.r1
  have hn := h.hn
  have hm := h.hm
  have hD : 0 < 1 + pi + pi ^ 2 := by positivity
  have h1 : (1 + pi + pi ^ 2) * (2 * (pi - 1)) < (1 + pi + pi ^ 2) * (2 * (2 * n * (1 - a3))) := by
    have e1 : (1 + pi + pi ^ 2) * (2 * (pi - 1)) = n * (-((1 + t ^ 2) * v)) - m * ((1 + t ^ 2) * u) := by linear_combination hr
    have e2 := mul_le_mul_of_nonneg_left hq hn.le
    have e3 : 0 < m * ((1 + t ^ 2) * u) := by positivity
    have e4 : 0 < n * ((4 + 4 * pi) * (1 - a3) - 1) := mul_pos hn (by nlinarith)
    nlinarith
  have h2 := lt_of_mul_lt_mul_left h1 hD.le
  linarith

/-- (Q) for body 2 -/
theorem e2 (hp : 1 < pi) (hu : u < 0) (hv : 0 < v) (ha : a2 < 0) (hb : b2 < 0) : pi - 1 < 2 * m * (1 - a2) := by
  have hq := h.B2.Q ha hb hu
  have hr := h.r1
  have hn := h.hn
  have hm := h.hm
  have hD : 0 < 1 + pi + pi ^ 2 := by positivity
  have h1 : (1 + pi + pi ^ 2) * (2 * (pi - 1)) < (1 + pi + pi ^ 2) * (2 * (2 * m * (1 - a2))) := by
    have e1 : (1 + pi + pi ^ 2) * (2 * (pi - 1)) = m * (-((1 + t ^ 2) * u)) - n * ((1 + t ^ 2) * v) := by linear_combination hr
    have e2 := mul_le_mul_of_nonneg_left hq hm.le
    have e3 : 0 < n * ((1 + t ^ 2) * v) := by positivity
    have e4 : 0 < m * ((4 + 4 * pi) * (1 - a2) - 1) := mul_pos hm (by nlinarith)
    nlinarith
  have h2 := lt_of_mul_lt_mul_left h1 hD.le
  linarith

/-- body 2 with `u > 0`, body 3 of type C-, and `G2 ≤ G3` -/
theorem bc_G (hp : 1 < pi) (hu : 0 < u) (hv : v < 0) (ha : a3 < 0) (hb : b3 < 0) (hg : g < 1)
    (hG : (a2 - 1) * (-v) ≤ (1 - a3) * u) : False := by
  have hq := h.B3.Q ha hb hv
  have hr := h.r1
  have hn := h.hn
  have hm := h.hm
  have hH := h.hH
  have hE : 0 < 1 + t ^ 2 := by positivity
  have h1 : 0 < (pi - 1) + 2 * m * (a2 - 1) - 2 * n * (1 - a3) := by nlinarith [mul_pos (mul_pos hm hn) (sub_pos.mpr hg)]
  have hv' : 0 < -v := by linarith
  have h2 := mul_pos h1 hv'
  have h3 := mul_le_mul_of_nonneg_left hG hm.le
  have h4 : 0 < (pi - 1) * (-v) - 2 * (1 - a3) * (n * (-v) - m * u) := by nlinarith
  have h5 : 0 < (pi - 1) * ((1 + t ^ 2) * (-v) - 4 * (1 + pi + pi ^ 2) * (1 - a3)) := by
    have e1 := mul_pos hE h4
    have e2 : (1 + t ^ 2) * ((pi - 1) * (-v) - 2 * (1 - a3) * (n * (-v) - m * u)) = (pi - 1) * ((1 + t ^ 2) * (-v) - 4 * (1 + pi + pi ^ 2) * (1 - a3)) := by
      linear_combination 2 * (1 - a3) * hr
    rwa [e2] at e1
  have h6 := pos_l h5 (by linarith)
  nlinarith

/-- type B at body 2, `W3 ≤ 0` : `3 (a2 - 1) L ≤ u X2` -/
theorem geoB (ha : 0 < a2) (hb : 0 < b2) (hu : 0 < u) (hX : 0 < x2 - t) (hW : W3 ≤ 0) : 3 * (a2 - 1) * (x2 - x3) ≤ u * (x2 - t) := by
  have hB := h.B2
  have hD := h.hD
  have hL := h.hL
  have ht := h.ht
  have hx2 := h.hx2
  have hw : 0 < -W2 := by linarith
  have hab : 0 < 2 * a2 * b2 := by positivity
  have hq : 0 < x2 + W2 := by
    have h1 : 0 < (a2 ^ 2 + b2 ^ 2) ^ 2 * (x2 + W2) := by
      rw [hB.Nq]; exact mul_pos h.hK hab
    exact pos_l h1 (by positivity)
  have hc : 0 < a2 ^ 2 - b2 ^ 2 := by
    have h1 : 0 < (a2 ^ 2 - b2 ^ 2) * (x2 + W2) := by
      rw [← h.d2i]
      exact mul_pos hab (by nlinarith [mul_pos hx2 hw])
    exact pos_r h1 hq
  have h1 : 2 * a2 * b2 * (-W2) < a2 ^ 2 - b2 ^ 2 := by
    have e1 : x2 * ((a2 ^ 2 - b2 ^ 2) - 2 * a2 * b2 * (-W2)) = 2 * a2 * b2 + (a2 ^ 2 - b2 ^ 2) * (-W2) := by linear_combination -h.d2i
    have e2 : 0 < x2 * ((a2 ^ 2 - b2 ^ 2) - 2 * a2 * b2 * (-W2)) := by rw [e1]; positivity
    have := pos_l e2 hx2
    linarith
  have h2 : 3 * a2 * b2 ^ 2 * (-W2) ≤ u * t := by
    have e1 : 3 * a2 * b2 * (-W2) ≤ 3 * a2 ^ 2 - b2 ^ 2 := by nlinarith [sq_nonneg a2, sq_nonneg b2]
    have e2 := mul_le_mul_of_nonneg_left e1 hb.le
    nlinarith [h.c2i]
  have h3 : 3 * (a2 - 1) * (-W2) ≤ u * (-W2 + t) := by
    have e1 : 3 * (a2 - 1) ≤ u + 3 * a2 * b2 ^ 2 := by
      have : 0 ≤ (a2 - 1) ^ 2 * (a2 + 2) := by positivity
      nlinarith [h.c2r]
    have e2 := mul_le_mul_of_nonneg_right e1 hw.le
    nlinarith
  have h4 : (-W2 + t) * (x2 - x3) ≤ (x2 - t) * (-W2) := by
    have := h.gx2
    nlinarith [mul_nonneg hX.le (neg_nonneg.mpr hW)]
  have h5 : (-W2) * (3 * (a2 - 1) * (x2 - x3)) ≤ (-W2) * (u * (x2 - t)) := by
    have e1 := mul_le_mul_of_nonneg_right h3 hL.le
    have e2 := mul_le_mul_of_nonneg_left h4 hu.le
    nlinarith
  exact le_of_mul_le_mul_left h5 hw

theorem c_BCm (ha2 : 0 < a2) (hb2 : 0 < b2) (hu : 0 < u) (hba : 3 * b2 < t * a2) (ha3 : a3 < 0) (hb3 : b3 < 0) (hv : v < 0) : False := by
  have hX2 := h.X2pos ha2
  have ht0 : 0 < pi ^ 3 - 1 := pos_r (h.s2n hv) hX2
  have hp := cube_gt ht0
  have hX3 : 0 < x3 - t := pos_l (h.s3p hu) ht0
  have hg : g < 1 := h.t3sign_n (mul_neg_of_pos_of_neg ht0 (mul_neg_of_pos_of_neg hu hv))
  have hpi : 1 ≤ pi ^ 2 := by nlinarith
  have hn := h.hn
  have hm := h.hm
  have hL := h.hL
  have ht := h.ht
  rcases lt_or_ge (4 * pi ^ 2) (1 - x3 * W3) with hp3 | hp3
  · obtain ⟨_, h1, h2⟩ := h.B3.Cr ha3 hb3 hp3
    have h3 := h.B2.Bhalf ha2 hb2 hba h2 hu
    refine h.bc_G hp hu hv ha3 hb3 hg ?_
    rcases le_or_gt a2 1 with h4 | h4
    · nlinarith [mul_nonneg (sub_nonneg.mpr h4) (neg_nonneg.mpr hv.le), mul_pos (by linarith : (0 : ℝ) < 1 - a3) hu]
    · nlinarith [mul_nonneg (sub_nonneg.mpr h4.le) (by linarith : (0 : ℝ) ≤ 2 - (-v)), mul_pos (neg_pos.mpr ha3) hu]
  · rcases lt_or_ge 0 W3 with hW | hW
    · have hYi : 0 < 2 * a3 * b3 - t * (a3 ^ 2 - b3 ^ 2) := by
        have h1 : 0 < (a3 ^ 2 + b3 ^ 2) ^ 2 * (x3 + W3 - t * (1 - x3 * W3)) := by
          apply mul_pos (by have := h.B3.S_pos; positivity)
          nlinarith [mul_pos hW (mul_pos ht h.hx3)]
        rw [← h.B3.Yi_id] at h1
        exact pos_l h1 h.hK
      obtain ⟨h1, h2⟩ := h.B3.CmV ha3 hb3 hv hYi
      have h3 := h.B2.Bt ha2 hb2 hu
      refine h.bc_G hp hu hv ha3 hb3 hg ?_
      have h4 := mul_le_mul_of_nonneg_right h3 (neg_nonneg.mpr hv.le)
      have h5 : -v + 7 / 10 * ((-v) * t) ≤ 14 / 5 * (1 - a3) := by linarith
      have h6 := mul_le_mul_of_nonneg_left h5 hu.le
      nlinarith [mul_pos hu (by linarith : (0 : ℝ) < 1 - a3)]
    · rcases lt_or_ge g (-1) with hg1 | hg1
      · exact h.c_H0 hpi (h.B2.p_lt (h.B2.S1 hu)).le hp3 (by nlinarith)
      · have h1 := h.e3 hp hu hv ha3 hb3
        have h2 := h.geoB ha2 hb2 hu hX2 hW
        have h3 : n * (1 - g) < 2 * (a2 - 1) := by
          have : 0 < m * (2 * (a2 - 1) - n * (1 - g)) := by nlinarith [h.hH]
          have := pos_l this hm
          linarith
        have h4 : 2 * u * (x2 - t) = n * (1 - g) * (1 + g + g ^ 2) * (x2 - x3) := by linear_combination h.f2z
        have h5 : n * (1 - g) * (1 + g + g ^ 2) ≤ n * (1 - g) * 3 := mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg hn.le (by linarith))
        have h6 := mul_le_mul_of_nonneg_right h5 hL.le
        nlinarith [mul_pos hL (sub_pos.mpr h3)]

theorem c_ACp (ha2 : 0 < a2) (hb2 : b2 < 0) (hu : u < 0) (ha3 : a3 < 0) (hb3 : b3 < 0) (hv : 0 < v) (hc3 : 3 * a3 ^ 2 < b3 ^ 2) : False := by
  have hX2 := h.X2pos ha2
  have ht0 : pi ^ 3 - 1 < 0 := neg_r (h.s2p hv) hX2
  have hp := cube_lt ht0
  have hg : 1 < g := h.t3sign_p (mul_pos_of_neg_of_neg ht0 (mul_neg_of_neg_of_pos hu hv))
  have hn := h.hn
  have hm := h.hm
  have hL := h.hL
  have ht := h.ht
  have ha1 := h.B2.A_lt ha2 hu
  obtain ⟨_, hv2, _, _⟩ := h.B3.Cp ha3 hv hc3
  have hW3 := h.B3.CpW ha3 hb3 hc3 h.hx3
  have h1 : 2 < m * (g - 1) := by
    have : 0 < n * (m * (g - 1) - 2) := by nlinarith [h.hH, mul_pos hm (sub_pos.mpr ha1), mul_pos hn (neg_pos.mpr ha3)]
    have := pos_l this hn
    linarith
  have h2 : 2 * v * (x3 - t) = m * (g - 1) * (1 + g + g ^ 2) * (x2 - x3) := by linear_combination h.f3z
  have h3 : m * (g - 1) * 3 ≤ m * (g - 1) * (1 + g + g ^ 2) := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have h4 := mul_le_mul_of_nonneg_right h3 hL.le
  have h5 : 3 * (x2 - x3) < v * (x3 - t) := by nlinarith [mul_pos hL (sub_pos.mpr h1)]
  have hX3 : 0 < x3 - t := by
    have : 0 < v * (x3 - t) := by linarith
    exact pos_l this hv
  have h6 : x2 - x3 < x3 - t := by nlinarith [mul_pos hX3 (sub_pos.mpr hv2)]
  have hq : x2 + W2 < 0 := by
    have h1 : (a2 ^ 2 + b2 ^ 2) ^ 2 * (x2 + W2) < 0 := by
      rw [h.B2.Nq]
      nlinarith [mul_pos h.hK (mul_pos ha2 (neg_pos.mpr hb2))]
    exact neg_l h1 (by positivity)
  have h7 := h.gx3
  have h8 := mul_lt_mul_of_pos_right h6 h.hD
  rw [h7] at h8
  have h9 : W3 - W2 < t - W3 := by
    have : (x2 - x3) * (W3 - W2) < (x2 - x3) * (t - W3) := by linarith
    exact lt_of_mul_lt_mul_left this hL.le
  linarith

theorem c_CmCp (ha2 : a2 < 0) (hb2 : b2 < 0) (hu : u < 0) (ha3 : a3 < 0) (hb3 : b3 < 0) (hv : 0 < v) (hc3 : 3 * a3 ^ 2 < b3 ^ 2) : False := by
  have hn := h.hn
  have hm := h.hm
  have hL := h.hL
  have ht := h.ht
  rcases lt_or_gt_of_ne h.ht0 with ht0 | ht0
  · have hp := cube_lt ht0
    have hX3 : 0 < x3 - t := by
      by_contra h1
      push Not at h1
      nlinarith [h.s3n hu, mul_nonneg (neg_nonneg.mpr ht0.le) (neg_nonneg.mpr h1)]
    have hX2 : 0 < x2 - t := by linarith
    have hg : 1 < g := h.t3sign_p (mul_pos_of_neg_of_neg ht0 (mul_neg_of_neg_of_pos hu hv))
    obtain ⟨_, _, _, hK⟩ := h.B3.Cp ha3 hv hc3
    rcases le_or_gt (1 - x2 * W2) (4 * pi ^ 2) with hp2 | hp2
    · exact h.c_H0 (by linarith) hp2 (h.B3.p_lt (h.B3.S1 hv)).le (by nlinarith)
    · obtain ⟨h1, _, _⟩ := h.B2.Cr ha2 hb2 hp2
      have hW3 := h.B3.CpW ha3 hb3 hc3 h.hx3
      have hW3t : W3 < t := by
        have := neg_l h.XY3 hX3
        linarith
      have hW2 : W2 < 0 := by
        by_contra h2
        push Not at h2
        nlinarith [mul_nonneg h.hx2.le h2]
      have h2 : 2 < n * (g - 1) := by
        have : 0 < m * (n * (g - 1) - 2) := by nlinarith [h.hH, mul_pos hm (neg_pos.mpr ha2), mul_pos hn (neg_pos.mpr ha3)]
        have := pos_l this hm
        linarith
      have h3 : 2 * (-u) * (x2 - t) = n * (g - 1) * (1 + g + g ^ 2) * (x2 - x3) := by linear_combination -h.f2z
      have h4 : n * (g - 1) * 3 ≤ n * (g - 1) * (1 + g + g ^ 2) := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
      have h5 := mul_le_mul_of_nonneg_right h4 hL.le
      have h6 : 3 * (x2 - x3) < (-u) * (x2 - t) := by nlinarith [mul_pos hL (sub_pos.mpr h2)]
      have h7 : 3 * (x2 - x3) * t < x2 - t := by nlinarith [mul_lt_mul_of_pos_right h6 ht, mul_pos hX2 (sub_pos.mpr h1)]
      have h8 := mul_lt_mul_of_pos_right h7 h.hD
      rw [h.gx2] at h8
      have h9 : 3 * t * (W3 - W2) < t - W2 := by
        have : (x2 - x3) * (3 * t * (W3 - W2)) < (x2 - x3) * (t - W2) := by linarith
        exact lt_of_mul_lt_mul_left this hL.le
      nlinarith [mul_pos ht (sub_pos.mpr hW3), mul_pos (neg_pos.mpr hW2) (by linarith : (0 : ℝ) < t - 1 / 2)]
  · have hp := cube_gt ht0
    have hg : g < 1 := h.t3sign_n (mul_neg_of_pos_of_neg ht0 (mul_neg_of_neg_of_pos hu hv))
    have h1 := h.e2 hp hu hv ha2 hb2
    nlinarith [h.hH, mul_pos hn (neg_pos.mpr ha3), mul_pos (mul_pos hm hn) (sub_pos.mpr hg)]

theorem c_CpCm (ha2 : a2 < 0) (hu : 0 < u) (hc2 : 3 * a2 ^ 2 < b2 ^ 2) (ha3 : a3 < 0) (hb3 : b3 < 0) (hv : v < 0) : False := by
  have hn := h.hn
  have hm := h.hm
  have ht := h.ht
  rcases lt_or_gt_of_ne h.ht0 with ht0 | ht0
  · have hX2 : x2 - t < 0 := by
      by_contra h1
      push Not at h1
      nlinarith [h.s2n hv, mul_nonneg (neg_nonneg.mpr ht0.le) h1]
    have hX3 : x3 - t < 0 := by linarith [h.hx]
    have hW2 : t < W2 := by
      by_contra h1
      push Not at h1
      nlinarith [h.XY2, mul_nonneg (neg_nonneg.mpr hX2.le) (sub_nonneg.mpr h1)]
    have hW3 : t < W3 := by linarith [h.hD]
    have hg : 1 < g := h.t3sign_p (mul_pos_of_neg_of_neg ht0 (mul_neg_of_pos_of_neg hu hv))
    obtain ⟨_, _, _, hK⟩ := h.B2.Cp ha2 hu hc2
    exact h.c_H0 (by linarith) (by nlinarith [mul_pos h.hx2 (lt_trans ht hW2)]) (by nlinarith [mul_pos h.hx3 (lt_trans ht hW3)]) (by nlinarith)
  · have hp := cube_gt ht0
    have hg : g < 1 := h.t3sign_n (mul_neg_of_pos_of_neg ht0 (mul_neg_of_pos_of_neg hu hv))
    have h1 := h.e3 hp hu hv ha3 hb3
    nlinarith [h.hH, mul_pos hm (neg_pos.mpr ha2), mul_pos (mul_pos hm hn) (sub_pos.mpr hg)]

end Pr

end KS
