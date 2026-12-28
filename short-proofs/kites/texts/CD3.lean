import CD2
import KL2
import KLD

set_option autoImplicit false

/-!
# CD3.lean: `K = 4 pi^2 < 4` for every kite with `x3 < x2`, and `ChartDom`
`pi < 1` is in `KD.types`; `pi <= -1` contradicts HoldC and the place of body 3 (tree `trK` for `-pi <= 4`, one estimate for `-pi >= 4`).
-/

namespace KS

theorem Rd.false {t P y a B v g s z : ℝ} (h : Rd t P y a B v g s z) : False := by
  rcases le_or_gt 4 P with h4 | h4
  · exact h.big h4
  · have hP := h.hP
    have ht8 : t ≤ 8 := by
      by_contra h1; push Not at h1
      nlinarith [h.hE]
    exact h.tree_sound trK 0 8 1 4 (by norm_num) (by norm_num) trK_ok (by push_cast; exact h.ht.le) (by push_cast; exact ht8) (by push_cast; exact hP) (by push_cast; exact h4.le)

/-- a kite with `T > 0` has no `pi <= -1` -/
theorem Pr.flip {m n pi g t u v a2 b2 a3 b3 x2 x3 W2 W3 : ℝ} (h : Pr m n pi g t u v a2 b2 a3 b3 x2 x3 W2 W3) (hp : pi ≤ -1)
    (hz : m * (W3 - W2) < -(2 * W3)) : False := by
  obtain ⟨ha2, ha3, hu, hv, hb2, hb3, h33, hpi⟩ := h.main
  have ht := h.ht
  have hE : 0 < 1 + t ^ 2 := by positivity
  have hX3 := h.X3pos ha3
  have hY : 0 < t - W3 := by
    have e1 : 0 < (t - W3) * (x2 - x3) := by rw [← h.gx3]; exact mul_pos hX3 h.hD
    exact pos_r e1 h.hL
  have e1 : 2 * (pi ^ 3 - 1) * (W3 - t) = m * (W2 - W3) * u * (1 + t ^ 2) := by
    have h1 : v * (2 * (pi ^ 3 - 1) * (W3 - t) - m * (W2 - W3) * u * (1 + t ^ 2)) = 0 := by
      linear_combination (pi ^ 3 - 1) * h.f3w + m * (W2 - W3) * h.htt
    have h3 := (mul_eq_zero.mp h1).resolve_left h.hv
    linarith
  have hη := h.B2.eta32 ha2 hb2
  have hη0 : 0 < -((1 + t ^ 2) * u) := by have := mul_pos_of_neg_of_neg (neg_neg_of_pos hE) hu; linarith
  have p3 : pi ^ 3 ≤ -1 := by nlinarith [sq_nonneg (pi + 1), sq_nonneg (pi - 1), sq_nonneg pi]
  have e2 : 2 * (1 - pi ^ 3) * (t - W3) = m * (W3 - W2) * (-((1 + t ^ 2) * u)) := by linear_combination e1
  have e3 : m * (W3 - W2) * (-((1 + t ^ 2) * u)) < 2 * (t - W3) * (3 / 2) := by
    have i1 : m * (W3 - W2) < 2 * (t - W3) := by linarith
    have i2 : 0 < m * (W3 - W2) := mul_pos h.hm h.hD
    exact mul_lt_mul i1 hη.le hη0 (by linarith)
  have e4 : 2 * 2 * (t - W3) ≤ 2 * (1 - pi ^ 3) * (t - W3) := mul_le_mul_of_nonneg_right (by linarith) hY.le
  linarith

/-- `K < 4` -/
theorem KD.K4 (k : KD) (hx : k.x3 < k.x2) : k.K < 4 := by
  by_contra h1; push Not at h1
  have h2 : 4 ≤ 4 * k.pi ^ 2 := h1
  have h3 := (k.types hx).2.2.2.2.2.2.2
  have hp : k.pi ≤ -1 := by
    by_contra h4; push Not at h4
    nlinarith
  rcases lt_or_gt_of_ne k.hT with hT | hT
  · obtain ⟨s, z, hR⟩ := (k.prn hx hT).rd hp (by linarith [k.kz3])
    exact hR.false
  · exact (k.prp hx hT).flip hp (by linarith [k.kz3])

/-- **THE CHART DOMAIN** -/
theorem chart_dom : ChartDom := chart_dom_of KD.K4

end KS

#print axioms KS.KD.K4
#print axioms KS.chart_dom
