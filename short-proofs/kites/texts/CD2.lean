import CD1
import KR

set_option autoImplicit false

/-!
# CD2.lean: `ChartDom` from `K < 4`
-/

namespace KS

/-- the kite in the frame `T = -t < 0` for both signs of `T`: the same `a_j`, `b_j / T` -/
theorem KD.frame (k : KD) (hx : k.x3 < k.x2) : ∃ t b2 b3 x2 x3 W2 W3 : ℝ, Pr k.m k.n k.pi k.g t k.u k.v k.a2 b2 k.a3 b3 x2 x3 W2 W3 ∧
    t ^ 2 = k.T ^ 2 ∧ b2 / (t * k.a2) = k.ta ∧ b3 / (t * k.a3) = k.tb ∧ b2 ^ 2 = k.b2 ^ 2 := by
  rcases lt_or_gt_of_ne k.hT with hT | hT
  · refine ⟨_, _, _, _, _, _, _, k.prn hx hT, by ring, ?_, ?_, by ring⟩
    · unfold KD.ta; rw [neg_mul, neg_div_neg_eq]
    · unfold KD.tb; rw [neg_mul, neg_div_neg_eq]
  · exact ⟨_, _, _, _, _, _, _, k.prp hx hT, rfl, rfl, rfl, rfl⟩

/-- THE CHART DOMAIN, from `K < 4` -/
theorem chart_dom_of (hK : ∀ k : KD, k.x3 < k.x2 → k.K < 4) : ChartDom := by
  intro k hx
  have hK4 := hK k hx
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, _⟩ := k.types hx
  obtain ⟨t, b2, b3, x2, x3, W2, W3, h, e1, e2, e3, e4⟩ := k.frame hx
  have hK4' : 4 * k.pi ^ 2 < 4 := hK4
  obtain ⟨r1, r2, r3, r4, r5⟩ := h.rng hK4'
  rw [e1] at r1
  rw [e2] at r2 r5
  rw [e3] at r3 r4
  rw [e4] at r5
  have hS : 0 ≤ k.a2 ^ 2 + k.b2 ^ 2 := by positivity
  have hp2 : k.pp ^ 2 = k.a2 ^ 2 + k.b2 ^ 2 := Real.sq_sqrt hS
  have hp0 : 0 < k.pp := Real.sqrt_pos.mpr (by positivity)
  refine ⟨⟨hx, h1, h2, h3, h4, h5, h6, h7, hK4⟩, r1, r2, r3, r4, fun hp => r5 ?_, fun hp => ?_⟩
  · rw [← hp2]; nlinarith
  · have hr0 : 0 < 1 - 3 * k.tb := by linarith
    set r : ℝ := (1 - 3 * k.tb) ^ (1 / 3 : ℝ) with hr
    have hr1 : 0 < r := Real.rpow_pos_of_pos hr0 _
    have hr3 : r ^ 3 = 1 - 3 * k.tb := by
      rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; norm_num
    have hr2 : k.rs2 = r ^ 2 := by
      unfold KD.rs2; rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; norm_num
    have := h.dkr hK4' hp0 hp (by rw [hp2, e4]) hr1 (by rw [e3]; exact hr3)
    rw [e4] at this
    unfold KD.dk
    rw [hr2]
    exact ⟨by linarith [this.1], this.2⟩

end KS
