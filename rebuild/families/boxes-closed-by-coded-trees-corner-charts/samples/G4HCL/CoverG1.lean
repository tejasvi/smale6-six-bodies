import G4HCL.CoverG0
import G4HCL.DomKG1
import G4HCL.G1KCAoaNoK
import G4HCL.G1KCWoaNoK
import G4HCL.G1CRoaNoK
import G4HCL.G1CQoaNoK

set_option autoImplicit false
set_option maxHeartbeats 400000

/-!
`G4HCL.CoverG1` (gb4hCL1, 2026-12-10, hand-written): the G1 part of the A-side cover of NoKP_CplxPos 0 (1/8) 0 (1/16)
(gbipbnd4hC notes/COVER_SPEC_v1.txt, sections 1 and 3): every parent point with g = cpG A1 s >= 13/20 is handled by
  * |P| < 2 sg k (p'' = P / (sg k), |p''| < 2):
      - corner y <= 1/32, |p''| <= 1/8: G1_CQo when 8 y <= |p''|, else G1_CRo (om = p'' / y, |om| < 8);
      - else G1_KCAo off the three discs, ZPartG1 kgF_j on the discs (pending: Z charts, gb4hCLZ);
  * |P| >= 2 sg k (p = P / sg, |p| >= 2 k): G1_KCWo when |p| <= 1/16, else KWdPartG1 (pending: G1_KCWdo + fold tube, t102s1).
The A1 conjunct of every G1 domain (ag1G y ^ 2 k ^ 9 <= 1/512) is LEMMA S: ag1G y <= sg ^ 3, so g^2 k^9 <= sg^6 k^9 = A1^3.
-/

namespace G4HCL.CoverG1

open Smale6AllMasses.CaseIpB2.SliceSemV1
open Smale6AllMasses.CaseIpB2.SliceChartV1
open G4HCL.AngleGeom
open G4HCL.CoverG0

/-- the G1 seam bound used by the cover: y <= 149/1000 (gb4hCLZ 12-11: the G1 Z boxes stop at floor(3 SC/20)/SC < 3/20). -/
theorem angH_149 : angH (149 / 1000) ≤ (13 / 20 : ℝ) := by
  unfold angH; norm_num

/-- y = 0 gives sg^3 = 1. -/
theorem ag1Sg3_zero (k : ℝ) (hk : 0 ≤ k) : ag1Sg3 0 k = 1 := by
  have hG : ag1G 0 = 1 := by unfold ag1G ag1Deni; norm_num
  have hD : ag1Disc 0 k = (1 + k ^ 3) ^ 2 := by unfold ag1Disc; rw [hG]; ring
  have hk3 : 0 ≤ k ^ 3 := by positivity
  unfold ag1Sg3
  rw [hD, Real.sqrt_sq (by linarith), hG]
  have e2 : (1 - k ^ 3) + (1 + k ^ 3) = 2 := by ring
  rw [e2]; norm_num

/-- LEMMA S (chart form): g <= sg^3 = ag1Sg3 y k when 0 <= g <= 1 and 0 <= k^3 < 1. -/
theorem ag1G_le_Sg3 (y k : ℝ) (hG0 : 0 ≤ ag1G y) (hG1 : ag1G y ≤ 1) (hk : 0 ≤ k) (hk1 : k ^ 3 < 1) :
    ag1G y ≤ ag1Sg3 y k := by
  have hd0 : 0 ≤ k ^ 3 := by positivity
  have hD : ag1Disc y k ≤ (1 + k ^ 3) ^ 2 := by
    unfold ag1Disc
    have h1 : ag1G y ^ 2 ≤ 1 := by nlinarith
    have h2 : ag1G y ^ 2 * k ^ 3 ≤ 1 * k ^ 3 := mul_le_mul_of_nonneg_right h1 hd0
    nlinarith
  have hS : Real.sqrt (ag1Disc y k) ≤ 1 + k ^ 3 := by
    calc Real.sqrt (ag1Disc y k) ≤ Real.sqrt ((1 + k ^ 3) ^ 2) := Real.sqrt_le_sqrt hD
      _ = 1 + k ^ 3 := Real.sqrt_sq (by linarith)
  have hS0 : 0 ≤ Real.sqrt (ag1Disc y k) := Real.sqrt_nonneg _
  have hW0 : 0 < (1 - k ^ 3) + Real.sqrt (ag1Disc y k) := by linarith
  unfold ag1Sg3
  rw [mul_one_div, le_div_iff₀ hW0]
  have h3 : ag1G y * ((1 - k ^ 3) + Real.sqrt (ag1Disc y k)) ≤ ag1G y * 2 :=
    mul_le_mul_of_nonneg_left (by linarith) hG0
  linarith

/-- the A1 conjunct of the G1 domains at a parent point (A1 <= 1/8). -/
theorem g1_A1_conj (A1 y k sg : ℝ) (hA : 0 < A1) (hA8 : A1 ≤ 1 / 8) (hy : 0 ≤ y) (hy5 : y ≤ 1 / 5) (hk : 0 < k)
    (hk1 : k ^ 3 < 1) (hsg3 : sg ^ 3 = ag1Sg3 y k) (hA1e : A1 = sg ^ 2 * k ^ 3) :
    ag1G y ^ 2 * k ^ 9 ≤ 1 / 512 := by
  have hG0 : 0 < ag1G y := G4HCL.DomKG1.ag1G_pos hy hy5
  have hG1 : ag1G y ≤ 1 := by nlinarith [ag1_G_sq_add_H_sq y, sq_nonneg (ag1H y)]
  have hS : ag1G y ≤ sg ^ 3 := by rw [hsg3]; exact ag1G_le_Sg3 y k hG0.le hG1 hk.le hk1
  have h1 : ag1G y ^ 2 ≤ (sg ^ 3) ^ 2 := pow_le_pow_left₀ hG0.le hS 2
  have h2 : (sg ^ 3) ^ 2 * k ^ 9 = A1 ^ 3 := by rw [hA1e]; ring
  have h3 : A1 ^ 3 ≤ (1 / 8) ^ 3 := pow_le_pow_left₀ hA.le hA8 3
  have hk9 : 0 ≤ k ^ 9 := by positivity
  calc ag1G y ^ 2 * k ^ 9 ≤ (sg ^ 3) ^ 2 * k ^ 9 := mul_le_mul_of_nonneg_right h1 hk9
    _ = A1 ^ 3 := h2
    _ ≤ (1 / 8) ^ 3 := h3
    _ = 1 / 512 := by norm_num

/-! ## chart coordinates of P, Q -/

theorem mk1_kca (P Q : ℂ) (sg k : ℝ) (hsg : 0 < sg) (hk : 0 < k) :
    ∃ pw qb : ℂ, P = (sg : ℂ) * pw * (k : ℂ) ∧ Q = qb * (k : ℂ) ∧ ‖pw‖ * (sg * k) = ‖P‖ := by
  have hsc : (sg : ℂ) ≠ 0 := by exact_mod_cast hsg.ne'
  have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  refine ⟨P / ((sg : ℂ) * (k : ℂ)), Q / (k : ℂ), by field_simp, by field_simp, ?_⟩
  rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hsg.le, Real.norm_of_nonneg hk.le]
  field_simp

theorem mk1_kcw (P Q : ℂ) (sg : ℝ) (hsg : 0 < sg) (hP0 : P ≠ 0) :
    ∃ pw qb : ℂ, P = (sg : ℂ) * pw ∧ Q = qb * pw ∧ ‖pw‖ * sg = ‖P‖ ∧ pw ≠ 0 := by
  have hsc : (sg : ℂ) ≠ 0 := by exact_mod_cast hsg.ne'
  have hpw : P / (sg : ℂ) ≠ 0 := div_ne_zero hP0 hsc
  refine ⟨P / (sg : ℂ), Q / (P / (sg : ℂ)), by field_simp, ?_, ?_, hpw⟩
  · rw [div_mul_cancel₀ _ hpw]
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hsg.le]
    field_simp

/-! ## the pending G1 parts, stated in parent form plus G1 chart facts -/

/-- the Z discs of G1 (gbipbnd4hC's G1 Z charts; Lean: gb4hCLZ). -/
def ZPartG1 (e : ℂ) : Prop :=
  ∀ (A1 s A3 : ℝ) (P Q : ℂ) (y k sg : ℝ) (pw : ℂ), ParentPt A1 s A3 P Q →
    0 < y → y ≤ 149 / 1000 → 0 < k → k ≤ 37 / 64 → 0 < sg → sg < 1 → sg ^ 3 = ag1Sg3 y k → 0 ≤ ag1Disc y k →
    A1 = sg ^ 2 * k ^ 3 → chartW_CplxPos A1 s = ag1Wre y k →
    1 / chartPt_CplxPos A1 s = ag1V y * (1 / (sg : ℂ)) →
    P = (sg : ℂ) * pw * (k : ℂ) → ‖(kgC2 : ℂ) * pw - e * kgM1 y‖ < 9 / 100 →
    Not (KSysI A1 A3 (chartPt_CplxPos A1 s) P Q)

/-- the G1 KCWdo part, 1/16 < |p| (t102s1's G1_KCWdo with the fold tube on gbipbnd5h1's cfold kit). -/
def KWdPartG1 : Prop :=
  ∀ (A1 s A3 : ℝ) (P Q : ℂ) (y k sg : ℝ) (pw : ℂ), ParentPt A1 s A3 P Q →
    0 < y → y ≤ 149 / 1000 → 0 < k → k ≤ 37 / 64 → 0 < sg → sg < 1 → sg ^ 3 = ag1Sg3 y k → 0 ≤ ag1Disc y k →
    A1 = sg ^ 2 * k ^ 3 → chartW_CplxPos A1 s = ag1Wre y k →
    1 / chartPt_CplxPos A1 s = ag1V y * (1 / (sg : ℂ)) →
    P = (sg : ℂ) * pw → 1 / 16 < ‖pw‖ → 4 * k ^ 2 ≤ ‖pw‖ ^ 2 → ag1G y ^ 2 * k ^ 9 ≤ 1 / 512 →
    Not (KSysI A1 A3 (chartPt_CplxPos A1 s) P Q)

/-! ## the G1 cover -/

theorem cover_G1 (hRA : G4HCL.G1KCAoaNoK.RegionG1KCAoa) (hRW : G4HCL.G1KCWoaNoK.RegionG1KCWoa)
    (hRR : G4HCL.G1CRoaNoK.RegionG1CRoa) (hRQ : G4HCL.G1CQoaNoK.RegionG1CQoa)
    (hKWd : KWdPartG1) (hZ0 : ZPartG1 kgF0) (hZ1 : ZPartG1 kgF1) (hZ2 : ZPartG1 kgF2)
    (A1 s A3 : ℝ) (P Q : ℂ) (hpt : ParentPt A1 s A3 P Q) (hg : 13 / 20 ≤ cpG A1 s) :
    Not (KSysI A1 A3 (chartPt_CplxPos A1 s) P Q) := by
  have hpt' : ParentPt A1 s A3 P Q := hpt
  obtain ⟨hA, hA8, hs0, hs16, hA3, hW, hP, hQ0, hQ3⟩ := hpt
  have hA1 : A1 < 1 := by linarith
  have hs1 : s < 1 := by linarith
  have hgH : angH (149 / 1000) ≤ cpG A1 s := le_trans angH_149 hg
  obtain ⟨y, k, sg, hy, hy3, hk, hk3, hsg, hsg1, hsg3, hdisc, hA1e, hWe, hu⟩ :=
    g1_chart hA hA1 hs0 hs1 (by norm_num : (0 : ℝ) ≤ 149 / 1000) (by norm_num : (149 / 1000 : ℝ) ≤ 1 / 2) hgH
  have hy320 : y ≤ 3 / 20 := by linarith
  have hy0 : 0 < y := by
    rcases eq_or_lt_of_le hy with h | h
    · exfalso
      rw [← h, ag1Sg3_zero k hk.le] at hsg3
      have : sg ^ 3 < 1 := pow_lt_one₀ hsg.le hsg1 (by norm_num)
      linarith
    · exact h
  have hd : cpTas A1 s ≤ 23 / 128 := by
    unfold cpTas
    have : A1 * (1 - s) ≤ 1 / 8 * 1 := mul_le_mul hA8 (by linarith) (by linarith) (by norm_num)
    nlinarith
  have hk23 : k ^ 3 ≤ 23 / 128 := by rw [hk3]; exact hd
  have hk2 : k ≤ 37 / 64 := by
    have : k ^ 3 ≤ (37 / 64 : ℝ) ^ 3 := by norm_num; linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) this
  have hA1c : ag1G y ^ 2 * k ^ 9 ≤ 1 / 512 :=
    g1_A1_conj A1 y k sg hA hA8 hy (by linarith) hk (by linarith) hsg3 hA1e
  by_cases hA_ : ‖P‖ < 2 * (sg * k)
  · obtain ⟨pw, qb, hPe, hQe, hn⟩ := mk1_kca P Q sg k hsg hk
    have hpos : 0 < sg * k := mul_pos hsg hk
    have hpw2 : ‖pw‖ ≤ 2 := by
      have : ‖pw‖ * (sg * k) < 2 * (sg * k) := by rw [hn]; linarith
      exact le_of_lt (lt_of_mul_lt_mul_right this hpos.le)
    by_cases hC : y ≤ 1 / 32 ∧ 64 * ‖pw‖ ^ 2 ≤ 1
    · obtain ⟨hy32, hp8⟩ := hC
      have hpw8 : ‖pw‖ ≤ 1 / 8 := by nlinarith [norm_nonneg pw]
      by_cases hQ_ : 64 * y ^ 2 ≤ ‖pw‖ ^ 2
      · exact G4HCL.G1CQoaNoK.noK_G1CQo_mixed hRQ A1 s A3 P Q y k sg pw qb hA3 hW hQ3 hy0 hy32 hk hk2 hsg hsg3 hdisc
          hA1e hWe hu hPe hQe hpw8 hQ_ hA1c
      · have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
        have hPe' : P = (sg : ℂ) * (pw / (y : ℂ)) * ((y : ℂ) * (k : ℂ)) := by rw [hPe]; field_simp
        have hnom : ‖pw / (y : ℂ)‖ = ‖pw‖ / y := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hy0.le]
        have hlt : ‖pw‖ < 8 * y :=
          lt_of_pow_lt_pow_left₀ 2 (by positivity) (by have := not_le.mp hQ_; nlinarith)
        have hom16 : ‖pw / (y : ℂ)‖ ≤ 16 := by
          rw [hnom, div_le_iff₀ hy0]; linarith
        have hsq : (‖pw‖ / y) ^ 2 * y ^ 2 = ‖pw‖ ^ 2 := by
          rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hy0.ne')]
        have hd1 : 64 * (y ^ 2 * ‖pw / (y : ℂ)‖ ^ 2) ≤ 1 := by
          rw [hnom, mul_comm (y ^ 2), hsq]; exact hp8
        exact G4HCL.G1CRoaNoK.noK_G1CRo_mixed hRR A1 s A3 P Q y k sg (pw / (y : ℂ)) qb hA3 hW hQ3 hy0 hy32 hk hk2 hsg
          hsg3 hdisc hA1e hWe hu hPe' hQe hom16 hd1 hA1c
    · have hd1 : 1 / 32 < y ∨ 1 < 64 * ‖pw‖ ^ 2 := by
        rcases not_and_or.mp hC with h | h
        · exact Or.inl (not_le.mp h)
        · exact Or.inr (not_le.mp h)
      by_cases hdom : domG1KCA y pw
      · exact G4HCL.G1KCAoaNoK.noK_G1KCAo_mixed hRA A1 s A3 P Q y k sg pw qb hA3 hW hQ3 hy0 hy320 hk hk2 hsg hsg3 hdisc
          hA1e hWe hu hPe hQe hpw2 hd1 hA1c hdom
      · unfold domG1KCA at hdom
        rcases not_and_or.mp hdom with h0 | h12
        · exact hZ0 A1 s A3 P Q y k sg pw hpt' hy0 hy3 hk hk2 hsg hsg1 hsg3 hdisc hA1e hWe hu hPe (not_le.mp h0)
        · rcases not_and_or.mp h12 with h1 | h2
          · exact hZ1 A1 s A3 P Q y k sg pw hpt' hy0 hy3 hk hk2 hsg hsg1 hsg3 hdisc hA1e hWe hu hPe (not_le.mp h1)
          · exact hZ2 A1 s A3 P Q y k sg pw hpt' hy0 hy3 hk hk2 hsg hsg1 hsg3 hdisc hA1e hWe hu hPe (not_le.mp h2)
  · have hge : 2 * (sg * k) ≤ ‖P‖ := not_lt.mp hA_
    have hP0 : P ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hge
      have : 0 < 2 * (sg * k) := by positivity
      linarith
    obtain ⟨pw, qb, hPe, hQe, hn, hpw0⟩ := mk1_kcw P Q sg hsg hP0
    have hsg0 : sg ≠ 0 := hsg.ne'
    have e1 : ‖pw‖ = ‖P‖ / sg := by rw [← hn]; field_simp
    have h2k : 2 * k ≤ ‖pw‖ := by rw [e1, le_div_iff₀ hsg]; linarith
    have hd1 : 4 * k ^ 2 ≤ ‖pw‖ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h2k 2; nlinarith
    by_cases hB_ : ‖pw‖ ≤ 1 / 16
    · exact G4HCL.G1KCWoaNoK.noK_G1KCWo_mixed hRW A1 s A3 P Q y k sg pw qb hA3 hW hQ3 hy0 hy320 hk hk2 hsg hsg3 hdisc
        hA1e hWe hu hPe hQe hB_ hd1 hA1c
    · exact hKWd A1 s A3 P Q y k sg pw hpt' hy0 hy3 hk hk2 hsg hsg1 hsg3 hdisc hA1e hWe hu hPe (not_le.mp hB_) hd1 hA1c

end G4HCL.CoverG1

#print axioms G4HCL.CoverG1.cover_G1
