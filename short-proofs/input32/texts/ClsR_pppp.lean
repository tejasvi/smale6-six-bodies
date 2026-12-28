import RealKit
import R32_pppp_N00_333abf45b489
import R32_pppp_N01_8780b5d88d71
import R32_pppp_H00_b129827759a8
import R32_pppp_H01_063836a236ff
import R32_pppp_H02_289380af15bc
import R32_pppp_H03_94c8c43350d6
import R32_pppp_H04_34822b6366e1
import R32_pppp_H05_de34c2db5c8f
import R32_pppp_H06_cff8f5263873
import R32_pppp_H07_839977627564
import R32_pppp_Q00_ed3881d804b8
import R32_pppp_Q01_6324c2b828ed
import R32_pppp_Q02_81daf38bbe51
import R32_pppp_Q03_b4fdaf03f547
import R32_pppp_Q04_6d671e6a66d7
import R32_pppp_Q05_42b9e25d9196
import R32_pppp_Q06_a948fa8bda27
import R32_pppp_Q07_8827d1c7f15e
noncomputable section

set_option autoImplicit false
set_option linter.unusedVariables false

/-! # ClsR_pppp (INPUT 32): the real class s2 = t2 = 1, s3 = t3 = 1, 10 boxes in (T, v), 8 in (x, r) -/

namespace P32F
open P32T P32L

theorem near_pppp_0 {q : TL ℝ} (hQ : InC q) (hc : InB (clB 1 1 1 1) (cls q)) (hb : InB R32_pppp_N00_333abf45b489.D.bl (oP q)) (hU : Uq q)
    (hT0 : ((-76965478400 : ℤ) : ℝ) / 2^40 ≤ q.T) (hT1 : q.T ≤ ((76965478400 : ℤ) : ℝ) / 2^40) (hv0 : ((0 : ℤ) : ℝ) / 2^40 ≤ q.v) (hv1 : q.v ≤ ((28587327488 : ℤ) : ℝ) / 2^40) {x r : ℝ} (hx : x * x = q.v) (hS : r * x = q.S) (hr : 0 < r)
    (ha : ((1758 : ℕ) : ℝ) ≤ 8192 * r^2) (hb2 : 8192 * r^2 ≤ ((2692 : ℕ) : ℝ)) : NearFact q := by
  have r0 : ((509346840576 : ℤ) : ℝ) / 2^40 ≤ r := r_lo hr ha (by norm_num) (by norm_num)
  have r1 : r ≤ ((630293790720 : ℤ) : ℝ) / 2^40 := r_hi hr hb2 (by norm_num) (by norm_num)
  rcases le_total x 0 with hx0 | hx0
  · have x0 : ((-177291132928 : ℤ) : ℝ) / 2^40 ≤ x := x_lo' hx hx0 (by norm_num) hv1 (by norm_num)
    have x1 : x ≤ ((0 : ℤ) : ℝ) / 2^40 := x_hi' hx hx0 (by norm_num) hv0 (by norm_num)
    rcases le_total x (((-88645566464 : ℤ) : ℝ) / 2^40) with c1 | c1
    · exact leafQ R32_pppp_Q00_ed3881d804b8.ok (by rfl) hQ hc hb hU hx hS (by decide +kernel) x0 c1 r0 r1
    · exact leafQ R32_pppp_Q01_6324c2b828ed.ok (by rfl) hQ hc hb hU hx hS (by decide +kernel) c1 x1 r0 r1
  · have x0 : ((0 : ℤ) : ℝ) / 2^40 ≤ x := x_lo hx hx0 (by norm_num) hv0 (by norm_num)
    have x1 : x ≤ ((177291132928 : ℤ) : ℝ) / 2^40 := x_hi hx hx0 (by norm_num) hv1 (by norm_num)
    rcases le_total x (((88645566464 : ℤ) : ℝ) / 2^40) with c1 | c1
    · exact leafQ R32_pppp_Q02_81daf38bbe51.ok (by rfl) hQ hc hb hU hx hS (by decide +kernel) x0 c1 r0 r1
    · exact leafQ R32_pppp_Q03_b4fdaf03f547.ok (by rfl) hQ hc hb hU hx hS (by decide +kernel) c1 x1 r0 r1

theorem near_pppp_1 {q : TL ℝ} (hQ : InC q) (hc : InB (clB 1 1 1 1) (cls q)) (hb : InB R32_pppp_N01_8780b5d88d71.D.bl (oP q)) (hU : Uq q)
    (hT0 : ((-76965478400 : ℤ) : ℝ) / 2^40 ≤ q.T) (hT1 : q.T ≤ ((76965478400 : ℤ) : ℝ) / 2^40) (hv0 : ((28587327488 : ℤ) : ℝ) / 2^40 ≤ q.v) (hv1 : q.v ≤ ((57174654976 : ℤ) : ℝ) / 2^40) {x r : ℝ} (hx : x * x = q.v) (hS : r * x = q.S) (hr : 0 < r)
    (ha : ((1051 : ℕ) : ℝ) ≤ 8192 * r^2) (hb2 : 8192 * r^2 ≤ ((2632 : ℕ) : ℝ)) : NearFact q := by
  have r0 : ((393827319808 : ℤ) : ℝ) / 2^40 ≤ r := r_lo hr ha (by norm_num) (by norm_num)
  have r1 : r ≤ ((623229534208 : ℤ) : ℝ) / 2^40 := r_hi hr hb2 (by norm_num) (by norm_num)
  rcases le_total x 0 with hx0 | hx0
  · have x0 : ((-250728153088 : ℤ) : ℝ) / 2^40 ≤ x := x_lo' hx hx0 (by norm_num) hv1 (by norm_num)
    have x1 : x ≤ ((-177290084352 : ℤ) : ℝ) / 2^40 := x_hi' hx hx0 (by norm_num) hv0 (by norm_num)
    rcases le_total r (((508527902720 : ℤ) : ℝ) / 2^40) with c1 | c1
    · exact leafQ R32_pppp_Q04_6d671e6a66d7.ok (by rfl) hQ hc hb hU hx hS (by decide +kernel) x0 x1 r0 c1
    · exact leafQ R32_pppp_Q05_42b9e25d9196.ok (by rfl) hQ hc hb hU hx hS (by decide +kernel) x0 x1 c1 r1
  · have x0 : ((177290084352 : ℤ) : ℝ) / 2^40 ≤ x := x_lo hx hx0 (by norm_num) hv0 (by norm_num)
    have x1 : x ≤ ((250728153088 : ℤ) : ℝ) / 2^40 := x_hi hx hx0 (by norm_num) hv1 (by norm_num)
    rcases le_total r (((508527902720 : ℤ) : ℝ) / 2^40) with c1 | c1
    · exact leafQ R32_pppp_Q06_a948fa8bda27.ok (by rfl) hQ hc hb hU hx hS (by decide +kernel) x0 x1 r0 c1
    · exact leafQ R32_pppp_Q07_8827d1c7f15e.ok (by rfl) hQ hc hb hU hx hS (by decide +kernel) x0 x1 c1 r1

theorem clsR_pppp {q : TL ℝ} (hQ : InC q) (h2 : q.s2c = 1) (h3 : q.s3c = 1) (h4 : q.t2c = 1) (h5 : q.t3c = 1) (hv : q.v ≤ 27263/524288) : GoalAt q := by
  have hc : InB (clB 1 1 1 1) (cls q) := inB_sg 1 1 1 1 h2 h3 h4 h5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e2 : q.s2c = q.t2c := h2.trans h4.symm
  have e3 : q.s3c = q.t3c := h3.trans h5.symm
  have hT0 := T_lo hQ
  have hT1 := T_hi hQ
  have hv0 := v_lo hQ
  have hv1 := v_mid hv
  rcases le_total q.T (((-219902115840 : ℤ) : ℝ) / 2^40) with c1 | c1
  · rcases le_total q.T (((-549755813888 : ℤ) : ℝ) / 2^40) with c2 | c2
    · exact leafH R32_pppp_H00_b129827759a8.okP R32_pppp_H00_b129827759a8.okW hQ e2 e3 hc (by decide +kernel) hT0 c2 hv0 hv1 (geo_neg hQ (by norm_num) c2 hv1 (by norm_num))
    · exact leafH R32_pppp_H01_063836a236ff.okP R32_pppp_H01_063836a236ff.okW hQ e2 e3 hc (by decide +kernel) c2 c1 hv0 hv1 (geo_neg hQ (by norm_num) c1 hv1 (by norm_num))
  · rcases le_total q.T (((76965478400 : ℤ) : ℝ) / 2^40) with c3 | c3
    · rcases le_total q.T (((-76965478400 : ℤ) : ℝ) / 2^40) with c4 | c4
      · rcases le_total q.v (((28587327488 : ℤ) : ℝ) / 2^40) with c5 | c5
        · exact leafH R32_pppp_H02_289380af15bc.okP R32_pppp_H02_289380af15bc.okW hQ e2 e3 hc (by decide +kernel) c1 c4 hv0 c5 (geo_neg hQ (by norm_num) c4 c5 (by norm_num))
        · exact leafH R32_pppp_H03_94c8c43350d6.okP R32_pppp_H03_94c8c43350d6.okW hQ e2 e3 hc (by decide +kernel) c1 c4 c5 hv1 (geo_neg hQ (by norm_num) c4 hv1 (by norm_num))
      · rcases le_total q.v (((28587327488 : ℤ) : ℝ) / 2^40) with c6 | c6
        · exact leafN R32_pppp_N00_333abf45b489.okP R32_pppp_N00_333abf45b489.okW hQ e2 e3 hv hc (by decide +kernel) c4 c3 hv0 c6 (by norm_num) (fun hb hU x r hx hS hr ha hb2 => near_pppp_0 hQ hc hb hU c4 c3 hv0 c6 hx hS hr ha hb2)
        · exact leafN R32_pppp_N01_8780b5d88d71.okP R32_pppp_N01_8780b5d88d71.okW hQ e2 e3 hv hc (by decide +kernel) c4 c3 c6 hv1 (by norm_num) (fun hb hU x r hx hS hr ha hb2 => near_pppp_1 hQ hc hb hU c4 c3 c6 hv1 hx hS hr ha hb2)
    · rcases le_total q.T (((219902115840 : ℤ) : ℝ) / 2^40) with c7 | c7
      · rcases le_total q.v (((28587327488 : ℤ) : ℝ) / 2^40) with c8 | c8
        · exact leafH R32_pppp_H04_34822b6366e1.okP R32_pppp_H04_34822b6366e1.okW hQ e2 e3 hc (by decide +kernel) c3 c7 hv0 c8 (geo_pos hQ (by norm_num) c3 c8 (by norm_num))
        · exact leafH R32_pppp_H05_de34c2db5c8f.okP R32_pppp_H05_de34c2db5c8f.okW hQ e2 e3 hc (by decide +kernel) c3 c7 c8 hv1 (geo_pos hQ (by norm_num) c3 hv1 (by norm_num))
      · rcases le_total q.T (((549755813888 : ℤ) : ℝ) / 2^40) with c9 | c9
        · exact leafH R32_pppp_H06_cff8f5263873.okP R32_pppp_H06_cff8f5263873.okW hQ e2 e3 hc (by decide +kernel) c7 c9 hv0 hv1 (geo_pos hQ (by norm_num) c7 hv1 (by norm_num))
        · exact leafH R32_pppp_H07_839977627564.okP R32_pppp_H07_839977627564.okW hQ e2 e3 hc (by decide +kernel) c9 hT1 hv0 hv1 (geo_pos hQ (by norm_num) c9 hv1 (by norm_num))

end P32F

#print axioms P32F.clsR_pppp
