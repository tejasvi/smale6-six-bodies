import RealKit
import R32_mmmm_N00_e9cbf71a1a5f
import R32_mmmm_N01_bfbf738e6d21
import R32_mmmm_H00_f4d0a254fcd6
import R32_mmmm_H01_ee2809f3ed3c
import R32_mmmm_H02_69bb2034e99a
import R32_mmmm_H03_24e8a62ae6a3
import R32_mmmm_H04_954f22f0f1b9
import R32_mmmm_H05_964a17b380a0
import R32_mmmm_H06_fc24628b16f4
import R32_mmmm_H07_c3fedd8f3c14
import R32_mmmm_Q00_3ca3f6dacfc6
import R32_mmmm_Q01_9e6044a76c3d
import R32_mmmm_Q02_d92e6e10adc9
import R32_mmmm_Q03_ae544dbde32b
import R32_mmmm_Q04_dccebae423a7
import R32_mmmm_Q05_0b4d4c0dcae9
import R32_mmmm_Q06_356e3266b800
import R32_mmmm_Q07_59825b58a92a
noncomputable section

set_option autoImplicit false
set_option linter.unusedVariables false

/-! # ClsR_mmmm (INPUT 32): the real class s2 = t2 = -1, s3 = t3 = -1, 10 boxes in (T, v), 8 in (x, r) -/

namespace P32F
open P32T P32L

theorem near_mmmm_0 {q : TL ℝ} (hQ : InC q) (hc : InB (clB (-1) (-1) (-1) (-1)) (cls q)) (hb : InB R32_mmmm_N00_e9cbf71a1a5f.D.bl (oP q)) (hU : Uq q)
    (hT0 : ((-65971159040 : ℤ) : ℝ) / 2^40 ≤ q.T) (hT1 : q.T ≤ ((65971159040 : ℤ) : ℝ) / 2^40) (hv0 : ((0 : ℤ) : ℝ) / 2^40 ≤ q.v) (hv1 : q.v ≤ ((28587327488 : ℤ) : ℝ) / 2^40) {x r : ℝ} (hx : x * x = q.v) (hS : r * x = q.S) (hr : 0 < r)
    (ha : ((1504 : ℕ) : ℝ) ≤ 8192 * r^2) (hb2 : 8192 * r^2 ≤ ((2038 : ℕ) : ℝ)) : NearFact q := by
  have r0 : ((471116808192 : ℤ) : ℝ) / 2^40 ≤ r := r_lo hr ha (by norm_num) (by norm_num)
  have r1 : r ≤ ((548412588032 : ℤ) : ℝ) / 2^40 := r_hi hr hb2 (by norm_num) (by norm_num)
  rcases le_total x 0 with hx0 | hx0
  · have x0 : ((-177291132928 : ℤ) : ℝ) / 2^40 ≤ x := x_lo' hx hx0 (by norm_num) hv1 (by norm_num)
    have x1 : x ≤ ((0 : ℤ) : ℝ) / 2^40 := x_hi' hx hx0 (by norm_num) hv0 (by norm_num)
    rcases le_total x (((-88645566464 : ℤ) : ℝ) / 2^40) with c1 | c1
    · exact leafQ R32_mmmm_Q00_3ca3f6dacfc6.ok (by rfl) hQ hc hb hU hx hS (by decide +kernel) x0 c1 r0 r1
    · exact leafQ R32_mmmm_Q01_9e6044a76c3d.ok (by rfl) hQ hc hb hU hx hS (by decide +kernel) c1 x1 r0 r1
  · have x0 : ((0 : ℤ) : ℝ) / 2^40 ≤ x := x_lo hx hx0 (by norm_num) hv0 (by norm_num)
    have x1 : x ≤ ((177291132928 : ℤ) : ℝ) / 2^40 := x_hi hx hx0 (by norm_num) hv1 (by norm_num)
    rcases le_total x (((88645566464 : ℤ) : ℝ) / 2^40) with c1 | c1
    · exact leafQ R32_mmmm_Q02_d92e6e10adc9.ok (by rfl) hQ hc hb hU hx hS (by decide +kernel) x0 c1 r0 r1
    · exact leafQ R32_mmmm_Q03_ae544dbde32b.ok (by rfl) hQ hc hb hU hx hS (by decide +kernel) c1 x1 r0 r1

theorem near_mmmm_1 {q : TL ℝ} (hQ : InC q) (hc : InB (clB (-1) (-1) (-1) (-1)) (cls q)) (hb : InB R32_mmmm_N01_bfbf738e6d21.D.bl (oP q)) (hU : Uq q)
    (hT0 : ((-65971159040 : ℤ) : ℝ) / 2^40 ≤ q.T) (hT1 : q.T ≤ ((65971159040 : ℤ) : ℝ) / 2^40) (hv0 : ((28587327488 : ℤ) : ℝ) / 2^40 ≤ q.v) (hv1 : q.v ≤ ((57174654976 : ℤ) : ℝ) / 2^40) {x r : ℝ} (hx : x * x = q.v) (hS : r * x = q.S) (hr : 0 < r)
    (ha : ((913 : ℕ) : ℝ) ≤ 8192 * r^2) (hb2 : 8192 * r^2 ≤ ((2021 : ℕ) : ℝ)) : NearFact q := by
  have r0 : ((367062417408 : ℤ) : ℝ) / 2^40 ≤ r := r_lo hr ha (by norm_num) (by norm_num)
  have r1 : r ≤ ((546120400896 : ℤ) : ℝ) / 2^40 := r_hi hr hb2 (by norm_num) (by norm_num)
  rcases le_total x 0 with hx0 | hx0
  · have x0 : ((-250728153088 : ℤ) : ℝ) / 2^40 ≤ x := x_lo' hx hx0 (by norm_num) hv1 (by norm_num)
    have x1 : x ≤ ((-177290084352 : ℤ) : ℝ) / 2^40 := x_hi' hx hx0 (by norm_num) hv0 (by norm_num)
    rcases le_total r (((456591933440 : ℤ) : ℝ) / 2^40) with c1 | c1
    · exact leafQ R32_mmmm_Q04_dccebae423a7.ok (by rfl) hQ hc hb hU hx hS (by decide +kernel) x0 x1 r0 c1
    · exact leafQ R32_mmmm_Q05_0b4d4c0dcae9.ok (by rfl) hQ hc hb hU hx hS (by decide +kernel) x0 x1 c1 r1
  · have x0 : ((177290084352 : ℤ) : ℝ) / 2^40 ≤ x := x_lo hx hx0 (by norm_num) hv0 (by norm_num)
    have x1 : x ≤ ((250728153088 : ℤ) : ℝ) / 2^40 := x_hi hx hx0 (by norm_num) hv1 (by norm_num)
    rcases le_total r (((456591933440 : ℤ) : ℝ) / 2^40) with c1 | c1
    · exact leafQ R32_mmmm_Q06_356e3266b800.ok (by rfl) hQ hc hb hU hx hS (by decide +kernel) x0 x1 r0 c1
    · exact leafQ R32_mmmm_Q07_59825b58a92a.ok (by rfl) hQ hc hb hU hx hS (by decide +kernel) x0 x1 c1 r1

theorem clsR_mmmm {q : TL ℝ} (hQ : InC q) (h2 : q.s2c = -1) (h3 : q.s3c = -1) (h4 : q.t2c = -1) (h5 : q.t3c = -1) (hv : q.v ≤ 27263/524288) : GoalAt q := by
  have hc : InB (clB (-1) (-1) (-1) (-1)) (cls q) := inB_sg (-1) (-1) (-1) (-1) h2 h3 h4 h5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e2 : q.s2c = q.t2c := h2.trans h4.symm
  have e3 : q.s3c = q.t3c := h3.trans h5.symm
  have hT0 := T_lo hQ
  have hT1 := T_hi hQ
  have hv0 := v_lo hQ
  have hv1 := v_mid hv
  rcases le_total q.T (((-219902115840 : ℤ) : ℝ) / 2^40) with c1 | c1
  · rcases le_total q.T (((-549755813888 : ℤ) : ℝ) / 2^40) with c2 | c2
    · exact leafH R32_mmmm_H00_f4d0a254fcd6.okP R32_mmmm_H00_f4d0a254fcd6.okW hQ e2 e3 hc (by decide +kernel) hT0 c2 hv0 hv1 (geo_neg hQ (by norm_num) c2 hv1 (by norm_num))
    · exact leafH R32_mmmm_H01_ee2809f3ed3c.okP R32_mmmm_H01_ee2809f3ed3c.okW hQ e2 e3 hc (by decide +kernel) c2 c1 hv0 hv1 (geo_neg hQ (by norm_num) c1 hv1 (by norm_num))
  · rcases le_total q.T (((65971159040 : ℤ) : ℝ) / 2^40) with c3 | c3
    · rcases le_total q.T (((-65971159040 : ℤ) : ℝ) / 2^40) with c4 | c4
      · rcases le_total q.v (((28587327488 : ℤ) : ℝ) / 2^40) with c5 | c5
        · exact leafH R32_mmmm_H02_69bb2034e99a.okP R32_mmmm_H02_69bb2034e99a.okW hQ e2 e3 hc (by decide +kernel) c1 c4 hv0 c5 (geo_neg hQ (by norm_num) c4 c5 (by norm_num))
        · exact leafH R32_mmmm_H03_24e8a62ae6a3.okP R32_mmmm_H03_24e8a62ae6a3.okW hQ e2 e3 hc (by decide +kernel) c1 c4 c5 hv1 (geo_neg hQ (by norm_num) c4 hv1 (by norm_num))
      · rcases le_total q.v (((28587327488 : ℤ) : ℝ) / 2^40) with c6 | c6
        · exact leafN R32_mmmm_N00_e9cbf71a1a5f.okP R32_mmmm_N00_e9cbf71a1a5f.okW hQ e2 e3 hv hc (by decide +kernel) c4 c3 hv0 c6 (by norm_num) (fun hb hU x r hx hS hr ha hb2 => near_mmmm_0 hQ hc hb hU c4 c3 hv0 c6 hx hS hr ha hb2)
        · exact leafN R32_mmmm_N01_bfbf738e6d21.okP R32_mmmm_N01_bfbf738e6d21.okW hQ e2 e3 hv hc (by decide +kernel) c4 c3 c6 hv1 (by norm_num) (fun hb hU x r hx hS hr ha hb2 => near_mmmm_1 hQ hc hb hU c4 c3 c6 hv1 hx hS hr ha hb2)
    · rcases le_total q.T (((219902115840 : ℤ) : ℝ) / 2^40) with c7 | c7
      · rcases le_total q.v (((28587327488 : ℤ) : ℝ) / 2^40) with c8 | c8
        · exact leafH R32_mmmm_H04_954f22f0f1b9.okP R32_mmmm_H04_954f22f0f1b9.okW hQ e2 e3 hc (by decide +kernel) c3 c7 hv0 c8 (geo_pos hQ (by norm_num) c3 c8 (by norm_num))
        · exact leafH R32_mmmm_H05_964a17b380a0.okP R32_mmmm_H05_964a17b380a0.okW hQ e2 e3 hc (by decide +kernel) c3 c7 c8 hv1 (geo_pos hQ (by norm_num) c3 hv1 (by norm_num))
      · rcases le_total q.T (((549755813888 : ℤ) : ℝ) / 2^40) with c9 | c9
        · exact leafH R32_mmmm_H06_fc24628b16f4.okP R32_mmmm_H06_fc24628b16f4.okW hQ e2 e3 hc (by decide +kernel) c7 c9 hv0 hv1 (geo_pos hQ (by norm_num) c7 hv1 (by norm_num))
        · exact leafH R32_mmmm_H07_c3fedd8f3c14.okP R32_mmmm_H07_c3fedd8f3c14.okW hQ e2 e3 hc (by decide +kernel) c9 hT1 hv0 hv1 (geo_pos hQ (by norm_num) c9 hv1 (by norm_num))

end P32F

#print axioms P32F.clsR_mmmm
