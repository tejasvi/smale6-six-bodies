import RealKit
import R32_pmpm_N00_cde696282866
import R32_pmpm_N01_4d2df27db36b
import R32_pmpm_N02_a456acb66979
import R32_pmpm_N03_0dcc575070ac
import R32_pmpm_N04_3810cd40f544
import R32_pmpm_N05_2199b0125f4d
import R32_pmpm_H00_b4f1657a114c
import R32_pmpm_H01_0fc666c47a2b
import R32_pmpm_H02_4924aa5996c0
import R32_pmpm_H03_40f5260d2d83
import R32_pmpm_H04_bef71f5a8ed2
import R32_pmpm_H05_4f59d3eed0ea
import R32_pmpm_H06_03d559239ea7
import R32_pmpm_H07_1a2cc8a6b85c
import R32_pmpm_H08_9ba941ce6dbb
import R32_pmpm_H09_e54aea1fe97b
import R32_pmpm_H10_378af88d1746
import R32_pmpm_H11_1620ae4b8e12
import R32_pmpm_Q00_0014ed6039d5
import R32_pmpm_Q01_c8c19cfc99b6
import R32_pmpm_Q02_04a54dd58f8a
import R32_pmpm_Q03_51e9e6c84017
import R32_pmpm_Q04_06031671ceba
import R32_pmpm_Q05_6a250a249e7b
import R32_pmpm_Q06_4fb376ef311d
import R32_pmpm_Q07_d709bf082530
import R32_pmpm_Q08_2155de050364
import R32_pmpm_Q09_37495af8b1f3
import R32_pmpm_Q10_211b479930af
noncomputable section

set_option autoImplicit false
set_option linter.unusedVariables false

/-! # ClsR_pmpm (INPUT 32): the real class s2 = t2 = 1, s3 = t3 = -1, 18 boxes in (T, v), 11 in (x, r) -/

namespace P32F
open P32T P32L

theorem near_pmpm_0 {q : TL ℝ} (hQ : InC q) (hc : InB (clB 1 (-1) 1 (-1)) (cls q)) (hb : InB R32_pmpm_N00_cde696282866.D.bl (oP q)) (hU : Uq q)
    (hT0 : ((-148434321408 : ℤ) : ℝ) / 2^40 ≤ q.T) (hT1 : q.T ≤ ((0 : ℤ) : ℝ) / 2^40) (hv0 : ((0 : ℤ) : ℝ) / 2^40 ≤ q.v) (hv1 : q.v ≤ ((28587327488 : ℤ) : ℝ) / 2^40) {x r : ℝ} (hx : x * x = q.v) (hS : r * x = q.S) (hr : 0 < r)
    (ha : ((5954 : ℕ) : ℝ) ≤ 8192 * r^2) (hb2 : 8192 * r^2 ≤ ((10534 : ℕ) : ℝ)) : NearFact q := by
  have r0 : ((937366126592 : ℤ) : ℝ) / 2^40 ≤ r := r_lo hr ha (by norm_num) (by norm_num)
  have r1 : r ≤ ((1246814535680 : ℤ) : ℝ) / 2^40 := r_hi hr hb2 (by norm_num) (by norm_num)
  have hx0 : x ≤ 0 := x_nonpos hQ hS hr (hT1.trans (by norm_num))
  have x0 : ((-177291132928 : ℤ) : ℝ) / 2^40 ≤ x := x_lo' hx hx0 (by norm_num) hv1 (by norm_num)
  have x1 : x ≤ ((0 : ℤ) : ℝ) / 2^40 := x_hi' hx hx0 (by norm_num) hv0 (by norm_num)
  rcases le_total x (((-88645566464 : ℤ) : ℝ) / 2^40) with c1 | c1
  · exact leafQ R32_pmpm_Q00_0014ed6039d5.ok (by rfl) hQ hc hb hU hx hS (by decide +kernel) x0 c1 r0 r1
  · exact leafQ R32_pmpm_Q01_c8c19cfc99b6.ok (by rfl) hQ hc hb hU hx hS (by decide +kernel) c1 x1 r0 r1

theorem near_pmpm_1 {q : TL ℝ} (hQ : InC q) (hc : InB (clB 1 (-1) 1 (-1)) (cls q)) (hb : InB R32_pmpm_N01_4d2df27db36b.D.bl (oP q)) (hU : Uq q)
    (hT0 : ((-148434321408 : ℤ) : ℝ) / 2^40 ≤ q.T) (hT1 : q.T ≤ ((0 : ℤ) : ℝ) / 2^40) (hv0 : ((28587327488 : ℤ) : ℝ) / 2^40 ≤ q.v) (hv1 : q.v ≤ ((57174654976 : ℤ) : ℝ) / 2^40) {x r : ℝ} (hx : x * x = q.v) (hS : r * x = q.S) (hr : 0 < r)
    (ha : ((7045 : ℕ) : ℝ) ≤ 8192 * r^2) (hb2 : 8192 * r^2 ≤ ((12896 : ℕ) : ℝ)) : NearFact q := by
  have r0 : ((1019636350976 : ℤ) : ℝ) / 2^40 ≤ r := r_lo hr ha (by norm_num) (by norm_num)
  have r1 : r ≤ ((1379534897152 : ℤ) : ℝ) / 2^40 := r_hi hr hb2 (by norm_num) (by norm_num)
  have hx0 : x ≤ 0 := x_nonpos hQ hS hr (hT1.trans (by norm_num))
  have x0 : ((-250728153088 : ℤ) : ℝ) / 2^40 ≤ x := x_lo' hx hx0 (by norm_num) hv1 (by norm_num)
  have x1 : x ≤ ((-177290084352 : ℤ) : ℝ) / 2^40 := x_hi' hx hx0 (by norm_num) hv0 (by norm_num)
  exact leafQ R32_pmpm_Q02_04a54dd58f8a.ok (by rfl) hQ hc hb hU hx hS (by decide +kernel) x0 x1 r0 r1

theorem near_pmpm_2 {q : TL ℝ} (hQ : InC q) (hc : InB (clB 1 (-1) 1 (-1)) (cls q)) (hb : InB R32_pmpm_N02_a456acb66979.D.bl (oP q)) (hU : Uq q)
    (hT0 : ((0 : ℤ) : ℝ) / 2^40 ≤ q.T) (hT1 : q.T ≤ ((65971159040 : ℤ) : ℝ) / 2^40) (hv0 : ((0 : ℤ) : ℝ) / 2^40 ≤ q.v) (hv1 : q.v ≤ ((28587327488 : ℤ) : ℝ) / 2^40) {x r : ℝ} (hx : x * x = q.v) (hS : r * x = q.S) (hr : 0 < r)
    (ha : ((4942 : ℕ) : ℝ) ≤ 8192 * r^2) (hb2 : 8192 * r^2 ≤ ((9721 : ℕ) : ℝ)) : NearFact q := by
  have r0 : ((853995945984 : ℤ) : ℝ) / 2^40 ≤ r := r_lo hr ha (by norm_num) (by norm_num)
  have r1 : r ≤ ((1197734887424 : ℤ) : ℝ) / 2^40 := r_hi hr hb2 (by norm_num) (by norm_num)
  have hx0 : 0 ≤ x := x_nonneg hQ hS hr (le_trans (by norm_num) hT0)
  have x0 : ((0 : ℤ) : ℝ) / 2^40 ≤ x := x_lo hx hx0 (by norm_num) hv0 (by norm_num)
  have x1 : x ≤ ((177291132928 : ℤ) : ℝ) / 2^40 := x_hi hx hx0 (by norm_num) hv1 (by norm_num)
  rcases le_total x (((88645566464 : ℤ) : ℝ) / 2^40) with c1 | c1
  · exact leafQ R32_pmpm_Q03_51e9e6c84017.ok (by rfl) hQ hc hb hU hx hS (by decide +kernel) x0 c1 r0 r1
  · exact leafQ R32_pmpm_Q04_06031671ceba.ok (by rfl) hQ hc hb hU hx hS (by decide +kernel) c1 x1 r0 r1

theorem near_pmpm_3 {q : TL ℝ} (hQ : InC q) (hc : InB (clB 1 (-1) 1 (-1)) (cls q)) (hb : InB R32_pmpm_N03_0dcc575070ac.D.bl (oP q)) (hU : Uq q)
    (hT0 : ((0 : ℤ) : ℝ) / 2^40 ≤ q.T) (hT1 : q.T ≤ ((65971159040 : ℤ) : ℝ) / 2^40) (hv0 : ((28587327488 : ℤ) : ℝ) / 2^40 ≤ q.v) (hv1 : q.v ≤ ((57174654976 : ℤ) : ℝ) / 2^40) {x r : ℝ} (hx : x * x = q.v) (hS : r * x = q.S) (hr : 0 < r)
    (ha : ((5823 : ℕ) : ℝ) ≤ 8192 * r^2) (hb2 : 8192 * r^2 ≤ ((12220 : ℕ) : ℝ)) : NearFact q := by
  have r0 : ((926996758528 : ℤ) : ℝ) / 2^40 ≤ r := r_lo hr ha (by norm_num) (by norm_num)
  have r1 : r ≤ ((1342890311680 : ℤ) : ℝ) / 2^40 := r_hi hr hb2 (by norm_num) (by norm_num)
  have hx0 : 0 ≤ x := x_nonneg hQ hS hr (le_trans (by norm_num) hT0)
  have x0 : ((177290084352 : ℤ) : ℝ) / 2^40 ≤ x := x_lo hx hx0 (by norm_num) hv0 (by norm_num)
  have x1 : x ≤ ((250728153088 : ℤ) : ℝ) / 2^40 := x_hi hx hx0 (by norm_num) hv1 (by norm_num)
  rcases le_total r (((1134943010816 : ℤ) : ℝ) / 2^40) with c1 | c1
  · exact leafQ R32_pmpm_Q05_6a250a249e7b.ok (by rfl) hQ hc hb hU hx hS (by decide +kernel) x0 x1 r0 c1
  · exact leafQ R32_pmpm_Q06_4fb376ef311d.ok (by rfl) hQ hc hb hU hx hS (by decide +kernel) x0 x1 c1 r1

theorem near_pmpm_4 {q : TL ℝ} (hQ : InC q) (hc : InB (clB 1 (-1) 1 (-1)) (cls q)) (hb : InB R32_pmpm_N04_3810cd40f544.D.bl (oP q)) (hU : Uq q)
    (hT0 : ((65971159040 : ℤ) : ℝ) / 2^40 ≤ q.T) (hT1 : q.T ≤ ((120945901568 : ℤ) : ℝ) / 2^40) (hv0 : ((0 : ℤ) : ℝ) / 2^40 ≤ q.v) (hv1 : q.v ≤ ((28587327488 : ℤ) : ℝ) / 2^40) {x r : ℝ} (hx : x * x = q.v) (hS : r * x = q.S) (hr : 0 < r)
    (ha : ((3575 : ℕ) : ℝ) ≤ 8192 * r^2) (hb2 : 8192 * r^2 ≤ ((8535 : ℕ) : ℝ)) : NearFact q := by
  have r0 : ((726344400896 : ℤ) : ℝ) / 2^40 ≤ r := r_lo hr ha (by norm_num) (by norm_num)
  have r1 : r ≤ ((1122294038528 : ℤ) : ℝ) / 2^40 := r_hi hr hb2 (by norm_num) (by norm_num)
  have hx0 : 0 ≤ x := x_nonneg hQ hS hr (le_trans (by norm_num) hT0)
  have x0 : ((0 : ℤ) : ℝ) / 2^40 ≤ x := x_lo hx hx0 (by norm_num) hv0 (by norm_num)
  have x1 : x ≤ ((177291132928 : ℤ) : ℝ) / 2^40 := x_hi hx hx0 (by norm_num) hv1 (by norm_num)
  rcases le_total x (((88645566464 : ℤ) : ℝ) / 2^40) with c1 | c1
  · exact leafQ R32_pmpm_Q07_d709bf082530.ok (by rfl) hQ hc hb hU hx hS (by decide +kernel) x0 c1 r0 r1
  · exact leafQ R32_pmpm_Q08_2155de050364.ok (by rfl) hQ hc hb hU hx hS (by decide +kernel) c1 x1 r0 r1

theorem near_pmpm_5 {q : TL ℝ} (hQ : InC q) (hc : InB (clB 1 (-1) 1 (-1)) (cls q)) (hb : InB R32_pmpm_N05_2199b0125f4d.D.bl (oP q)) (hU : Uq q)
    (hT0 : ((65971159040 : ℤ) : ℝ) / 2^40 ≤ q.T) (hT1 : q.T ≤ ((120945901568 : ℤ) : ℝ) / 2^40) (hv0 : ((28587327488 : ℤ) : ℝ) / 2^40 ≤ q.v) (hv1 : q.v ≤ ((57174654976 : ℤ) : ℝ) / 2^40) {x r : ℝ} (hx : x * x = q.v) (hS : r * x = q.S) (hr : 0 < r)
    (ha : ((4288 : ℕ) : ℝ) ≤ 8192 * r^2) (hb2 : 8192 * r^2 ≤ ((11171 : ℕ) : ℝ)) : NearFact q := by
  have r0 : ((795485405184 : ℤ) : ℝ) / 2^40 ≤ r := r_lo hr ha (by norm_num) (by norm_num)
  have r1 : r ≤ ((1283958243328 : ℤ) : ℝ) / 2^40 := r_hi hr hb2 (by norm_num) (by norm_num)
  have hx0 : 0 ≤ x := x_nonneg hQ hS hr (le_trans (by norm_num) hT0)
  have x0 : ((177290084352 : ℤ) : ℝ) / 2^40 ≤ x := x_lo hx hx0 (by norm_num) hv0 (by norm_num)
  have x1 : x ≤ ((250728153088 : ℤ) : ℝ) / 2^40 := x_hi hx hx0 (by norm_num) hv1 (by norm_num)
  rcases le_total r (((1039721824256 : ℤ) : ℝ) / 2^40) with c1 | c1
  · exact leafQ R32_pmpm_Q09_37495af8b1f3.ok (by rfl) hQ hc hb hU hx hS (by decide +kernel) x0 x1 r0 c1
  · exact leafQ R32_pmpm_Q10_211b479930af.ok (by rfl) hQ hc hb hU hx hS (by decide +kernel) x0 x1 c1 r1

theorem clsR_pmpm {q : TL ℝ} (hQ : InC q) (h2 : q.s2c = 1) (h3 : q.s3c = -1) (h4 : q.t2c = 1) (h5 : q.t3c = -1) (hv : q.v ≤ 27263/524288) : GoalAt q := by
  have hc : InB (clB 1 (-1) 1 (-1)) (cls q) := inB_sg 1 (-1) 1 (-1) h2 h3 h4 h5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e2 : q.s2c = q.t2c := h2.trans h4.symm
  have e3 : q.s3c = q.t3c := h3.trans h5.symm
  have hT0 := T_lo hQ
  have hT1 := T_hi hQ
  have hv0 := v_lo hQ
  have hv1 := v_mid hv
  rcases le_total q.T (((120945901568 : ℤ) : ℝ) / 2^40) with c1 | c1
  · rcases le_total q.T (((-148434321408 : ℤ) : ℝ) / 2^40) with c2 | c2
    · rcases le_total q.T (((-329853698048 : ℤ) : ℝ) / 2^40) with c3 | c3
      · rcases le_total q.T (((-659707396096 : ℤ) : ℝ) / 2^40) with c4 | c4
        · exact leafH R32_pmpm_H00_b4f1657a114c.okP R32_pmpm_H00_b4f1657a114c.okW hQ e2 e3 hc (by decide +kernel) hT0 c4 hv0 hv1 (geo_neg hQ (by norm_num) c4 hv1 (by norm_num))
        · exact leafH R32_pmpm_H01_0fc666c47a2b.okP R32_pmpm_H01_0fc666c47a2b.okW hQ e2 e3 hc (by decide +kernel) c4 c3 hv0 hv1 (geo_neg hQ (by norm_num) c3 hv1 (by norm_num))
      · rcases le_total q.v (((28587327488 : ℤ) : ℝ) / 2^40) with c5 | c5
        · exact leafH R32_pmpm_H02_4924aa5996c0.okP R32_pmpm_H02_4924aa5996c0.okW hQ e2 e3 hc (by decide +kernel) c3 c2 hv0 c5 (geo_neg hQ (by norm_num) c2 c5 (by norm_num))
        · rcases le_total q.v (((42880466944 : ℤ) : ℝ) / 2^40) with c6 | c6
          · exact leafH R32_pmpm_H03_40f5260d2d83.okP R32_pmpm_H03_40f5260d2d83.okW hQ e2 e3 hc (by decide +kernel) c3 c2 c5 c6 (geo_neg hQ (by norm_num) c2 c6 (by norm_num))
          · exact leafH R32_pmpm_H04_bef71f5a8ed2.okP R32_pmpm_H04_bef71f5a8ed2.okW hQ e2 e3 hc (by decide +kernel) c3 c2 c6 hv1 (geo_neg hQ (by norm_num) c2 hv1 (by norm_num))
    · rcases le_total q.T (((0 : ℤ) : ℝ) / 2^40) with c7 | c7
      · rcases le_total q.v (((28587327488 : ℤ) : ℝ) / 2^40) with c8 | c8
        · exact leafN R32_pmpm_N00_cde696282866.okP R32_pmpm_N00_cde696282866.okW hQ e2 e3 hv hc (by decide +kernel) c2 c7 hv0 c8 (by norm_num) (fun hb hU x r hx hS hr ha hb2 => near_pmpm_0 hQ hc hb hU c2 c7 hv0 c8 hx hS hr ha hb2)
        · exact leafN R32_pmpm_N01_4d2df27db36b.okP R32_pmpm_N01_4d2df27db36b.okW hQ e2 e3 hv hc (by decide +kernel) c2 c7 c8 hv1 (by norm_num) (fun hb hU x r hx hS hr ha hb2 => near_pmpm_1 hQ hc hb hU c2 c7 c8 hv1 hx hS hr ha hb2)
      · rcases le_total q.T (((65971159040 : ℤ) : ℝ) / 2^40) with c9 | c9
        · rcases le_total q.v (((28587327488 : ℤ) : ℝ) / 2^40) with c10 | c10
          · exact leafN R32_pmpm_N02_a456acb66979.okP R32_pmpm_N02_a456acb66979.okW hQ e2 e3 hv hc (by decide +kernel) c7 c9 hv0 c10 (by norm_num) (fun hb hU x r hx hS hr ha hb2 => near_pmpm_2 hQ hc hb hU c7 c9 hv0 c10 hx hS hr ha hb2)
          · exact leafN R32_pmpm_N03_0dcc575070ac.okP R32_pmpm_N03_0dcc575070ac.okW hQ e2 e3 hv hc (by decide +kernel) c7 c9 c10 hv1 (by norm_num) (fun hb hU x r hx hS hr ha hb2 => near_pmpm_3 hQ hc hb hU c7 c9 c10 hv1 hx hS hr ha hb2)
        · rcases le_total q.v (((28587327488 : ℤ) : ℝ) / 2^40) with c11 | c11
          · exact leafN R32_pmpm_N04_3810cd40f544.okP R32_pmpm_N04_3810cd40f544.okW hQ e2 e3 hv hc (by decide +kernel) c9 c1 hv0 c11 (by norm_num) (fun hb hU x r hx hS hr ha hb2 => near_pmpm_4 hQ hc hb hU c9 c1 hv0 c11 hx hS hr ha hb2)
          · exact leafN R32_pmpm_N05_2199b0125f4d.okP R32_pmpm_N05_2199b0125f4d.okW hQ e2 e3 hv hc (by decide +kernel) c9 c1 c11 hv1 (by norm_num) (fun hb hU x r hx hS hr ha hb2 => near_pmpm_5 hQ hc hb hU c9 c1 c11 hv1 hx hS hr ha hb2)
  · rcases le_total q.T (((225399799808 : ℤ) : ℝ) / 2^40) with c12 | c12
    · rcases le_total q.v (((28587327488 : ℤ) : ℝ) / 2^40) with c13 | c13
      · exact leafH R32_pmpm_H05_4f59d3eed0ea.okP R32_pmpm_H05_4f59d3eed0ea.okW hQ e2 e3 hc (by decide +kernel) c1 c12 hv0 c13 (geo_pos hQ (by norm_num) c1 c13 (by norm_num))
      · rcases le_total q.T (((173172326400 : ℤ) : ℝ) / 2^40) with c14 | c14
        · rcases le_total q.v (((42880466944 : ℤ) : ℝ) / 2^40) with c15 | c15
          · exact leafH R32_pmpm_H06_03d559239ea7.okP R32_pmpm_H06_03d559239ea7.okW hQ e2 e3 hc (by decide +kernel) c1 c14 c13 c15 (geo_pos hQ (by norm_num) c1 c15 (by norm_num))
          · exact leafH R32_pmpm_H07_1a2cc8a6b85c.okP R32_pmpm_H07_1a2cc8a6b85c.okW hQ e2 e3 hc (by decide +kernel) c1 c14 c15 hv1 (geo_pos hQ (by norm_num) c1 hv1 (by norm_num))
        · exact leafH R32_pmpm_H08_9ba941ce6dbb.okP R32_pmpm_H08_9ba941ce6dbb.okW hQ e2 e3 hc (by decide +kernel) c14 c12 c13 hv1 (geo_pos hQ (by norm_num) c14 hv1 (by norm_num))
    · rcases le_total q.T (((329853698048 : ℤ) : ℝ) / 2^40) with c16 | c16
      · exact leafH R32_pmpm_H09_e54aea1fe97b.okP R32_pmpm_H09_e54aea1fe97b.okW hQ e2 e3 hc (by decide +kernel) c12 c16 hv0 hv1 (geo_pos hQ (by norm_num) c12 hv1 (by norm_num))
      · rcases le_total q.T (((659707396096 : ℤ) : ℝ) / 2^40) with c17 | c17
        · exact leafH R32_pmpm_H10_378af88d1746.okP R32_pmpm_H10_378af88d1746.okW hQ e2 e3 hc (by decide +kernel) c16 c17 hv0 hv1 (geo_pos hQ (by norm_num) c16 hv1 (by norm_num))
        · exact leafH R32_pmpm_H11_1620ae4b8e12.okP R32_pmpm_H11_1620ae4b8e12.okW hQ e2 e3 hc (by decide +kernel) c17 hT1 hv0 hv1 (geo_pos hQ (by norm_num) c17 hv1 (by norm_num))

end P32F

#print axioms P32F.clsR_pmpm
