import RealKit
import R32_mpmp_N00_3dec67cc81f2
import R32_mpmp_N01_c39282a895aa
import R32_mpmp_N02_7ae416e1978c
import R32_mpmp_N03_982adf16eba8
import R32_mpmp_N04_97d324528107
import R32_mpmp_N05_c639135bdfca
import R32_mpmp_N06_be99924eb7ee
import R32_mpmp_N07_4ee70ea2b510
import R32_mpmp_N08_444bd78eabc1
import R32_mpmp_N09_242a9b4698be
import R32_mpmp_N10_5c31af890104
import R32_mpmp_N11_ddcb26ace6f4
import R32_mpmp_H00_3c8ffb60cbb6
import R32_mpmp_H01_35df46f719d9
import R32_mpmp_H02_0404f4b0e83d
import R32_mpmp_H03_236149e6ebbd
import R32_mpmp_H04_f4444d8b4df3
import R32_mpmp_H05_1690d7026beb
import R32_mpmp_H06_90a98b5608d2
import R32_mpmp_H07_e177bd6faf9f
import R32_mpmp_H08_380667d6dde0
import R32_mpmp_H09_45f616f9a408
import R32_mpmp_H10_9d9c3fdf0e1a
import R32_mpmp_H11_502adde3d81b
import R32_mpmp_H12_7d1241602051
import R32_mpmp_H13_d53e5ace5a40
import R32_mpmp_H14_2c6494a68441
import R32_mpmp_H15_7912e4fc41e3
import R32_mpmp_H16_c254d6ee0010
import R32_mpmp_H17_a97a4a500ba5
import R32_mpmp_H18_1c99c75e2a4c
import R32_mpmp_Q00_97ce3db8f397
import R32_mpmp_Q01_67b1538299b2
import R32_mpmp_Q02_76cd0e846bf3
import R32_mpmp_Q03_e1fa36ab57b8
import R32_mpmp_Q04_796d73510197
import R32_mpmp_Q05_3d1edf69305f
import R32_mpmp_Q06_0e14ef9d9922
import R32_mpmp_Q07_55ca72207ae5
import R32_mpmp_Q08_c9e3d7877c0e
import R32_mpmp_Q09_fdf6c8ab6cff
import R32_mpmp_Q10_7c7499fac644
import R32_mpmp_Q11_86c416c8dd5d
import R32_mpmp_Q12_e351bb2dffb6
import R32_mpmp_Q13_7b7221f9ed8a
import R32_mpmp_Q14_c49b2633a83c
import R32_mpmp_Q15_9eb2394d49bd
import R32_mpmp_Q16_682d2b22438a
import R32_mpmp_Q17_4546df4fdbe7
noncomputable section

set_option autoImplicit false
set_option linter.unusedVariables false

/-! # ClsR_mpmp (INPUT 32): the real class s2 = t2 = -1, s3 = t3 = 1, 31 boxes in (T, v), 18 in (x, r) -/

namespace P32F
open P32T P32L

theorem near_mpmp_0 {q : TL ℝ} (hQ : InC q) (hc : InB (clB (-1) 1 (-1) 1) (cls q)) (hb : InB R32_mpmp_N00_3dec67cc81f2.D.bl (oP q)) (hU : Uq q)
    (hT0 : ((-21990735872 : ℤ) : ℝ) / 2^40 ≤ q.T) (hT1 : q.T ≤ ((0 : ℤ) : ℝ) / 2^40) (hv0 : ((0 : ℤ) : ℝ) / 2^40 ≤ q.v) (hv1 : q.v ≤ ((14293139456 : ℤ) : ℝ) / 2^40) {x r : ℝ} (hx : x * x = q.v) (hS : r * x = q.S) (hr : 0 < r)
    (ha : ((234 : ℕ) : ℝ) ≤ 8192 * r^2) (hb2 : 8192 * r^2 ≤ ((447 : ℕ) : ℝ)) : NearFact q := by
  have r0 : ((185828638720 : ℤ) : ℝ) / 2^40 ≤ r := r_lo hr ha (by norm_num) (by norm_num)
  have r1 : r ≤ ((256838205440 : ℤ) : ℝ) / 2^40 := r_hi hr hb2 (by norm_num) (by norm_num)
  have hx0 : x ≤ 0 := x_nonpos hQ hS hr (hT1.trans (by norm_num))
  have x0 : ((-125361455104 : ℤ) : ℝ) / 2^40 ≤ x := x_lo' hx hx0 (by norm_num) hv1 (by norm_num)
  have x1 : x ≤ ((0 : ℤ) : ℝ) / 2^40 := x_hi' hx hx0 (by norm_num) hv0 (by norm_num)
  rcases le_total x (((-62680727552 : ℤ) : ℝ) / 2^40) with c1 | c1
  · exact leafQ R32_mpmp_Q00_97ce3db8f397.ok (by rfl) hQ hc hb hU hx hS (by decide +kernel) x0 c1 r0 r1
  · exact leafQ R32_mpmp_Q01_67b1538299b2.ok (by rfl) hQ hc hb hU hx hS (by decide +kernel) c1 x1 r0 r1

theorem near_mpmp_1 {q : TL ℝ} (hQ : InC q) (hc : InB (clB (-1) 1 (-1) 1) (cls q)) (hb : InB R32_mpmp_N01_c39282a895aa.D.bl (oP q)) (hU : Uq q)
    (hT0 : ((-21990735872 : ℤ) : ℝ) / 2^40 ≤ q.T) (hT1 : q.T ≤ ((0 : ℤ) : ℝ) / 2^40) (hv0 : ((14293139456 : ℤ) : ℝ) / 2^40 ≤ q.v) (hv1 : q.v ≤ ((28587327488 : ℤ) : ℝ) / 2^40) {x r : ℝ} (hx : x * x = q.v) (hS : r * x = q.S) (hr : 0 < r)
    (ha : ((184 : ℕ) : ℝ) ≤ 8192 * r^2) (hb2 : 8192 * r^2 ≤ ((374 : ℕ) : ℝ)) : NearFact q := by
  have r0 : ((164782669824 : ℤ) : ℝ) / 2^40 ≤ r := r_lo hr ha (by norm_num) (by norm_num)
  have r1 : r ≤ ((234931355648 : ℤ) : ℝ) / 2^40 := r_hi hr hb2 (by norm_num) (by norm_num)
  have hx0 : x ≤ 0 := x_nonpos hQ hS hr (hT1.trans (by norm_num))
  have x0 : ((-177291132928 : ℤ) : ℝ) / 2^40 ≤ x := x_lo' hx hx0 (by norm_num) hv1 (by norm_num)
  have x1 : x ≤ ((-125360406528 : ℤ) : ℝ) / 2^40 := x_hi' hx hx0 (by norm_num) hv0 (by norm_num)
  exact leafQ R32_mpmp_Q02_76cd0e846bf3.ok (by rfl) hQ hc hb hU hx hS (by decide +kernel) x0 x1 r0 r1

theorem near_mpmp_2 {q : TL ℝ} (hQ : InC q) (hc : InB (clB (-1) 1 (-1) 1) (cls q)) (hb : InB R32_mpmp_N02_7ae416e1978c.D.bl (oP q)) (hU : Uq q)
    (hT0 : ((-21990735872 : ℤ) : ℝ) / 2^40 ≤ q.T) (hT1 : q.T ≤ ((0 : ℤ) : ℝ) / 2^40) (hv0 : ((28587327488 : ℤ) : ℝ) / 2^40 ≤ q.v) (hv1 : q.v ≤ ((35734421504 : ℤ) : ℝ) / 2^40) {x r : ℝ} (hx : x * x = q.v) (hS : r * x = q.S) (hr : 0 < r)
    (ha : ((167 : ℕ) : ℝ) ≤ 8192 * r^2) (hb2 : 8192 * r^2 ≤ ((289 : ℕ) : ℝ)) : NearFact q := by
  have r0 : ((156986507264 : ℤ) : ℝ) / 2^40 ≤ r := r_lo hr ha (by norm_num) (by norm_num)
  have r1 : r ≤ ((206517043200 : ℤ) : ℝ) / 2^40 := r_hi hr hb2 (by norm_num) (by norm_num)
  have hx0 : x ≤ 0 := x_nonpos hQ hS hr (hT1.trans (by norm_num))
  have x0 : ((-198218612736 : ℤ) : ℝ) / 2^40 ≤ x := x_lo' hx hx0 (by norm_num) hv1 (by norm_num)
  have x1 : x ≤ ((-177290084352 : ℤ) : ℝ) / 2^40 := x_hi' hx hx0 (by norm_num) hv0 (by norm_num)
  exact leafQ R32_mpmp_Q03_e1fa36ab57b8.ok (by rfl) hQ hc hb hU hx hS (by decide +kernel) x0 x1 r0 r1

theorem near_mpmp_3 {q : TL ℝ} (hQ : InC q) (hc : InB (clB (-1) 1 (-1) 1) (cls q)) (hb : InB R32_mpmp_N03_982adf16eba8.D.bl (oP q)) (hU : Uq q)
    (hT0 : ((-21990735872 : ℤ) : ℝ) / 2^40 ≤ q.T) (hT1 : q.T ≤ ((0 : ℤ) : ℝ) / 2^40) (hv0 : ((35734421504 : ℤ) : ℝ) / 2^40 ≤ q.v) (hv1 : q.v ≤ ((42880466944 : ℤ) : ℝ) / 2^40) {x r : ℝ} (hx : x * x = q.v) (hS : r * x = q.S) (hr : 0 < r)
    (ha : ((139 : ℕ) : ℝ) ≤ 8192 * r^2) (hb2 : 8192 * r^2 ≤ ((250 : ℕ) : ℝ)) : NearFact q := by
  have r0 : ((143221850112 : ℤ) : ℝ) / 2^40 ≤ r := r_lo hr ha (by norm_num) (by norm_num)
  have r1 : r ≤ ((192077103104 : ℤ) : ℝ) / 2^40 := r_hi hr hb2 (by norm_num) (by norm_num)
  have hx0 : x ≤ 0 := x_nonpos hQ hS hr (hT1.trans (by norm_num))
  have x0 : ((-217134923776 : ℤ) : ℝ) / 2^40 ≤ x := x_lo' hx hx0 (by norm_num) hv1 (by norm_num)
  have x1 : x ≤ ((-198217564160 : ℤ) : ℝ) / 2^40 := x_hi' hx hx0 (by norm_num) hv0 (by norm_num)
  exact leafQ R32_mpmp_Q04_796d73510197.ok (by rfl) hQ hc hb hU hx hS (by decide +kernel) x0 x1 r0 r1

theorem near_mpmp_4 {q : TL ℝ} (hQ : InC q) (hc : InB (clB (-1) 1 (-1) 1) (cls q)) (hb : InB R32_mpmp_N04_97d324528107.D.bl (oP q)) (hU : Uq q)
    (hT0 : ((-21990735872 : ℤ) : ℝ) / 2^40 ≤ q.T) (hT1 : q.T ≤ ((0 : ℤ) : ℝ) / 2^40) (hv0 : ((42880466944 : ℤ) : ℝ) / 2^40 ≤ q.v) (hv1 : q.v ≤ ((50027560960 : ℤ) : ℝ) / 2^40) {x r : ℝ} (hx : x * x = q.v) (hS : r * x = q.S) (hr : 0 < r)
    (ha : ((110 : ℕ) : ℝ) ≤ 8192 * r^2) (hb2 : 8192 * r^2 ≤ ((209 : ℕ) : ℝ)) : NearFact q := by
  have r0 : ((127408275456 : ℤ) : ℝ) / 2^40 ≤ r := r_lo hr ha (by norm_num) (by norm_num)
  have r1 : r ≤ ((175621799936 : ℤ) : ℝ) / 2^40 := r_hi hr hb2 (by norm_num) (by norm_num)
  have hx0 : x ≤ 0 := x_nonpos hQ hS hr (hT1.trans (by norm_num))
  have x0 : ((-234533945344 : ℤ) : ℝ) / 2^40 ≤ x := x_lo' hx hx0 (by norm_num) hv1 (by norm_num)
  have x1 : x ≤ ((-217133875200 : ℤ) : ℝ) / 2^40 := x_hi' hx hx0 (by norm_num) hv0 (by norm_num)
  exact leafQ R32_mpmp_Q05_3d1edf69305f.ok (by rfl) hQ hc hb hU hx hS (by decide +kernel) x0 x1 r0 r1

theorem near_mpmp_5 {q : TL ℝ} (hQ : InC q) (hc : InB (clB (-1) 1 (-1) 1) (cls q)) (hb : InB R32_mpmp_N05_c639135bdfca.D.bl (oP q)) (hU : Uq q)
    (hT0 : ((-21990735872 : ℤ) : ℝ) / 2^40 ≤ q.T) (hT1 : q.T ≤ ((0 : ℤ) : ℝ) / 2^40) (hv0 : ((50027560960 : ℤ) : ℝ) / 2^40 ≤ q.v) (hv1 : q.v ≤ ((57174654976 : ℤ) : ℝ) / 2^40) {x r : ℝ} (hx : x * x = q.v) (hS : r * x = q.S) (hr : 0 < r)
    (ha : ((80 : ℕ) : ℝ) ≤ 8192 * r^2) (hb2 : 8192 * r^2 ≤ ((168 : ℕ) : ℝ)) : NearFact q := by
  have r0 : ((108654493696 : ℤ) : ℝ) / 2^40 ≤ r := r_lo hr ha (by norm_num) (by norm_num)
  have r1 : r ≤ ((157456269312 : ℤ) : ℝ) / 2^40 := r_hi hr hb2 (by norm_num) (by norm_num)
  have hx0 : x ≤ 0 := x_nonpos hQ hS hr (hT1.trans (by norm_num))
  have x0 : ((-250728153088 : ℤ) : ℝ) / 2^40 ≤ x := x_lo' hx hx0 (by norm_num) hv1 (by norm_num)
  have x1 : x ≤ ((-234532896768 : ℤ) : ℝ) / 2^40 := x_hi' hx hx0 (by norm_num) hv0 (by norm_num)
  exact leafQ R32_mpmp_Q06_0e14ef9d9922.ok (by rfl) hQ hc hb hU hx hS (by decide +kernel) x0 x1 r0 r1

theorem near_mpmp_6 {q : TL ℝ} (hQ : InC q) (hc : InB (clB (-1) 1 (-1) 1) (cls q)) (hb : InB R32_mpmp_N06_be99924eb7ee.D.bl (oP q)) (hU : Uq q)
    (hT0 : ((0 : ℤ) : ℝ) / 2^40 ≤ q.T) (hT1 : q.T ≤ ((21990735872 : ℤ) : ℝ) / 2^40) (hv0 : ((0 : ℤ) : ℝ) / 2^40 ≤ q.v) (hv1 : q.v ≤ ((14293139456 : ℤ) : ℝ) / 2^40) {x r : ℝ} (hx : x * x = q.v) (hS : r * x = q.S) (hr : 0 < r)
    (ha : ((162 : ℕ) : ℝ) ≤ 8192 * r^2) (hb2 : 8192 * r^2 ≤ ((354 : ℕ) : ℝ)) : NearFact q := by
  have r0 : ((154618822656 : ℤ) : ℝ) / 2^40 ≤ r := r_lo hr ha (by norm_num) (by norm_num)
  have r1 : r ≤ ((228563353600 : ℤ) : ℝ) / 2^40 := r_hi hr hb2 (by norm_num) (by norm_num)
  have hx0 : 0 ≤ x := x_nonneg hQ hS hr (le_trans (by norm_num) hT0)
  have x0 : ((0 : ℤ) : ℝ) / 2^40 ≤ x := x_lo hx hx0 (by norm_num) hv0 (by norm_num)
  have x1 : x ≤ ((125361455104 : ℤ) : ℝ) / 2^40 := x_hi hx hx0 (by norm_num) hv1 (by norm_num)
  rcases le_total x (((62680727552 : ℤ) : ℝ) / 2^40) with c1 | c1
  · rcases le_total r (((191591612416 : ℤ) : ℝ) / 2^40) with c2 | c2
    · exact leafQ R32_mpmp_Q07_55ca72207ae5.ok (by rfl) hQ hc hb hU hx hS (by decide +kernel) x0 c1 r0 c2
    · exact leafQ R32_mpmp_Q09_fdf6c8ab6cff.ok (by rfl) hQ hc hb hU hx hS (by decide +kernel) x0 c1 c2 r1
  · rcases le_total r (((191591612416 : ℤ) : ℝ) / 2^40) with c3 | c3
    · exact leafQ R32_mpmp_Q08_c9e3d7877c0e.ok (by rfl) hQ hc hb hU hx hS (by decide +kernel) c1 x1 r0 c3
    · exact leafQ R32_mpmp_Q10_7c7499fac644.ok (by rfl) hQ hc hb hU hx hS (by decide +kernel) c1 x1 c3 r1

theorem near_mpmp_7 {q : TL ℝ} (hQ : InC q) (hc : InB (clB (-1) 1 (-1) 1) (cls q)) (hb : InB R32_mpmp_N07_4ee70ea2b510.D.bl (oP q)) (hU : Uq q)
    (hT0 : ((0 : ℤ) : ℝ) / 2^40 ≤ q.T) (hT1 : q.T ≤ ((21990735872 : ℤ) : ℝ) / 2^40) (hv0 : ((14293139456 : ℤ) : ℝ) / 2^40 ≤ q.v) (hv1 : q.v ≤ ((28587327488 : ℤ) : ℝ) / 2^40) {x r : ℝ} (hx : x * x = q.v) (hS : r * x = q.S) (hr : 0 < r)
    (ha : ((127 : ℕ) : ℝ) ≤ 8192 * r^2) (hb2 : 8192 * r^2 ≤ ((297 : ℕ) : ℝ)) : NearFact q := by
  have r0 : ((136899985408 : ℤ) : ℝ) / 2^40 ≤ r := r_lo hr ha (by norm_num) (by norm_num)
  have r1 : r ≤ ((209355538432 : ℤ) : ℝ) / 2^40 := r_hi hr hb2 (by norm_num) (by norm_num)
  have hx0 : 0 ≤ x := x_nonneg hQ hS hr (le_trans (by norm_num) hT0)
  have x0 : ((125360406528 : ℤ) : ℝ) / 2^40 ≤ x := x_lo hx hx0 (by norm_num) hv0 (by norm_num)
  have x1 : x ≤ ((177291132928 : ℤ) : ℝ) / 2^40 := x_hi hx hx0 (by norm_num) hv1 (by norm_num)
  rcases le_total r (((173128286208 : ℤ) : ℝ) / 2^40) with c1 | c1
  · exact leafQ R32_mpmp_Q11_86c416c8dd5d.ok (by rfl) hQ hc hb hU hx hS (by decide +kernel) x0 x1 r0 c1
  · exact leafQ R32_mpmp_Q12_e351bb2dffb6.ok (by rfl) hQ hc hb hU hx hS (by decide +kernel) x0 x1 c1 r1

theorem near_mpmp_8 {q : TL ℝ} (hQ : InC q) (hc : InB (clB (-1) 1 (-1) 1) (cls q)) (hb : InB R32_mpmp_N08_444bd78eabc1.D.bl (oP q)) (hU : Uq q)
    (hT0 : ((0 : ℤ) : ℝ) / 2^40 ≤ q.T) (hT1 : q.T ≤ ((21990735872 : ℤ) : ℝ) / 2^40) (hv0 : ((28587327488 : ℤ) : ℝ) / 2^40 ≤ q.v) (hv1 : q.v ≤ ((35734421504 : ℤ) : ℝ) / 2^40) {x r : ℝ} (hx : x * x = q.v) (hS : r * x = q.S) (hr : 0 < r)
    (ha : ((118 : ℕ) : ℝ) ≤ 8192 * r^2) (hb2 : 8192 * r^2 ≤ ((230 : ℕ) : ℝ)) : NearFact q := by
  have r0 : ((131960143872 : ℤ) : ℝ) / 2^40 ≤ r := r_lo hr ha (by norm_num) (by norm_num)
  have r1 : r ≤ ((184233754624 : ℤ) : ℝ) / 2^40 := r_hi hr hb2 (by norm_num) (by norm_num)
  have hx0 : 0 ≤ x := x_nonneg hQ hS hr (le_trans (by norm_num) hT0)
  have x0 : ((177290084352 : ℤ) : ℝ) / 2^40 ≤ x := x_lo hx hx0 (by norm_num) hv0 (by norm_num)
  have x1 : x ≤ ((198218612736 : ℤ) : ℝ) / 2^40 := x_hi hx hx0 (by norm_num) hv1 (by norm_num)
  exact leafQ R32_mpmp_Q13_7b7221f9ed8a.ok (by rfl) hQ hc hb hU hx hS (by decide +kernel) x0 x1 r0 r1

theorem near_mpmp_9 {q : TL ℝ} (hQ : InC q) (hc : InB (clB (-1) 1 (-1) 1) (cls q)) (hb : InB R32_mpmp_N09_242a9b4698be.D.bl (oP q)) (hU : Uq q)
    (hT0 : ((0 : ℤ) : ℝ) / 2^40 ≤ q.T) (hT1 : q.T ≤ ((21990735872 : ℤ) : ℝ) / 2^40) (hv0 : ((35734421504 : ℤ) : ℝ) / 2^40 ≤ q.v) (hv1 : q.v ≤ ((42880466944 : ℤ) : ℝ) / 2^40) {x r : ℝ} (hx : x * x = q.v) (hS : r * x = q.S) (hr : 0 < r)
    (ha : ((99 : ℕ) : ℝ) ≤ 8192 * r^2) (hb2 : 8192 * r^2 ≤ ((199 : ℕ) : ℝ)) : NearFact q := by
  have r0 : ((120870404096 : ℤ) : ℝ) / 2^40 ≤ r := r_lo hr ha (by norm_num) (by norm_num)
  have r1 : r ≤ ((171368775680 : ℤ) : ℝ) / 2^40 := r_hi hr hb2 (by norm_num) (by norm_num)
  have hx0 : 0 ≤ x := x_nonneg hQ hS hr (le_trans (by norm_num) hT0)
  have x0 : ((198217564160 : ℤ) : ℝ) / 2^40 ≤ x := x_lo hx hx0 (by norm_num) hv0 (by norm_num)
  have x1 : x ≤ ((217134923776 : ℤ) : ℝ) / 2^40 := x_hi hx hx0 (by norm_num) hv1 (by norm_num)
  exact leafQ R32_mpmp_Q14_c49b2633a83c.ok (by rfl) hQ hc hb hU hx hS (by decide +kernel) x0 x1 r0 r1

theorem near_mpmp_10 {q : TL ℝ} (hQ : InC q) (hc : InB (clB (-1) 1 (-1) 1) (cls q)) (hb : InB R32_mpmp_N10_5c31af890104.D.bl (oP q)) (hU : Uq q)
    (hT0 : ((0 : ℤ) : ℝ) / 2^40 ≤ q.T) (hT1 : q.T ≤ ((21990735872 : ℤ) : ℝ) / 2^40) (hv0 : ((42880466944 : ℤ) : ℝ) / 2^40 ≤ q.v) (hv1 : q.v ≤ ((50027560960 : ℤ) : ℝ) / 2^40) {x r : ℝ} (hx : x * x = q.v) (hS : r * x = q.S) (hr : 0 < r)
    (ha : ((78 : ℕ) : ℝ) ≤ 8192 * r^2) (hb2 : 8192 * r^2 ≤ ((167 : ℕ) : ℝ)) : NearFact q := by
  have r0 : ((107288199168 : ℤ) : ℝ) / 2^40 ≤ r := r_lo hr ha (by norm_num) (by norm_num)
  have r1 : r ≤ ((156987555840 : ℤ) : ℝ) / 2^40 := r_hi hr hb2 (by norm_num) (by norm_num)
  have hx0 : 0 ≤ x := x_nonneg hQ hS hr (le_trans (by norm_num) hT0)
  have x0 : ((217133875200 : ℤ) : ℝ) / 2^40 ≤ x := x_lo hx hx0 (by norm_num) hv0 (by norm_num)
  have x1 : x ≤ ((234533945344 : ℤ) : ℝ) / 2^40 := x_hi hx hx0 (by norm_num) hv1 (by norm_num)
  exact leafQ R32_mpmp_Q15_9eb2394d49bd.ok (by rfl) hQ hc hb hU hx hS (by decide +kernel) x0 x1 r0 r1

theorem near_mpmp_11 {q : TL ℝ} (hQ : InC q) (hc : InB (clB (-1) 1 (-1) 1) (cls q)) (hb : InB R32_mpmp_N11_ddcb26ace6f4.D.bl (oP q)) (hU : Uq q)
    (hT0 : ((0 : ℤ) : ℝ) / 2^40 ≤ q.T) (hT1 : q.T ≤ ((21990735872 : ℤ) : ℝ) / 2^40) (hv0 : ((50027560960 : ℤ) : ℝ) / 2^40 ≤ q.v) (hv1 : q.v ≤ ((57174654976 : ℤ) : ℝ) / 2^40) {x r : ℝ} (hx : x * x = q.v) (hS : r * x = q.S) (hr : 0 < r)
    (ha : ((57 : ℕ) : ℝ) ≤ 8192 * r^2) (hb2 : 8192 * r^2 ≤ ((134 : ℕ) : ℝ)) : NearFact q := by
  have r0 : ((91714748416 : ℤ) : ℝ) / 2^40 ≤ r := r_lo hr ha (by norm_num) (by norm_num)
  have r1 : r ≤ ((140623478784 : ℤ) : ℝ) / 2^40 := r_hi hr hb2 (by norm_num) (by norm_num)
  have hx0 : 0 ≤ x := x_nonneg hQ hS hr (le_trans (by norm_num) hT0)
  have x0 : ((234532896768 : ℤ) : ℝ) / 2^40 ≤ x := x_lo hx hx0 (by norm_num) hv0 (by norm_num)
  have x1 : x ≤ ((250728153088 : ℤ) : ℝ) / 2^40 := x_hi hx hx0 (by norm_num) hv1 (by norm_num)
  rcases le_total r (((116169637888 : ℤ) : ℝ) / 2^40) with c1 | c1
  · exact leafQ R32_mpmp_Q16_682d2b22438a.ok (by rfl) hQ hc hb hU hx hS (by decide +kernel) x0 x1 r0 c1
  · exact leafQ R32_mpmp_Q17_4546df4fdbe7.ok (by rfl) hQ hc hb hU hx hS (by decide +kernel) x0 x1 c1 r1

theorem clsR_mpmp {q : TL ℝ} (hQ : InC q) (h2 : q.s2c = -1) (h3 : q.s3c = 1) (h4 : q.t2c = -1) (h5 : q.t3c = 1) (hv : q.v ≤ 27263/524288) : GoalAt q := by
  have hc : InB (clB (-1) 1 (-1) 1) (cls q) := inB_sg (-1) 1 (-1) 1 h2 h3 h4 h5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e2 : q.s2c = q.t2c := h2.trans h4.symm
  have e3 : q.s3c = q.t3c := h3.trans h5.symm
  have hT0 := T_lo hQ
  have hT1 := T_hi hQ
  have hv0 := v_lo hQ
  have hv1 := v_mid hv
  rcases le_total q.T (((-21990735872 : ℤ) : ℝ) / 2^40) with c1 | c1
  · rcases le_total q.T (((-137438953472 : ℤ) : ℝ) / 2^40) with c2 | c2
    · rcases le_total q.T (((-549755813888 : ℤ) : ℝ) / 2^40) with c3 | c3
      · exact leafH R32_mpmp_H00_3c8ffb60cbb6.okP R32_mpmp_H00_3c8ffb60cbb6.okW hQ e2 e3 hc (by decide +kernel) hT0 c3 hv0 hv1 (geo_neg hQ (by norm_num) c3 hv1 (by norm_num))
      · exact leafH R32_mpmp_H01_35df46f719d9.okP R32_mpmp_H01_35df46f719d9.okW hQ e2 e3 hc (by decide +kernel) c3 c2 hv0 hv1 (geo_neg hQ (by norm_num) c2 hv1 (by norm_num))
    · rcases le_total q.v (((28587327488 : ℤ) : ℝ) / 2^40) with c4 | c4
      · rcases le_total q.T (((-79714844672 : ℤ) : ℝ) / 2^40) with c5 | c5
        · exact leafH R32_mpmp_H02_0404f4b0e83d.okP R32_mpmp_H02_0404f4b0e83d.okW hQ e2 e3 hc (by decide +kernel) c2 c5 hv0 c4 (geo_neg hQ (by norm_num) c5 c4 (by norm_num))
        · rcases le_total q.v (((14294188032 : ℤ) : ℝ) / 2^40) with c6 | c6
          · exact leafH R32_mpmp_H03_236149e6ebbd.okP R32_mpmp_H03_236149e6ebbd.okW hQ e2 e3 hc (by decide +kernel) c5 c1 hv0 c6 (geo_neg hQ (by norm_num) c1 c6 (by norm_num))
          · rcases le_total q.T (((-50852790272 : ℤ) : ℝ) / 2^40) with c7 | c7
            · exact leafH R32_mpmp_H04_f4444d8b4df3.okP R32_mpmp_H04_f4444d8b4df3.okW hQ e2 e3 hc (by decide +kernel) c5 c7 c6 c4 (geo_neg hQ (by norm_num) c7 c4 (by norm_num))
            · exact leafH R32_mpmp_H05_1690d7026beb.okP R32_mpmp_H05_1690d7026beb.okW hQ e2 e3 hc (by decide +kernel) c7 c1 c6 c4 (geo_neg hQ (by norm_num) c1 c4 (by norm_num))
      · rcases le_total q.T (((-50852790272 : ℤ) : ℝ) / 2^40) with c8 | c8
        · rcases le_total q.T (((-79714844672 : ℤ) : ℝ) / 2^40) with c9 | c9
          · exact leafH R32_mpmp_H06_90a98b5608d2.okP R32_mpmp_H06_90a98b5608d2.okW hQ e2 e3 hc (by decide +kernel) c2 c9 c4 hv1 (geo_neg hQ (by norm_num) c9 hv1 (by norm_num))
          · exact leafH R32_mpmp_H07_e177bd6faf9f.okP R32_mpmp_H07_e177bd6faf9f.okW hQ e2 e3 hc (by decide +kernel) c9 c8 c4 hv1 (geo_neg hQ (by norm_num) c8 hv1 (by norm_num))
        · rcases le_total q.T (((-36421238784 : ℤ) : ℝ) / 2^40) with c10 | c10
          · rcases le_total q.v (((42880466944 : ℤ) : ℝ) / 2^40) with c11 | c11
            · exact leafH R32_mpmp_H08_380667d6dde0.okP R32_mpmp_H08_380667d6dde0.okW hQ e2 e3 hc (by decide +kernel) c8 c10 c4 c11 (geo_neg hQ (by norm_num) c10 c11 (by norm_num))
            · exact leafH R32_mpmp_H10_9d9c3fdf0e1a.okP R32_mpmp_H10_9d9c3fdf0e1a.okW hQ e2 e3 hc (by decide +kernel) c8 c10 c11 hv1 (geo_neg hQ (by norm_num) c10 hv1 (by norm_num))
          · rcases le_total q.v (((42880466944 : ℤ) : ℝ) / 2^40) with c12 | c12
            · exact leafH R32_mpmp_H09_45f616f9a408.okP R32_mpmp_H09_45f616f9a408.okW hQ e2 e3 hc (by decide +kernel) c10 c1 c4 c12 (geo_neg hQ (by norm_num) c1 c12 (by norm_num))
            · exact leafH R32_mpmp_H11_502adde3d81b.okP R32_mpmp_H11_502adde3d81b.okW hQ e2 e3 hc (by decide +kernel) c10 c1 c12 hv1 (geo_neg hQ (by norm_num) c1 hv1 (by norm_num))
  · rcases le_total q.T (((0 : ℤ) : ℝ) / 2^40) with c13 | c13
    · rcases le_total q.v (((28587327488 : ℤ) : ℝ) / 2^40) with c14 | c14
      · rcases le_total q.v (((14293139456 : ℤ) : ℝ) / 2^40) with c15 | c15
        · exact leafN R32_mpmp_N00_3dec67cc81f2.okP R32_mpmp_N00_3dec67cc81f2.okW hQ e2 e3 hv hc (by decide +kernel) c1 c13 hv0 c15 (by norm_num) (fun hb hU x r hx hS hr ha hb2 => near_mpmp_0 hQ hc hb hU c1 c13 hv0 c15 hx hS hr ha hb2)
        · exact leafN R32_mpmp_N01_c39282a895aa.okP R32_mpmp_N01_c39282a895aa.okW hQ e2 e3 hv hc (by decide +kernel) c1 c13 c15 c14 (by norm_num) (fun hb hU x r hx hS hr ha hb2 => near_mpmp_1 hQ hc hb hU c1 c13 c15 c14 hx hS hr ha hb2)
      · rcases le_total q.v (((42880466944 : ℤ) : ℝ) / 2^40) with c16 | c16
        · rcases le_total q.v (((35734421504 : ℤ) : ℝ) / 2^40) with c17 | c17
          · exact leafN R32_mpmp_N02_7ae416e1978c.okP R32_mpmp_N02_7ae416e1978c.okW hQ e2 e3 hv hc (by decide +kernel) c1 c13 c14 c17 (by norm_num) (fun hb hU x r hx hS hr ha hb2 => near_mpmp_2 hQ hc hb hU c1 c13 c14 c17 hx hS hr ha hb2)
          · exact leafN R32_mpmp_N03_982adf16eba8.okP R32_mpmp_N03_982adf16eba8.okW hQ e2 e3 hv hc (by decide +kernel) c1 c13 c17 c16 (by norm_num) (fun hb hU x r hx hS hr ha hb2 => near_mpmp_3 hQ hc hb hU c1 c13 c17 c16 hx hS hr ha hb2)
        · rcases le_total q.v (((50027560960 : ℤ) : ℝ) / 2^40) with c18 | c18
          · exact leafN R32_mpmp_N04_97d324528107.okP R32_mpmp_N04_97d324528107.okW hQ e2 e3 hv hc (by decide +kernel) c1 c13 c16 c18 (by norm_num) (fun hb hU x r hx hS hr ha hb2 => near_mpmp_4 hQ hc hb hU c1 c13 c16 c18 hx hS hr ha hb2)
          · exact leafN R32_mpmp_N05_c639135bdfca.okP R32_mpmp_N05_c639135bdfca.okW hQ e2 e3 hv hc (by decide +kernel) c1 c13 c18 hv1 (by norm_num) (fun hb hU x r hx hS hr ha hb2 => near_mpmp_5 hQ hc hb hU c1 c13 c18 hv1 hx hS hr ha hb2)
    · rcases le_total q.T (((21990735872 : ℤ) : ℝ) / 2^40) with c19 | c19
      · rcases le_total q.v (((28587327488 : ℤ) : ℝ) / 2^40) with c20 | c20
        · rcases le_total q.v (((14293139456 : ℤ) : ℝ) / 2^40) with c21 | c21
          · exact leafN R32_mpmp_N06_be99924eb7ee.okP R32_mpmp_N06_be99924eb7ee.okW hQ e2 e3 hv hc (by decide +kernel) c13 c19 hv0 c21 (by norm_num) (fun hb hU x r hx hS hr ha hb2 => near_mpmp_6 hQ hc hb hU c13 c19 hv0 c21 hx hS hr ha hb2)
          · exact leafN R32_mpmp_N07_4ee70ea2b510.okP R32_mpmp_N07_4ee70ea2b510.okW hQ e2 e3 hv hc (by decide +kernel) c13 c19 c21 c20 (by norm_num) (fun hb hU x r hx hS hr ha hb2 => near_mpmp_7 hQ hc hb hU c13 c19 c21 c20 hx hS hr ha hb2)
        · rcases le_total q.v (((42880466944 : ℤ) : ℝ) / 2^40) with c22 | c22
          · rcases le_total q.v (((35734421504 : ℤ) : ℝ) / 2^40) with c23 | c23
            · exact leafN R32_mpmp_N08_444bd78eabc1.okP R32_mpmp_N08_444bd78eabc1.okW hQ e2 e3 hv hc (by decide +kernel) c13 c19 c20 c23 (by norm_num) (fun hb hU x r hx hS hr ha hb2 => near_mpmp_8 hQ hc hb hU c13 c19 c20 c23 hx hS hr ha hb2)
            · exact leafN R32_mpmp_N09_242a9b4698be.okP R32_mpmp_N09_242a9b4698be.okW hQ e2 e3 hv hc (by decide +kernel) c13 c19 c23 c22 (by norm_num) (fun hb hU x r hx hS hr ha hb2 => near_mpmp_9 hQ hc hb hU c13 c19 c23 c22 hx hS hr ha hb2)
          · rcases le_total q.v (((50027560960 : ℤ) : ℝ) / 2^40) with c24 | c24
            · exact leafN R32_mpmp_N10_5c31af890104.okP R32_mpmp_N10_5c31af890104.okW hQ e2 e3 hv hc (by decide +kernel) c13 c19 c22 c24 (by norm_num) (fun hb hU x r hx hS hr ha hb2 => near_mpmp_10 hQ hc hb hU c13 c19 c22 c24 hx hS hr ha hb2)
            · exact leafN R32_mpmp_N11_ddcb26ace6f4.okP R32_mpmp_N11_ddcb26ace6f4.okW hQ e2 e3 hv hc (by decide +kernel) c13 c19 c24 hv1 (by norm_num) (fun hb hU x r hx hS hr ha hb2 => near_mpmp_11 hQ hc hb hU c13 c19 c24 hv1 hx hS hr ha hb2)
      · rcases le_total q.T (((137438953472 : ℤ) : ℝ) / 2^40) with c25 | c25
        · rcases le_total q.T (((79714844672 : ℤ) : ℝ) / 2^40) with c26 | c26
          · rcases le_total q.v (((28587327488 : ℤ) : ℝ) / 2^40) with c27 | c27
            · exact leafH R32_mpmp_H12_7d1241602051.okP R32_mpmp_H12_7d1241602051.okW hQ e2 e3 hc (by decide +kernel) c19 c26 hv0 c27 (geo_pos hQ (by norm_num) c19 c27 (by norm_num))
            · exact leafH R32_mpmp_H13_d53e5ace5a40.okP R32_mpmp_H13_d53e5ace5a40.okW hQ e2 e3 hc (by decide +kernel) c19 c26 c27 hv1 (geo_pos hQ (by norm_num) c19 hv1 (by norm_num))
          · exact leafH R32_mpmp_H14_2c6494a68441.okP R32_mpmp_H14_2c6494a68441.okW hQ e2 e3 hc (by decide +kernel) c26 c25 hv0 hv1 (geo_pos hQ (by norm_num) c26 hv1 (by norm_num))
        · rcases le_total q.T (((549755813888 : ℤ) : ℝ) / 2^40) with c28 | c28
          · rcases le_total q.T (((343597383680 : ℤ) : ℝ) / 2^40) with c29 | c29
            · exact leafH R32_mpmp_H15_7912e4fc41e3.okP R32_mpmp_H15_7912e4fc41e3.okW hQ e2 e3 hc (by decide +kernel) c25 c29 hv0 hv1 (geo_pos hQ (by norm_num) c25 hv1 (by norm_num))
            · exact leafH R32_mpmp_H16_c254d6ee0010.okP R32_mpmp_H16_c254d6ee0010.okW hQ e2 e3 hc (by decide +kernel) c29 c28 hv0 hv1 (geo_pos hQ (by norm_num) c29 hv1 (by norm_num))
          · rcases le_total q.T (((824633720832 : ℤ) : ℝ) / 2^40) with c30 | c30
            · exact leafH R32_mpmp_H17_a97a4a500ba5.okP R32_mpmp_H17_a97a4a500ba5.okW hQ e2 e3 hc (by decide +kernel) c28 c30 hv0 hv1 (geo_pos hQ (by norm_num) c28 hv1 (by norm_num))
            · exact leafH R32_mpmp_H18_1c99c75e2a4c.okP R32_mpmp_H18_1c99c75e2a4c.okW hQ e2 e3 hc (by decide +kernel) c30 hT1 hv0 hv1 (geo_pos hQ (by norm_num) c30 hv1 (by norm_num))

end P32F

#print axioms P32F.clsR_mpmp
