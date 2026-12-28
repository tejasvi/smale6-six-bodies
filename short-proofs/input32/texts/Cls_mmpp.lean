import ClassKit
import B32_mmpp_00_f27708e467f2
import B32_mmpp_01_f3ca60e1306e
import B32_mmpp_02_ea3ecba8c340
import B32_mmpp_03_f106fd1be750
import B32_mmpp_04_0b740e741a33
import B32_mmpp_05_b7243da66cbf
import B32_mmpp_06_e38bb2be82eb
import B32_mmpp_07_2194ad9e21c9
import B32_mmpp_08_29d4f412d177
import B32_mmpp_09_82014059f4eb
import B32_mmpp_10_742adcd28b0d
import B32_mmpp_11_622735a9c67a
import B32_mmpp_12_4ba206d6c266
import B32_mmpp_13_1b4fa0f2f50d
import B32_mmpp_14_689d5f7612f4
import B32_mmpp_15_9c50573fbf3c
import B32_mmpp_16_4789e555c242
import B32_mmpp_17_c3f241f27be3
import B32_mmpp_18_9ddfc8391077
import B32_mmpp_19_4b2802b43c9e
noncomputable section

set_option autoImplicit false

/-! # Cls_mmpp (INPUT 32): the complex class s2 = -1, s3 = -1, t2 = 1, t3 = 1, 20 boxes -/

namespace P32F
open P32T P32L

theorem cls_mmpp {q : TL ℝ} (hQ : InC q) (h2 : q.s2c = -1) (h3 : q.s3c = -1) (h4 : q.t2c = 1) (h5 : q.t3c = 1) (hv : q.v ≤ 27263/524288) :
    Uq q ∧ ∀ z : Un ℂ, Ls q z → H0 q z ≠ 0 := by
  have hc : InB (clB (-1) (-1) 1 1) (cls q) := inB_sg (-1) (-1) 1 1 h2 h3 h4 h5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hT0 := T_lo hQ
  have hT1 := T_hi hQ
  have hv0 := v_lo hQ
  have hv1 := v_mid hv
  rcases le_total q.T (((0 : ℤ) : ℝ) / 2^40) with c1 | c1
  · rcases le_total q.T (((-343597383680 : ℤ) : ℝ) / 2^40) with c2 | c2
    · rcases le_total q.T (((-549755813888 : ℤ) : ℝ) / 2^40) with c3 | c3
      · exact leafC B32_mmpp_00_f27708e467f2.okP B32_mmpp_00_f27708e467f2.okR hQ hc (by decide +kernel) hT0 c3 hv0 hv1
      · exact leafC B32_mmpp_01_f3ca60e1306e.okP B32_mmpp_01_f3ca60e1306e.okR hQ hc (by decide +kernel) c3 c2 hv0 hv1
    · rcases le_total q.T (((-137438953472 : ℤ) : ℝ) / 2^40) with c4 | c4
      · rcases le_total q.T (((-240518168576 : ℤ) : ℝ) / 2^40) with c5 | c5
        · rcases le_total q.v (((28587327488 : ℤ) : ℝ) / 2^40) with c6 | c6
          · exact leafC B32_mmpp_02_ea3ecba8c340.okP B32_mmpp_02_ea3ecba8c340.okR hQ hc (by decide +kernel) c2 c5 hv0 c6
          · exact leafC B32_mmpp_04_0b740e741a33.okP B32_mmpp_04_0b740e741a33.okR hQ hc (by decide +kernel) c2 c5 c6 hv1
        · rcases le_total q.v (((28587327488 : ℤ) : ℝ) / 2^40) with c7 | c7
          · exact leafC B32_mmpp_03_f106fd1be750.okP B32_mmpp_03_f106fd1be750.okR hQ hc (by decide +kernel) c5 c4 hv0 c7
          · exact leafC B32_mmpp_05_b7243da66cbf.okP B32_mmpp_05_b7243da66cbf.okR hQ hc (by decide +kernel) c5 c4 c7 hv1
      · rcases le_total q.v (((28587327488 : ℤ) : ℝ) / 2^40) with c8 | c8
        · rcases le_total q.v (((14293139456 : ℤ) : ℝ) / 2^40) with c9 | c9
          · exact leafC B32_mmpp_06_e38bb2be82eb.okP B32_mmpp_06_e38bb2be82eb.okR hQ hc (by decide +kernel) c4 c1 hv0 c9
          · exact leafC B32_mmpp_07_2194ad9e21c9.okP B32_mmpp_07_2194ad9e21c9.okR hQ hc (by decide +kernel) c4 c1 c9 c8
        · rcases le_total q.v (((42880466944 : ℤ) : ℝ) / 2^40) with c10 | c10
          · exact leafC B32_mmpp_11_622735a9c67a.okP B32_mmpp_11_622735a9c67a.okR hQ hc (by decide +kernel) c4 c1 c8 c10
          · exact leafC B32_mmpp_12_4ba206d6c266.okP B32_mmpp_12_4ba206d6c266.okR hQ hc (by decide +kernel) c4 c1 c10 hv1
  · rcases le_total q.T (((137438953472 : ℤ) : ℝ) / 2^40) with c11 | c11
    · rcases le_total q.v (((28587327488 : ℤ) : ℝ) / 2^40) with c12 | c12
      · rcases le_total q.T (((68719476736 : ℤ) : ℝ) / 2^40) with c13 | c13
        · exact leafC B32_mmpp_08_29d4f412d177.okP B32_mmpp_08_29d4f412d177.okR hQ hc (by decide +kernel) c1 c13 hv0 c12
        · rcases le_total q.v (((14293139456 : ℤ) : ℝ) / 2^40) with c14 | c14
          · exact leafC B32_mmpp_09_82014059f4eb.okP B32_mmpp_09_82014059f4eb.okR hQ hc (by decide +kernel) c13 c11 hv0 c14
          · exact leafC B32_mmpp_10_742adcd28b0d.okP B32_mmpp_10_742adcd28b0d.okR hQ hc (by decide +kernel) c13 c11 c14 c12
      · rcases le_total q.v (((42880466944 : ℤ) : ℝ) / 2^40) with c15 | c15
        · exact leafC B32_mmpp_13_1b4fa0f2f50d.okP B32_mmpp_13_1b4fa0f2f50d.okR hQ hc (by decide +kernel) c1 c11 c12 c15
        · exact leafC B32_mmpp_14_689d5f7612f4.okP B32_mmpp_14_689d5f7612f4.okR hQ hc (by decide +kernel) c1 c11 c15 hv1
    · rcases le_total q.T (((240518168576 : ℤ) : ℝ) / 2^40) with c16 | c16
      · rcases le_total q.v (((28587327488 : ℤ) : ℝ) / 2^40) with c17 | c17
        · exact leafC B32_mmpp_15_9c50573fbf3c.okP B32_mmpp_15_9c50573fbf3c.okR hQ hc (by decide +kernel) c11 c16 hv0 c17
        · exact leafC B32_mmpp_16_4789e555c242.okP B32_mmpp_16_4789e555c242.okR hQ hc (by decide +kernel) c11 c16 c17 hv1
      · rcases le_total q.T (((343597383680 : ℤ) : ℝ) / 2^40) with c18 | c18
        · exact leafC B32_mmpp_17_c3f241f27be3.okP B32_mmpp_17_c3f241f27be3.okR hQ hc (by decide +kernel) c16 c18 hv0 hv1
        · rcases le_total q.T (((549755813888 : ℤ) : ℝ) / 2^40) with c19 | c19
          · exact leafC B32_mmpp_18_9ddfc8391077.okP B32_mmpp_18_9ddfc8391077.okR hQ hc (by decide +kernel) c18 c19 hv0 hv1
          · exact leafC B32_mmpp_19_4b2802b43c9e.okP B32_mmpp_19_4b2802b43c9e.okR hQ hc (by decide +kernel) c19 hT1 hv0 hv1

end P32F

#print axioms P32F.cls_mmpp
