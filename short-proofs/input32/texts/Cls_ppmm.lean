import ClassKit
import B32_ppmm_00_4c2acb1e7aeb
import B32_ppmm_01_05e9c242fef1
import B32_ppmm_02_e5eaaa38833b
import B32_ppmm_03_8ccf731942e7
import B32_ppmm_04_e01609619889
import B32_ppmm_05_50a9d010da4a
import B32_ppmm_06_ba8ef916e00c
import B32_ppmm_07_cef980419dbb
import B32_ppmm_08_1ceede1f478a
import B32_ppmm_09_c279da774c8d
import B32_ppmm_10_24ed80f2b1e7
import B32_ppmm_11_5a75398097bc
import B32_ppmm_12_eaf2c97f4e07
import B32_ppmm_13_a68401f64274
import B32_ppmm_14_61a32e571d0f
import B32_ppmm_15_e6e9efa27cc6
import B32_ppmm_16_46b4ba548bca
import B32_ppmm_17_6ea0b79d3f08
import B32_ppmm_18_b9b2486cc9b5
import B32_ppmm_19_c510b7efa3d9
noncomputable section

set_option autoImplicit false

/-! # Cls_ppmm (INPUT 32): the complex class s2 = 1, s3 = 1, t2 = -1, t3 = -1, 20 boxes -/

namespace P32F
open P32T P32L

theorem cls_ppmm {q : TL ℝ} (hQ : InC q) (h2 : q.s2c = 1) (h3 : q.s3c = 1) (h4 : q.t2c = -1) (h5 : q.t3c = -1) (hv : q.v ≤ 27263/524288) :
    Uq q ∧ ∀ z : Un ℂ, Ls q z → H0 q z ≠ 0 := by
  have hc : InB (clB 1 1 (-1) (-1)) (cls q) := inB_sg 1 1 (-1) (-1) h2 h3 h4 h5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hT0 := T_lo hQ
  have hT1 := T_hi hQ
  have hv0 := v_lo hQ
  have hv1 := v_mid hv
  rcases le_total q.T (((0 : ℤ) : ℝ) / 2^40) with c1 | c1
  · rcases le_total q.T (((-343597383680 : ℤ) : ℝ) / 2^40) with c2 | c2
    · rcases le_total q.T (((-549755813888 : ℤ) : ℝ) / 2^40) with c3 | c3
      · exact leafC B32_ppmm_00_4c2acb1e7aeb.okP B32_ppmm_00_4c2acb1e7aeb.okR hQ hc (by decide +kernel) hT0 c3 hv0 hv1
      · exact leafC B32_ppmm_01_05e9c242fef1.okP B32_ppmm_01_05e9c242fef1.okR hQ hc (by decide +kernel) c3 c2 hv0 hv1
    · rcases le_total q.T (((-137438953472 : ℤ) : ℝ) / 2^40) with c4 | c4
      · rcases le_total q.T (((-240518168576 : ℤ) : ℝ) / 2^40) with c5 | c5
        · rcases le_total q.v (((28587327488 : ℤ) : ℝ) / 2^40) with c6 | c6
          · exact leafC B32_ppmm_02_e5eaaa38833b.okP B32_ppmm_02_e5eaaa38833b.okR hQ hc (by decide +kernel) c2 c5 hv0 c6
          · exact leafC B32_ppmm_04_e01609619889.okP B32_ppmm_04_e01609619889.okR hQ hc (by decide +kernel) c2 c5 c6 hv1
        · rcases le_total q.v (((28587327488 : ℤ) : ℝ) / 2^40) with c7 | c7
          · exact leafC B32_ppmm_03_8ccf731942e7.okP B32_ppmm_03_8ccf731942e7.okR hQ hc (by decide +kernel) c5 c4 hv0 c7
          · exact leafC B32_ppmm_05_50a9d010da4a.okP B32_ppmm_05_50a9d010da4a.okR hQ hc (by decide +kernel) c5 c4 c7 hv1
      · rcases le_total q.v (((28587327488 : ℤ) : ℝ) / 2^40) with c8 | c8
        · rcases le_total q.v (((14293139456 : ℤ) : ℝ) / 2^40) with c9 | c9
          · exact leafC B32_ppmm_06_ba8ef916e00c.okP B32_ppmm_06_ba8ef916e00c.okR hQ hc (by decide +kernel) c4 c1 hv0 c9
          · exact leafC B32_ppmm_07_cef980419dbb.okP B32_ppmm_07_cef980419dbb.okR hQ hc (by decide +kernel) c4 c1 c9 c8
        · rcases le_total q.v (((42880466944 : ℤ) : ℝ) / 2^40) with c10 | c10
          · exact leafC B32_ppmm_11_5a75398097bc.okP B32_ppmm_11_5a75398097bc.okR hQ hc (by decide +kernel) c4 c1 c8 c10
          · exact leafC B32_ppmm_12_eaf2c97f4e07.okP B32_ppmm_12_eaf2c97f4e07.okR hQ hc (by decide +kernel) c4 c1 c10 hv1
  · rcases le_total q.T (((137438953472 : ℤ) : ℝ) / 2^40) with c11 | c11
    · rcases le_total q.v (((28587327488 : ℤ) : ℝ) / 2^40) with c12 | c12
      · rcases le_total q.T (((68719476736 : ℤ) : ℝ) / 2^40) with c13 | c13
        · exact leafC B32_ppmm_08_1ceede1f478a.okP B32_ppmm_08_1ceede1f478a.okR hQ hc (by decide +kernel) c1 c13 hv0 c12
        · rcases le_total q.v (((14293139456 : ℤ) : ℝ) / 2^40) with c14 | c14
          · exact leafC B32_ppmm_09_c279da774c8d.okP B32_ppmm_09_c279da774c8d.okR hQ hc (by decide +kernel) c13 c11 hv0 c14
          · exact leafC B32_ppmm_10_24ed80f2b1e7.okP B32_ppmm_10_24ed80f2b1e7.okR hQ hc (by decide +kernel) c13 c11 c14 c12
      · rcases le_total q.v (((42880466944 : ℤ) : ℝ) / 2^40) with c15 | c15
        · exact leafC B32_ppmm_13_a68401f64274.okP B32_ppmm_13_a68401f64274.okR hQ hc (by decide +kernel) c1 c11 c12 c15
        · exact leafC B32_ppmm_14_61a32e571d0f.okP B32_ppmm_14_61a32e571d0f.okR hQ hc (by decide +kernel) c1 c11 c15 hv1
    · rcases le_total q.T (((240518168576 : ℤ) : ℝ) / 2^40) with c16 | c16
      · rcases le_total q.v (((28587327488 : ℤ) : ℝ) / 2^40) with c17 | c17
        · exact leafC B32_ppmm_15_e6e9efa27cc6.okP B32_ppmm_15_e6e9efa27cc6.okR hQ hc (by decide +kernel) c11 c16 hv0 c17
        · exact leafC B32_ppmm_16_46b4ba548bca.okP B32_ppmm_16_46b4ba548bca.okR hQ hc (by decide +kernel) c11 c16 c17 hv1
      · rcases le_total q.T (((343597383680 : ℤ) : ℝ) / 2^40) with c18 | c18
        · exact leafC B32_ppmm_17_6ea0b79d3f08.okP B32_ppmm_17_6ea0b79d3f08.okR hQ hc (by decide +kernel) c16 c18 hv0 hv1
        · rcases le_total q.T (((549755813888 : ℤ) : ℝ) / 2^40) with c19 | c19
          · exact leafC B32_ppmm_18_b9b2486cc9b5.okP B32_ppmm_18_b9b2486cc9b5.okR hQ hc (by decide +kernel) c18 c19 hv0 hv1
          · exact leafC B32_ppmm_19_c510b7efa3d9.okP B32_ppmm_19_c510b7efa3d9.okR hQ hc (by decide +kernel) c19 hT1 hv0 hv1

end P32F

#print axioms P32F.cls_ppmm
