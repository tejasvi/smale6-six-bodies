import ClassKit
import B32_pmmp_00_4bca71e00f79
import B32_pmmp_01_f66e310323f7
import B32_pmmp_02_ddd8bb442c78
import B32_pmmp_03_fbc77a807c8a
import B32_pmmp_04_fbc8811b9779
import B32_pmmp_05_af9789f9e10b
import B32_pmmp_06_c2aa4d81710c
import B32_pmmp_07_d17cb32f9df1
import B32_pmmp_08_0dac47784bbf
import B32_pmmp_09_fced2e4ea7a6
noncomputable section

set_option autoImplicit false

/-! # Cls_pmmp (INPUT 32): the complex class s2 = 1, s3 = -1, t2 = -1, t3 = 1, 10 boxes -/

namespace P32F
open P32T P32L

theorem cls_pmmp {q : TL ℝ} (hQ : InC q) (h2 : q.s2c = 1) (h3 : q.s3c = -1) (h4 : q.t2c = -1) (h5 : q.t3c = 1) (hv : q.v ≤ 27263/524288) :
    Uq q ∧ ∀ z : Un ℂ, Ls q z → H0 q z ≠ 0 := by
  have hc : InB (clB 1 (-1) (-1) 1) (cls q) := inB_sg 1 (-1) (-1) 1 h2 h3 h4 h5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hT0 := T_lo hQ
  have hT1 := T_hi hQ
  have hv0 := v_lo hQ
  have hv1 := v_mid hv
  rcases le_total q.T (((-137438953472 : ℤ) : ℝ) / 2^40) with c1 | c1
  · rcases le_total q.T (((-549755813888 : ℤ) : ℝ) / 2^40) with c2 | c2
    · exact leafC B32_pmmp_00_4bca71e00f79.okP B32_pmmp_00_4bca71e00f79.okR hQ hc (by decide +kernel) hT0 c2 hv0 hv1
    · rcases le_total q.T (((-343597383680 : ℤ) : ℝ) / 2^40) with c3 | c3
      · exact leafC B32_pmmp_01_f66e310323f7.okP B32_pmmp_01_f66e310323f7.okR hQ hc (by decide +kernel) c2 c3 hv0 hv1
      · exact leafC B32_pmmp_02_ddd8bb442c78.okP B32_pmmp_02_ddd8bb442c78.okR hQ hc (by decide +kernel) c3 c1 hv0 hv1
  · rcases le_total q.T (((137438953472 : ℤ) : ℝ) / 2^40) with c4 | c4
    · rcases le_total q.v (((28587327488 : ℤ) : ℝ) / 2^40) with c5 | c5
      · exact leafC B32_pmmp_03_fbc77a807c8a.okP B32_pmmp_03_fbc77a807c8a.okR hQ hc (by decide +kernel) c1 c4 hv0 c5
      · rcases le_total q.T (((0 : ℤ) : ℝ) / 2^40) with c6 | c6
        · exact leafC B32_pmmp_04_fbc8811b9779.okP B32_pmmp_04_fbc8811b9779.okR hQ hc (by decide +kernel) c1 c6 c5 hv1
        · exact leafC B32_pmmp_05_af9789f9e10b.okP B32_pmmp_05_af9789f9e10b.okR hQ hc (by decide +kernel) c6 c4 c5 hv1
    · rcases le_total q.T (((343597383680 : ℤ) : ℝ) / 2^40) with c7 | c7
      · rcases le_total q.T (((240518168576 : ℤ) : ℝ) / 2^40) with c8 | c8
        · exact leafC B32_pmmp_06_c2aa4d81710c.okP B32_pmmp_06_c2aa4d81710c.okR hQ hc (by decide +kernel) c4 c8 hv0 hv1
        · exact leafC B32_pmmp_07_d17cb32f9df1.okP B32_pmmp_07_d17cb32f9df1.okR hQ hc (by decide +kernel) c8 c7 hv0 hv1
      · rcases le_total q.T (((549755813888 : ℤ) : ℝ) / 2^40) with c9 | c9
        · exact leafC B32_pmmp_08_0dac47784bbf.okP B32_pmmp_08_0dac47784bbf.okR hQ hc (by decide +kernel) c7 c9 hv0 hv1
        · exact leafC B32_pmmp_09_fced2e4ea7a6.okP B32_pmmp_09_fced2e4ea7a6.okR hQ hc (by decide +kernel) c9 hT1 hv0 hv1

end P32F

#print axioms P32F.cls_pmmp
