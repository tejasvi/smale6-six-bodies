import ClassKit
import B32_pppm_00_406f09556228
import B32_pppm_01_cae72b56b5d0
import B32_pppm_02_96b4eaa335e6
import B32_pppm_03_28ffd8ac726e
import B32_pppm_04_5757940f8e70
import B32_pppm_05_6349e197dc20
import B32_pppm_06_452cf3d73966
import B32_pppm_07_3b2a00fcbf43
import B32_pppm_08_6369f41cf081
import B32_pppm_09_f05dd308d6a1
noncomputable section

set_option autoImplicit false

/-! # Cls_pppm (INPUT 32): the complex class s2 = 1, s3 = 1, t2 = 1, t3 = -1, 10 boxes -/

namespace P32F
open P32T P32L

theorem cls_pppm {q : TL ℝ} (hQ : InC q) (h2 : q.s2c = 1) (h3 : q.s3c = 1) (h4 : q.t2c = 1) (h5 : q.t3c = -1) (hv : q.v ≤ 27263/524288) :
    Uq q ∧ ∀ z : Un ℂ, Ls q z → H0 q z ≠ 0 := by
  have hc : InB (clB 1 1 1 (-1)) (cls q) := inB_sg 1 1 1 (-1) h2 h3 h4 h5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hT0 := T_lo hQ
  have hT1 := T_hi hQ
  have hv0 := v_lo hQ
  have hv1 := v_mid hv
  rcases le_total q.T (((-137438953472 : ℤ) : ℝ) / 2^40) with c1 | c1
  · rcases le_total q.T (((-549755813888 : ℤ) : ℝ) / 2^40) with c2 | c2
    · exact leafC B32_pppm_00_406f09556228.okP B32_pppm_00_406f09556228.okR hQ hc (by decide +kernel) hT0 c2 hv0 hv1
    · rcases le_total q.T (((-343597383680 : ℤ) : ℝ) / 2^40) with c3 | c3
      · exact leafC B32_pppm_01_cae72b56b5d0.okP B32_pppm_01_cae72b56b5d0.okR hQ hc (by decide +kernel) c2 c3 hv0 hv1
      · exact leafC B32_pppm_02_96b4eaa335e6.okP B32_pppm_02_96b4eaa335e6.okR hQ hc (by decide +kernel) c3 c1 hv0 hv1
  · rcases le_total q.T (((137438953472 : ℤ) : ℝ) / 2^40) with c4 | c4
    · rcases le_total q.v (((28587327488 : ℤ) : ℝ) / 2^40) with c5 | c5
      · exact leafC B32_pppm_03_28ffd8ac726e.okP B32_pppm_03_28ffd8ac726e.okR hQ hc (by decide +kernel) c1 c4 hv0 c5
      · rcases le_total q.v (((42880466944 : ℤ) : ℝ) / 2^40) with c6 | c6
        · exact leafC B32_pppm_04_5757940f8e70.okP B32_pppm_04_5757940f8e70.okR hQ hc (by decide +kernel) c1 c4 c5 c6
        · exact leafC B32_pppm_05_6349e197dc20.okP B32_pppm_05_6349e197dc20.okR hQ hc (by decide +kernel) c1 c4 c6 hv1
    · rcases le_total q.T (((343597383680 : ℤ) : ℝ) / 2^40) with c7 | c7
      · rcases le_total q.T (((240518168576 : ℤ) : ℝ) / 2^40) with c8 | c8
        · exact leafC B32_pppm_06_452cf3d73966.okP B32_pppm_06_452cf3d73966.okR hQ hc (by decide +kernel) c4 c8 hv0 hv1
        · exact leafC B32_pppm_07_3b2a00fcbf43.okP B32_pppm_07_3b2a00fcbf43.okR hQ hc (by decide +kernel) c8 c7 hv0 hv1
      · rcases le_total q.T (((549755813888 : ℤ) : ℝ) / 2^40) with c9 | c9
        · exact leafC B32_pppm_08_6369f41cf081.okP B32_pppm_08_6369f41cf081.okR hQ hc (by decide +kernel) c7 c9 hv0 hv1
        · exact leafC B32_pppm_09_f05dd308d6a1.okP B32_pppm_09_f05dd308d6a1.okR hQ hc (by decide +kernel) c9 hT1 hv0 hv1

end P32F

#print axioms P32F.cls_pppm
