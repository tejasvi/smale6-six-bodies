import ClassKit
import B32_mppp_00_f533db5c4b47
import B32_mppp_01_d60c184cb4cd
import B32_mppp_02_56933dd23737
import B32_mppp_03_f6912e07cd95
import B32_mppp_04_c5d4f38e63a7
import B32_mppp_05_3faa56add80b
import B32_mppp_06_113b0eff7515
import B32_mppp_07_a0289a97c760
import B32_mppp_08_130fdea74049
noncomputable section

set_option autoImplicit false

/-! # Cls_mppp (INPUT 32): the complex class s2 = -1, s3 = 1, t2 = 1, t3 = 1, 9 boxes -/

namespace P32F
open P32T P32L

theorem cls_mppp {q : TL ℝ} (hQ : InC q) (h2 : q.s2c = -1) (h3 : q.s3c = 1) (h4 : q.t2c = 1) (h5 : q.t3c = 1) (hv : q.v ≤ 27263/524288) :
    Uq q ∧ ∀ z : Un ℂ, Ls q z → H0 q z ≠ 0 := by
  have hc : InB (clB (-1) 1 1 1) (cls q) := inB_sg (-1) 1 1 1 h2 h3 h4 h5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hT0 := T_lo hQ
  have hT1 := T_hi hQ
  have hv0 := v_lo hQ
  have hv1 := v_mid hv
  rcases le_total q.T (((-549755813888 : ℤ) : ℝ) / 2^40) with c1 | c1
  · exact leafC B32_mppp_00_f533db5c4b47.okP B32_mppp_00_f533db5c4b47.okR hQ hc (by decide +kernel) hT0 c1 hv0 hv1
  · rcases le_total q.T (((137438953472 : ℤ) : ℝ) / 2^40) with c2 | c2
    · rcases le_total q.T (((-137438953472 : ℤ) : ℝ) / 2^40) with c3 | c3
      · rcases le_total q.T (((-343597383680 : ℤ) : ℝ) / 2^40) with c4 | c4
        · exact leafC B32_mppp_01_d60c184cb4cd.okP B32_mppp_01_d60c184cb4cd.okR hQ hc (by decide +kernel) c1 c4 hv0 hv1
        · exact leafC B32_mppp_02_56933dd23737.okP B32_mppp_02_56933dd23737.okR hQ hc (by decide +kernel) c4 c3 hv0 hv1
      · rcases le_total q.T (((0 : ℤ) : ℝ) / 2^40) with c5 | c5
        · exact leafC B32_mppp_03_f6912e07cd95.okP B32_mppp_03_f6912e07cd95.okR hQ hc (by decide +kernel) c3 c5 hv0 hv1
        · exact leafC B32_mppp_04_c5d4f38e63a7.okP B32_mppp_04_c5d4f38e63a7.okR hQ hc (by decide +kernel) c5 c2 hv0 hv1
    · rcases le_total q.T (((343597383680 : ℤ) : ℝ) / 2^40) with c6 | c6
      · rcases le_total q.T (((240518168576 : ℤ) : ℝ) / 2^40) with c7 | c7
        · exact leafC B32_mppp_05_3faa56add80b.okP B32_mppp_05_3faa56add80b.okR hQ hc (by decide +kernel) c2 c7 hv0 hv1
        · exact leafC B32_mppp_06_113b0eff7515.okP B32_mppp_06_113b0eff7515.okR hQ hc (by decide +kernel) c7 c6 hv0 hv1
      · rcases le_total q.T (((549755813888 : ℤ) : ℝ) / 2^40) with c8 | c8
        · exact leafC B32_mppp_07_a0289a97c760.okP B32_mppp_07_a0289a97c760.okR hQ hc (by decide +kernel) c6 c8 hv0 hv1
        · exact leafC B32_mppp_08_130fdea74049.okP B32_mppp_08_130fdea74049.okR hQ hc (by decide +kernel) c8 hT1 hv0 hv1

end P32F

#print axioms P32F.cls_mppp
