import ClassKit
import B32_mpmm_00_7480cd1b03bd
import B32_mpmm_01_0bfec6ef611f
import B32_mpmm_02_da0b1c859177
import B32_mpmm_03_06d5f8d30ec8
import B32_mpmm_04_2fb11d303874
import B32_mpmm_05_2c06b9dc3236
import B32_mpmm_06_35808a4d8140
import B32_mpmm_07_d673e83a85fa
import B32_mpmm_08_6d3c2a79e7c0
import B32_mpmm_09_234776df7129
import B32_mpmm_10_f7835b9561e3
noncomputable section

set_option autoImplicit false

/-! # Cls_mpmm (INPUT 32): the complex class s2 = -1, s3 = 1, t2 = -1, t3 = -1, 11 boxes -/

namespace P32F
open P32T P32L

theorem cls_mpmm {q : TL ℝ} (hQ : InC q) (h2 : q.s2c = -1) (h3 : q.s3c = 1) (h4 : q.t2c = -1) (h5 : q.t3c = -1) (hv : q.v ≤ 27263/524288) :
    Uq q ∧ ∀ z : Un ℂ, Ls q z → H0 q z ≠ 0 := by
  have hc : InB (clB (-1) 1 (-1) (-1)) (cls q) := inB_sg (-1) 1 (-1) (-1) h2 h3 h4 h5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hT0 := T_lo hQ
  have hT1 := T_hi hQ
  have hv0 := v_lo hQ
  have hv1 := v_mid hv
  rcases le_total q.T (((0 : ℤ) : ℝ) / 2^40) with c1 | c1
  · rcases le_total q.T (((-343597383680 : ℤ) : ℝ) / 2^40) with c2 | c2
    · rcases le_total q.T (((-549755813888 : ℤ) : ℝ) / 2^40) with c3 | c3
      · exact leafC B32_mpmm_00_7480cd1b03bd.okP B32_mpmm_00_7480cd1b03bd.okR hQ hc (by decide +kernel) hT0 c3 hv0 hv1
      · exact leafC B32_mpmm_01_0bfec6ef611f.okP B32_mpmm_01_0bfec6ef611f.okR hQ hc (by decide +kernel) c3 c2 hv0 hv1
    · rcases le_total q.T (((-137438953472 : ℤ) : ℝ) / 2^40) with c4 | c4
      · exact leafC B32_mpmm_02_da0b1c859177.okP B32_mpmm_02_da0b1c859177.okR hQ hc (by decide +kernel) c2 c4 hv0 hv1
      · exact leafC B32_mpmm_03_06d5f8d30ec8.okP B32_mpmm_03_06d5f8d30ec8.okR hQ hc (by decide +kernel) c4 c1 hv0 hv1
  · rcases le_total q.T (((240518168576 : ℤ) : ℝ) / 2^40) with c5 | c5
    · rcases le_total q.T (((137438953472 : ℤ) : ℝ) / 2^40) with c6 | c6
      · rcases le_total q.v (((28587327488 : ℤ) : ℝ) / 2^40) with c7 | c7
        · exact leafC B32_mpmm_04_2fb11d303874.okP B32_mpmm_04_2fb11d303874.okR hQ hc (by decide +kernel) c1 c6 hv0 c7
        · exact leafC B32_mpmm_05_2c06b9dc3236.okP B32_mpmm_05_2c06b9dc3236.okR hQ hc (by decide +kernel) c1 c6 c7 hv1
      · exact leafC B32_mpmm_06_35808a4d8140.okP B32_mpmm_06_35808a4d8140.okR hQ hc (by decide +kernel) c6 c5 hv0 hv1
    · rcases le_total q.T (((549755813888 : ℤ) : ℝ) / 2^40) with c8 | c8
      · rcases le_total q.T (((343597383680 : ℤ) : ℝ) / 2^40) with c9 | c9
        · exact leafC B32_mpmm_07_d673e83a85fa.okP B32_mpmm_07_d673e83a85fa.okR hQ hc (by decide +kernel) c5 c9 hv0 hv1
        · exact leafC B32_mpmm_08_6d3c2a79e7c0.okP B32_mpmm_08_6d3c2a79e7c0.okR hQ hc (by decide +kernel) c9 c8 hv0 hv1
      · rcases le_total q.T (((824633720832 : ℤ) : ℝ) / 2^40) with c10 | c10
        · exact leafC B32_mpmm_09_234776df7129.okP B32_mpmm_09_234776df7129.okR hQ hc (by decide +kernel) c8 c10 hv0 hv1
        · exact leafC B32_mpmm_10_f7835b9561e3.okP B32_mpmm_10_f7835b9561e3.okR hQ hc (by decide +kernel) c10 hT1 hv0 hv1

end P32F

#print axioms P32F.cls_mpmm
