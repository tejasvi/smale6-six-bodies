import ClassKit
import B32_pmmm_00_f4a4fed3dda7
import B32_pmmm_01_7cc2668e1e6c
import B32_pmmm_02_4d521aafe765
import B32_pmmm_03_334fbe7c4b6e
import B32_pmmm_04_ac6e8a4f756d
import B32_pmmm_05_d703f4170724
import B32_pmmm_06_b4221681c182
import B32_pmmm_07_d6925d705b08
import B32_pmmm_08_1b2eb3a0cae3
import B32_pmmm_09_7ba9e7e37a55
noncomputable section

set_option autoImplicit false

/-! # Cls_pmmm (INPUT 32): the complex class s2 = 1, s3 = -1, t2 = -1, t3 = -1, 10 boxes -/

namespace P32F
open P32T P32L

theorem cls_pmmm {q : TL ℝ} (hQ : InC q) (h2 : q.s2c = 1) (h3 : q.s3c = -1) (h4 : q.t2c = -1) (h5 : q.t3c = -1) (hv : q.v ≤ 27263/524288) :
    Uq q ∧ ∀ z : Un ℂ, Ls q z → H0 q z ≠ 0 := by
  have hc : InB (clB 1 (-1) (-1) (-1)) (cls q) := inB_sg 1 (-1) (-1) (-1) h2 h3 h4 h5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hT0 := T_lo hQ
  have hT1 := T_hi hQ
  have hv0 := v_lo hQ
  have hv1 := v_mid hv
  rcases le_total q.T (((-137438953472 : ℤ) : ℝ) / 2^40) with c1 | c1
  · rcases le_total q.T (((-549755813888 : ℤ) : ℝ) / 2^40) with c2 | c2
    · exact leafC B32_pmmm_00_f4a4fed3dda7.okP B32_pmmm_00_f4a4fed3dda7.okR hQ hc (by decide +kernel) hT0 c2 hv0 hv1
    · rcases le_total q.T (((-343597383680 : ℤ) : ℝ) / 2^40) with c3 | c3
      · exact leafC B32_pmmm_01_7cc2668e1e6c.okP B32_pmmm_01_7cc2668e1e6c.okR hQ hc (by decide +kernel) c2 c3 hv0 hv1
      · exact leafC B32_pmmm_02_4d521aafe765.okP B32_pmmm_02_4d521aafe765.okR hQ hc (by decide +kernel) c3 c1 hv0 hv1
  · rcases le_total q.T (((137438953472 : ℤ) : ℝ) / 2^40) with c4 | c4
    · rcases le_total q.v (((28587327488 : ℤ) : ℝ) / 2^40) with c5 | c5
      · exact leafC B32_pmmm_03_334fbe7c4b6e.okP B32_pmmm_03_334fbe7c4b6e.okR hQ hc (by decide +kernel) c1 c4 hv0 c5
      · rcases le_total q.v (((42880466944 : ℤ) : ℝ) / 2^40) with c6 | c6
        · exact leafC B32_pmmm_04_ac6e8a4f756d.okP B32_pmmm_04_ac6e8a4f756d.okR hQ hc (by decide +kernel) c1 c4 c5 c6
        · exact leafC B32_pmmm_05_d703f4170724.okP B32_pmmm_05_d703f4170724.okR hQ hc (by decide +kernel) c1 c4 c6 hv1
    · rcases le_total q.T (((343597383680 : ℤ) : ℝ) / 2^40) with c7 | c7
      · rcases le_total q.T (((240518168576 : ℤ) : ℝ) / 2^40) with c8 | c8
        · exact leafC B32_pmmm_06_b4221681c182.okP B32_pmmm_06_b4221681c182.okR hQ hc (by decide +kernel) c4 c8 hv0 hv1
        · exact leafC B32_pmmm_07_d6925d705b08.okP B32_pmmm_07_d6925d705b08.okR hQ hc (by decide +kernel) c8 c7 hv0 hv1
      · rcases le_total q.T (((549755813888 : ℤ) : ℝ) / 2^40) with c9 | c9
        · exact leafC B32_pmmm_08_1b2eb3a0cae3.okP B32_pmmm_08_1b2eb3a0cae3.okR hQ hc (by decide +kernel) c7 c9 hv0 hv1
        · exact leafC B32_pmmm_09_7ba9e7e37a55.okP B32_pmmm_09_7ba9e7e37a55.okR hQ hc (by decide +kernel) c9 hT1 hv0 hv1

end P32F

#print axioms P32F.cls_pmmm
