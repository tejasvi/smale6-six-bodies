import ClassKit
import B32_mppm_00_3e8fafae17d5
import B32_mppm_01_9a122176554d
import B32_mppm_02_0bc11850ab66
import B32_mppm_03_35f65228c90b
import B32_mppm_04_15f8196bad55
import B32_mppm_05_8c17f2b5efc9
import B32_mppm_06_c8111fd91263
import B32_mppm_07_aa84a764b9a3
import B32_mppm_08_bbed28acc72e
import B32_mppm_09_82c724c7ced4
noncomputable section

set_option autoImplicit false

/-! # Cls_mppm (INPUT 32): the complex class s2 = -1, s3 = 1, t2 = 1, t3 = -1, 10 boxes -/

namespace P32F
open P32T P32L

theorem cls_mppm {q : TL ℝ} (hQ : InC q) (h2 : q.s2c = -1) (h3 : q.s3c = 1) (h4 : q.t2c = 1) (h5 : q.t3c = -1) (hv : q.v ≤ 27263/524288) :
    Uq q ∧ ∀ z : Un ℂ, Ls q z → H0 q z ≠ 0 := by
  have hc : InB (clB (-1) 1 1 (-1)) (cls q) := inB_sg (-1) 1 1 (-1) h2 h3 h4 h5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hT0 := T_lo hQ
  have hT1 := T_hi hQ
  have hv0 := v_lo hQ
  have hv1 := v_mid hv
  rcases le_total q.T (((-137438953472 : ℤ) : ℝ) / 2^40) with c1 | c1
  · rcases le_total q.T (((-549755813888 : ℤ) : ℝ) / 2^40) with c2 | c2
    · exact leafC B32_mppm_00_3e8fafae17d5.okP B32_mppm_00_3e8fafae17d5.okR hQ hc (by decide +kernel) hT0 c2 hv0 hv1
    · rcases le_total q.T (((-343597383680 : ℤ) : ℝ) / 2^40) with c3 | c3
      · exact leafC B32_mppm_01_9a122176554d.okP B32_mppm_01_9a122176554d.okR hQ hc (by decide +kernel) c2 c3 hv0 hv1
      · exact leafC B32_mppm_02_0bc11850ab66.okP B32_mppm_02_0bc11850ab66.okR hQ hc (by decide +kernel) c3 c1 hv0 hv1
  · rcases le_total q.T (((137438953472 : ℤ) : ℝ) / 2^40) with c4 | c4
    · rcases le_total q.v (((28587327488 : ℤ) : ℝ) / 2^40) with c5 | c5
      · exact leafC B32_mppm_03_35f65228c90b.okP B32_mppm_03_35f65228c90b.okR hQ hc (by decide +kernel) c1 c4 hv0 c5
      · rcases le_total q.T (((0 : ℤ) : ℝ) / 2^40) with c6 | c6
        · exact leafC B32_mppm_04_15f8196bad55.okP B32_mppm_04_15f8196bad55.okR hQ hc (by decide +kernel) c1 c6 c5 hv1
        · exact leafC B32_mppm_05_8c17f2b5efc9.okP B32_mppm_05_8c17f2b5efc9.okR hQ hc (by decide +kernel) c6 c4 c5 hv1
    · rcases le_total q.T (((343597383680 : ℤ) : ℝ) / 2^40) with c7 | c7
      · rcases le_total q.T (((240518168576 : ℤ) : ℝ) / 2^40) with c8 | c8
        · exact leafC B32_mppm_06_c8111fd91263.okP B32_mppm_06_c8111fd91263.okR hQ hc (by decide +kernel) c4 c8 hv0 hv1
        · exact leafC B32_mppm_07_aa84a764b9a3.okP B32_mppm_07_aa84a764b9a3.okR hQ hc (by decide +kernel) c8 c7 hv0 hv1
      · rcases le_total q.T (((549755813888 : ℤ) : ℝ) / 2^40) with c9 | c9
        · exact leafC B32_mppm_08_bbed28acc72e.okP B32_mppm_08_bbed28acc72e.okR hQ hc (by decide +kernel) c7 c9 hv0 hv1
        · exact leafC B32_mppm_09_82c724c7ced4.okP B32_mppm_09_82c724c7ced4.okR hQ hc (by decide +kernel) c9 hT1 hv0 hv1

end P32F

#print axioms P32F.cls_mppm
