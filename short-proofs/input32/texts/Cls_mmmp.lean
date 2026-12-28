import ClassKit
import B32_mmmp_00_a7ad44757011
import B32_mmmp_01_7688659fa1dd
import B32_mmmp_02_28880a0a0aff
import B32_mmmp_03_5ac4c395188f
import B32_mmmp_04_6378ec293fae
import B32_mmmp_05_758d2f8bc5ca
import B32_mmmp_06_84d2f0b4fe75
import B32_mmmp_07_a1f3e5055cf4
import B32_mmmp_08_4862ae04ab2f
import B32_mmmp_09_14ac601b0458
import B32_mmmp_10_14b3a34dbf5e
noncomputable section

set_option autoImplicit false

/-! # Cls_mmmp (INPUT 32): the complex class s2 = -1, s3 = -1, t2 = -1, t3 = 1, 11 boxes -/

namespace P32F
open P32T P32L

theorem cls_mmmp {q : TL ℝ} (hQ : InC q) (h2 : q.s2c = -1) (h3 : q.s3c = -1) (h4 : q.t2c = -1) (h5 : q.t3c = 1) (hv : q.v ≤ 27263/524288) :
    Uq q ∧ ∀ z : Un ℂ, Ls q z → H0 q z ≠ 0 := by
  have hc : InB (clB (-1) (-1) (-1) 1) (cls q) := inB_sg (-1) (-1) (-1) 1 h2 h3 h4 h5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hT0 := T_lo hQ
  have hT1 := T_hi hQ
  have hv0 := v_lo hQ
  have hv1 := v_mid hv
  rcases le_total q.T (((0 : ℤ) : ℝ) / 2^40) with c1 | c1
  · rcases le_total q.T (((-343597383680 : ℤ) : ℝ) / 2^40) with c2 | c2
    · rcases le_total q.T (((-549755813888 : ℤ) : ℝ) / 2^40) with c3 | c3
      · exact leafC B32_mmmp_00_a7ad44757011.okP B32_mmmp_00_a7ad44757011.okR hQ hc (by decide +kernel) hT0 c3 hv0 hv1
      · exact leafC B32_mmmp_01_7688659fa1dd.okP B32_mmmp_01_7688659fa1dd.okR hQ hc (by decide +kernel) c3 c2 hv0 hv1
    · rcases le_total q.T (((-137438953472 : ℤ) : ℝ) / 2^40) with c4 | c4
      · exact leafC B32_mmmp_02_28880a0a0aff.okP B32_mmmp_02_28880a0a0aff.okR hQ hc (by decide +kernel) c2 c4 hv0 hv1
      · exact leafC B32_mmmp_03_5ac4c395188f.okP B32_mmmp_03_5ac4c395188f.okR hQ hc (by decide +kernel) c4 c1 hv0 hv1
  · rcases le_total q.T (((240518168576 : ℤ) : ℝ) / 2^40) with c5 | c5
    · rcases le_total q.T (((137438953472 : ℤ) : ℝ) / 2^40) with c6 | c6
      · rcases le_total q.v (((28587327488 : ℤ) : ℝ) / 2^40) with c7 | c7
        · exact leafC B32_mmmp_04_6378ec293fae.okP B32_mmmp_04_6378ec293fae.okR hQ hc (by decide +kernel) c1 c6 hv0 c7
        · exact leafC B32_mmmp_05_758d2f8bc5ca.okP B32_mmmp_05_758d2f8bc5ca.okR hQ hc (by decide +kernel) c1 c6 c7 hv1
      · exact leafC B32_mmmp_06_84d2f0b4fe75.okP B32_mmmp_06_84d2f0b4fe75.okR hQ hc (by decide +kernel) c6 c5 hv0 hv1
    · rcases le_total q.T (((549755813888 : ℤ) : ℝ) / 2^40) with c8 | c8
      · rcases le_total q.T (((343597383680 : ℤ) : ℝ) / 2^40) with c9 | c9
        · exact leafC B32_mmmp_07_a1f3e5055cf4.okP B32_mmmp_07_a1f3e5055cf4.okR hQ hc (by decide +kernel) c5 c9 hv0 hv1
        · exact leafC B32_mmmp_08_4862ae04ab2f.okP B32_mmmp_08_4862ae04ab2f.okR hQ hc (by decide +kernel) c9 c8 hv0 hv1
      · rcases le_total q.T (((824633720832 : ℤ) : ℝ) / 2^40) with c10 | c10
        · exact leafC B32_mmmp_09_14ac601b0458.okP B32_mmmp_09_14ac601b0458.okR hQ hc (by decide +kernel) c8 c10 hv0 hv1
        · exact leafC B32_mmmp_10_14b3a34dbf5e.okP B32_mmmp_10_14b3a34dbf5e.okR hQ hc (by decide +kernel) c10 hT1 hv0 hv1

end P32F

#print axioms P32F.cls_mmmp
