import ClassKit
import B32_ppmp_00_757a4db07f61
import B32_ppmp_01_913f509c45ae
import B32_ppmp_02_2b6c35febc30
import B32_ppmp_03_cf3c75e6ba9a
import B32_ppmp_04_effb91e319ea
import B32_ppmp_05_e85335add548
import B32_ppmp_06_574695c3b7f5
import B32_ppmp_07_419f3533a628
import B32_ppmp_08_a614adead4b9
noncomputable section

set_option autoImplicit false

/-! # Cls_ppmp (INPUT 32): the complex class s2 = 1, s3 = 1, t2 = -1, t3 = 1, 9 boxes -/

namespace P32F
open P32T P32L

theorem cls_ppmp {q : TL ℝ} (hQ : InC q) (h2 : q.s2c = 1) (h3 : q.s3c = 1) (h4 : q.t2c = -1) (h5 : q.t3c = 1) (hv : q.v ≤ 27263/524288) :
    Uq q ∧ ∀ z : Un ℂ, Ls q z → H0 q z ≠ 0 := by
  have hc : InB (clB 1 1 (-1) 1) (cls q) := inB_sg 1 1 (-1) 1 h2 h3 h4 h5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hT0 := T_lo hQ
  have hT1 := T_hi hQ
  have hv0 := v_lo hQ
  have hv1 := v_mid hv
  rcases le_total q.T (((-549755813888 : ℤ) : ℝ) / 2^40) with c1 | c1
  · exact leafC B32_ppmp_00_757a4db07f61.okP B32_ppmp_00_757a4db07f61.okR hQ hc (by decide +kernel) hT0 c1 hv0 hv1
  · rcases le_total q.T (((137438953472 : ℤ) : ℝ) / 2^40) with c2 | c2
    · rcases le_total q.T (((-137438953472 : ℤ) : ℝ) / 2^40) with c3 | c3
      · rcases le_total q.T (((-343597383680 : ℤ) : ℝ) / 2^40) with c4 | c4
        · exact leafC B32_ppmp_01_913f509c45ae.okP B32_ppmp_01_913f509c45ae.okR hQ hc (by decide +kernel) c1 c4 hv0 hv1
        · exact leafC B32_ppmp_02_2b6c35febc30.okP B32_ppmp_02_2b6c35febc30.okR hQ hc (by decide +kernel) c4 c3 hv0 hv1
      · rcases le_total q.T (((0 : ℤ) : ℝ) / 2^40) with c5 | c5
        · exact leafC B32_ppmp_03_cf3c75e6ba9a.okP B32_ppmp_03_cf3c75e6ba9a.okR hQ hc (by decide +kernel) c3 c5 hv0 hv1
        · exact leafC B32_ppmp_04_effb91e319ea.okP B32_ppmp_04_effb91e319ea.okR hQ hc (by decide +kernel) c5 c2 hv0 hv1
    · rcases le_total q.T (((343597383680 : ℤ) : ℝ) / 2^40) with c6 | c6
      · rcases le_total q.T (((240518168576 : ℤ) : ℝ) / 2^40) with c7 | c7
        · exact leafC B32_ppmp_05_e85335add548.okP B32_ppmp_05_e85335add548.okR hQ hc (by decide +kernel) c2 c7 hv0 hv1
        · exact leafC B32_ppmp_06_574695c3b7f5.okP B32_ppmp_06_574695c3b7f5.okR hQ hc (by decide +kernel) c7 c6 hv0 hv1
      · rcases le_total q.T (((549755813888 : ℤ) : ℝ) / 2^40) with c8 | c8
        · exact leafC B32_ppmp_07_419f3533a628.okP B32_ppmp_07_419f3533a628.okR hQ hc (by decide +kernel) c6 c8 hv0 hv1
        · exact leafC B32_ppmp_08_a614adead4b9.okP B32_ppmp_08_a614adead4b9.okR hQ hc (by decide +kernel) c8 hT1 hv0 hv1

end P32F

#print axioms P32F.cls_ppmp
