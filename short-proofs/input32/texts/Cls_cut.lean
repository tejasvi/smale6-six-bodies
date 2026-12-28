import ClassKit
import B32_cut_00_e84ad58ea93a
import B32_cut_01_fcb0c4563a97
import B32_cut_02_0e54bb65b6ea
import B32_cut_03_3223cb313034
import B32_cut_04_2fd567ab1251
import B32_cut_05_dac523b4230e
import B32_cut_06_74d0fc4342f6
import B32_cut_07_97ef9ba95e64
noncomputable section

set_option autoImplicit false

/-! # Cls_cut (INPUT 32): the cut by HoldR, 8 boxes -/

namespace P32F
open P32T P32L

theorem cls_cut {q : TL ℝ} (hQ : InC q) (h0 : 27263/524288 ≤ q.v) (h1 : q.v ≤ 93009/1048576) : 0 < nhv q.toPt := by
  have hc := inB_cut hQ
  have hT0 := T_lo hQ
  have hT1 := T_hi hQ
  have hv0 := v_mid' h0
  have hv1 := v_top h1
  rcases le_total q.T (((0 : ℤ) : ℝ) / 2^40) with c1 | c1
  · rcases le_total q.T (((-549755813888 : ℤ) : ℝ) / 2^40) with c2 | c2
    · rcases le_total q.T (((-824633720832 : ℤ) : ℝ) / 2^40) with c3 | c3
      · exact leafX B32_cut_00_e84ad58ea93a.okP B32_cut_00_e84ad58ea93a.okR hQ hc (by decide +kernel) hT0 c3 hv0 hv1
      · exact leafX B32_cut_01_fcb0c4563a97.okP B32_cut_01_fcb0c4563a97.okR hQ hc (by decide +kernel) c3 c2 hv0 hv1
    · rcases le_total q.T (((-274877906944 : ℤ) : ℝ) / 2^40) with c4 | c4
      · exact leafX B32_cut_02_0e54bb65b6ea.okP B32_cut_02_0e54bb65b6ea.okR hQ hc (by decide +kernel) c2 c4 hv0 hv1
      · exact leafX B32_cut_03_3223cb313034.okP B32_cut_03_3223cb313034.okR hQ hc (by decide +kernel) c4 c1 hv0 hv1
  · rcases le_total q.T (((549755813888 : ℤ) : ℝ) / 2^40) with c5 | c5
    · rcases le_total q.T (((274877906944 : ℤ) : ℝ) / 2^40) with c6 | c6
      · exact leafX B32_cut_04_2fd567ab1251.okP B32_cut_04_2fd567ab1251.okR hQ hc (by decide +kernel) c1 c6 hv0 hv1
      · exact leafX B32_cut_05_dac523b4230e.okP B32_cut_05_dac523b4230e.okR hQ hc (by decide +kernel) c6 c5 hv0 hv1
    · rcases le_total q.T (((824633720832 : ℤ) : ℝ) / 2^40) with c7 | c7
      · exact leafX B32_cut_06_74d0fc4342f6.okP B32_cut_06_74d0fc4342f6.okR hQ hc (by decide +kernel) c5 c7 hv0 hv1
      · exact leafX B32_cut_07_97ef9ba95e64.okP B32_cut_07_97ef9ba95e64.okR hQ hc (by decide +kernel) c7 hT1 hv0 hv1

end P32F

#print axioms P32F.cls_cut
