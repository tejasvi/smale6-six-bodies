import RCRK1S1ZW.X.qMj0PPs237.k0L2_1o256_7o256_XL
import RCRK1S1ZW.X.qMj0PPs237.k0L2_3o256_5o256_XL
import RCRK1S1ZW.X.qMj0PPs237.k0L2_3o256_7o256_XL
import RCRK1S1ZW.X.qMj0PPs237.k0L2_5o256_5o256_XL
import RCRK1S1ZW.X.qMj0PPs237.k0L2_5o256_7o256_XL
import RCRK1S1ZW.X.qMj0PPs237.k0L2_7o256_5o256_XL
import RCRK1S1ZW.X.qMj0PPs237.k0L3_1o512_11o512_XL
import RCRK1S1ZW.X.qMj0PPs237.k0L3_1o512_9o512_XL
import RCRK1S1ZW.X.qMj0PPs237.k0L3_3o512_11o512_XL
import RCRK1S1ZW.X.qMj0PPs237.k0L3_3o512_9o512_XL
import RCRK1S7.ZWC.GenSq
import RCRK1S7.ZWC.GenOut

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! # RCRK1S1ZW.X.qMj0PPs237.k0 (tmStage1, emit_xleaf_v2): the p35 EXCLUSION leaves of disc 0 of piece qMj0PPs237: excl_<lev>_<cr>_<ci> : False on
each planner excl square of the plan (any zeta): xself leaves = their own X cell, others split into their quarter leaves
`<quarter>_XL.quarter` (squares missing the sg disc: GenOut.out_disc). -/

namespace RCRK1S1ZW.X.qMj0PPs237.k0
open C116L.E3 C133R2 TM2L RCRK1S1 TMStage1

/-- the excl square qMj0PPs237_k0_X1_1/128_3/128 is empty -/
theorem excl_1_1o128_3o128 (c : RCOEZ.Chart) (σ : ℝ) {zw : ℂ} (P : RCRK1S7.ZW.PtZB zw σ c)
    (hA1 : InBox RCRK1S1R3.A1qMj0PPs237.bcsA1 RCRK1S1R3.A1qMj0PPs237.bhsA1 (RCRK1S1H1.R3A1.cpIn (RCKIT.EZ.toE c) (⟨(1 / 64 : ℝ), (1 / 64 : ℝ)⟩ : ℂ) (((1 / 64 : ℝ) : ℝ) : ℂ)))
    (htau : ‖(RCKIT.EZ.toE c).tau - (⟨(418023694695 / 549755813888 : ℝ), (17056013303 / 68719476736 : ℝ)⟩ : ℂ)‖ ≤ (53560189 / 536870912 : ℝ)) (hw : ‖(RCKIT.EZ.toE c).d25 / (RCKIT.EZ.toE c).d35 - (-Complex.I)‖ ≤ 67 / 5000)
    (hcell : |(RCKIT.EZ.toE c).sg.re - (1 / 128 : ℝ)| ≤ (1 / 128 : ℝ) ∧ |(RCKIT.EZ.toE c).sg.im - (3 / 128 : ℝ)| ≤ (1 / 128 : ℝ))
    (hr : (8 : ℝ) ≤ RCKIT.MRE.r13 (RCKIT.EZ.toE c) ∧ RCKIT.MRE.r13 (RCKIT.EZ.toE c) ≤ (33 / 4 : ℝ)) : False := by
  rcases le_or_gt (RCKIT.EZ.toE c).sg.re (1 / 128 : ℝ) with hx0 | hx0 <;> rcases le_or_gt (RCKIT.EZ.toE c).sg.im (3 / 128 : ℝ) with hy0 | hy0
  · have hq0_00 : |(RCKIT.EZ.toE c).sg.re - (1 / 256 : ℝ)| ≤ (1 / 256 : ℝ) ∧ |(RCKIT.EZ.toE c).sg.im - (5 / 256 : ℝ)| ≤ (1 / 256 : ℝ) := RCRK1S7.ZWC.GenSq.sq_00 hcell hx0 hy0 (by norm_num) (by norm_num) (by norm_num)
    rcases le_or_gt (RCKIT.EZ.toE c).sg.re (1 / 256 : ℝ) with hx1 | hx1 <;> rcases le_or_gt (RCKIT.EZ.toE c).sg.im (5 / 256 : ℝ) with hy1 | hy1
    · have hq1_00 : |(RCKIT.EZ.toE c).sg.re - (1 / 512 : ℝ)| ≤ (1 / 512 : ℝ) ∧ |(RCKIT.EZ.toE c).sg.im - (9 / 512 : ℝ)| ≤ (1 / 512 : ℝ) := RCRK1S7.ZWC.GenSq.sq_00 hq0_00 hx1 hy1 (by norm_num) (by norm_num) (by norm_num)
      exact RCRK1S1ZW.X.qMj0PPs237.k0L3_1o512_9o512_XL.quarter c σ P hA1 htau hw hq1_00 hr
    · have hq1_01 : |(RCKIT.EZ.toE c).sg.re - (1 / 512 : ℝ)| ≤ (1 / 512 : ℝ) ∧ |(RCKIT.EZ.toE c).sg.im - (11 / 512 : ℝ)| ≤ (1 / 512 : ℝ) := RCRK1S7.ZWC.GenSq.sq_01 hq0_00 hx1 hy1 (by norm_num) (by norm_num) (by norm_num)
      exact RCRK1S1ZW.X.qMj0PPs237.k0L3_1o512_11o512_XL.quarter c σ P hA1 htau hw hq1_01 hr
    · have hq1_10 : |(RCKIT.EZ.toE c).sg.re - (3 / 512 : ℝ)| ≤ (1 / 512 : ℝ) ∧ |(RCKIT.EZ.toE c).sg.im - (9 / 512 : ℝ)| ≤ (1 / 512 : ℝ) := RCRK1S7.ZWC.GenSq.sq_10 hq0_00 hx1 hy1 (by norm_num) (by norm_num) (by norm_num)
      exact RCRK1S1ZW.X.qMj0PPs237.k0L3_3o512_9o512_XL.quarter c σ P hA1 htau hw hq1_10 hr
    · have hq1_11 : |(RCKIT.EZ.toE c).sg.re - (3 / 512 : ℝ)| ≤ (1 / 512 : ℝ) ∧ |(RCKIT.EZ.toE c).sg.im - (11 / 512 : ℝ)| ≤ (1 / 512 : ℝ) := RCRK1S7.ZWC.GenSq.sq_11 hq0_00 hx1 hy1 (by norm_num) (by norm_num) (by norm_num)
      exact RCRK1S1ZW.X.qMj0PPs237.k0L3_3o512_11o512_XL.quarter c σ P hA1 htau hw hq1_11 hr
  · have hq0_01 : |(RCKIT.EZ.toE c).sg.re - (1 / 256 : ℝ)| ≤ (1 / 256 : ℝ) ∧ |(RCKIT.EZ.toE c).sg.im - (7 / 256 : ℝ)| ≤ (1 / 256 : ℝ) := RCRK1S7.ZWC.GenSq.sq_01 hcell hx0 hy0 (by norm_num) (by norm_num) (by norm_num)
    exact RCRK1S1ZW.X.qMj0PPs237.k0L2_1o256_7o256_XL.quarter c σ P hA1 htau hw hq0_01 hr
  · have hq0_10 : |(RCKIT.EZ.toE c).sg.re - (3 / 256 : ℝ)| ≤ (1 / 256 : ℝ) ∧ |(RCKIT.EZ.toE c).sg.im - (5 / 256 : ℝ)| ≤ (1 / 256 : ℝ) := RCRK1S7.ZWC.GenSq.sq_10 hcell hx0 hy0 (by norm_num) (by norm_num) (by norm_num)
    exact RCRK1S1ZW.X.qMj0PPs237.k0L2_3o256_5o256_XL.quarter c σ P hA1 htau hw hq0_10 hr
  · have hq0_11 : |(RCKIT.EZ.toE c).sg.re - (3 / 256 : ℝ)| ≤ (1 / 256 : ℝ) ∧ |(RCKIT.EZ.toE c).sg.im - (7 / 256 : ℝ)| ≤ (1 / 256 : ℝ) := RCRK1S7.ZWC.GenSq.sq_11 hcell hx0 hy0 (by norm_num) (by norm_num) (by norm_num)
    exact RCRK1S1ZW.X.qMj0PPs237.k0L2_3o256_7o256_XL.quarter c σ P hA1 htau hw hq0_11 hr

/-- the excl square qMj0PPs237_k0_X1_3/128_3/128 is empty -/
theorem excl_1_3o128_3o128 (c : RCOEZ.Chart) (σ : ℝ) {zw : ℂ} (P : RCRK1S7.ZW.PtZB zw σ c)
    (hA1 : InBox RCRK1S1R3.A1qMj0PPs237.bcsA1 RCRK1S1R3.A1qMj0PPs237.bhsA1 (RCRK1S1H1.R3A1.cpIn (RCKIT.EZ.toE c) (⟨(1 / 64 : ℝ), (1 / 64 : ℝ)⟩ : ℂ) (((1 / 64 : ℝ) : ℝ) : ℂ)))
    (htau : ‖(RCKIT.EZ.toE c).tau - (⟨(418023694695 / 549755813888 : ℝ), (17056013303 / 68719476736 : ℝ)⟩ : ℂ)‖ ≤ (53560189 / 536870912 : ℝ)) (hw : ‖(RCKIT.EZ.toE c).d25 / (RCKIT.EZ.toE c).d35 - (-Complex.I)‖ ≤ 67 / 5000)
    (hcell : |(RCKIT.EZ.toE c).sg.re - (3 / 128 : ℝ)| ≤ (1 / 128 : ℝ) ∧ |(RCKIT.EZ.toE c).sg.im - (3 / 128 : ℝ)| ≤ (1 / 128 : ℝ))
    (hr : (8 : ℝ) ≤ RCKIT.MRE.r13 (RCKIT.EZ.toE c) ∧ RCKIT.MRE.r13 (RCKIT.EZ.toE c) ≤ (33 / 4 : ℝ)) : False := by
  rcases le_or_gt (RCKIT.EZ.toE c).sg.re (3 / 128 : ℝ) with hx0 | hx0 <;> rcases le_or_gt (RCKIT.EZ.toE c).sg.im (3 / 128 : ℝ) with hy0 | hy0
  · have hq0_00 : |(RCKIT.EZ.toE c).sg.re - (5 / 256 : ℝ)| ≤ (1 / 256 : ℝ) ∧ |(RCKIT.EZ.toE c).sg.im - (5 / 256 : ℝ)| ≤ (1 / 256 : ℝ) := RCRK1S7.ZWC.GenSq.sq_00 hcell hx0 hy0 (by norm_num) (by norm_num) (by norm_num)
    exact RCRK1S1ZW.X.qMj0PPs237.k0L2_5o256_5o256_XL.quarter c σ P hA1 htau hw hq0_00 hr
  · have hq0_01 : |(RCKIT.EZ.toE c).sg.re - (5 / 256 : ℝ)| ≤ (1 / 256 : ℝ) ∧ |(RCKIT.EZ.toE c).sg.im - (7 / 256 : ℝ)| ≤ (1 / 256 : ℝ) := RCRK1S7.ZWC.GenSq.sq_01 hcell hx0 hy0 (by norm_num) (by norm_num) (by norm_num)
    exact RCRK1S1ZW.X.qMj0PPs237.k0L2_5o256_7o256_XL.quarter c σ P hA1 htau hw hq0_01 hr
  · have hq0_10 : |(RCKIT.EZ.toE c).sg.re - (7 / 256 : ℝ)| ≤ (1 / 256 : ℝ) ∧ |(RCKIT.EZ.toE c).sg.im - (5 / 256 : ℝ)| ≤ (1 / 256 : ℝ) := RCRK1S7.ZWC.GenSq.sq_10 hcell hx0 hy0 (by norm_num) (by norm_num) (by norm_num)
    exact RCRK1S1ZW.X.qMj0PPs237.k0L2_7o256_5o256_XL.quarter c σ P hA1 htau hw hq0_10 hr
  · have hq0_11 : |(RCKIT.EZ.toE c).sg.re - (7 / 256 : ℝ)| ≤ (1 / 256 : ℝ) ∧ |(RCKIT.EZ.toE c).sg.im - (7 / 256 : ℝ)| ≤ (1 / 256 : ℝ) := RCRK1S7.ZWC.GenSq.sq_11 hcell hx0 hy0 (by norm_num) (by norm_num) (by norm_num)
    exact (RCRK1S7.ZWC.GenOut.out_disc P.sgS (a := (3 / 128 : ℝ)) (b := (3 / 128 : ℝ)) (by norm_num) (by norm_num) (Or.inl (RCRK1S7.ZWC.GenSq.lo_of_sq hq0_11.1 (by norm_num))) (Or.inl (RCRK1S7.ZWC.GenSq.lo_of_sq hq0_11.2 (by norm_num))) (by norm_num)).elim

end RCRK1S1ZW.X.qMj0PPs237.k0

#print axioms RCRK1S1ZW.X.qMj0PPs237.k0.excl_1_1o128_3o128
#print axioms RCRK1S1ZW.X.qMj0PPs237.k0.excl_1_3o128_3o128
