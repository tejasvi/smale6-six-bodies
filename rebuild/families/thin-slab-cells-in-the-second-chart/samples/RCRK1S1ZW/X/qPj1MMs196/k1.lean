import RCRK1S1ZW.X.qPj1MMs196.k1L2_m5o256_m3o256_XL
import RCRK1S1ZW.X.qPj1MMs196.k1L2_m5o256_m5o256_XL
import RCRK1S1ZW.X.qPj1MMs196.k1L2_m5o256_m7o256_XL
import RCRK1S1ZW.X.qPj1MMs196.k1L2_m7o256_m1o256_XL
import RCRK1S1ZW.X.qPj1MMs196.k1L2_m7o256_m3o256_XL
import RCRK1S1ZW.X.qPj1MMs196.k1L2_m7o256_m5o256_XL
import RCRK1S1ZW.X.qPj1MMs196.k1L3_m11o512_m1o512_XL
import RCRK1S1ZW.X.qPj1MMs196.k1L3_m11o512_m3o512_XL
import RCRK1S1ZW.X.qPj1MMs196.k1L3_m9o512_m1o512_XL
import RCRK1S1ZW.X.qPj1MMs196.k1L3_m9o512_m3o512_XL
import RCRK1S7.ZWC.GenSq
import RCRK1S7.ZWC.GenOut

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! # RCRK1S1ZW.X.qPj1MMs196.k1 (tmStage1, emit_xleaf_v3): the p35 EXCLUSION leaves of disc 1 of piece qPj1MMs196: excl_<lev>_<cr>_<ci> : False on
each planner excl square of the plan (any zeta): xself leaves = their own X cell, others split into their quarter leaves
`<quarter>_XL.quarter` (squares missing the sg disc: GenOut.out_disc). -/

namespace RCRK1S1ZW.X.qPj1MMs196.k1
open C116L.E3 C133R2 TM2L RCRK1S1 TMStage1

/-- the excl square qPj1MMs196_k1_X1_-3/128_-1/128 is empty -/
theorem excl_1_m3o128_m1o128 (c : RCOEZ.Chart) (σ : ℝ) {zw : ℂ} (P : RCRK1S7.ZW.PtZB zw σ c)
    (hA1 : InBox RCRK1S1R3.A1qPj1MMs196.bcsA1 RCRK1S1R3.A1qPj1MMs196.bhsA1 (RCRK1S1H1.R3A1.cpIn (RCKIT.EZ.toE c) (⟨(-1 / 64 : ℝ), (-1 / 64 : ℝ)⟩ : ℂ) (((1 / 64 : ℝ) : ℝ) : ℂ)))
    (htau : ‖(RCKIT.EZ.toE c).tau - (⟨(-339516626265102907567573699 / 618970019642690137449562112 : ℝ), (307706044641317275660767805 / 618970019642690137449562112 : ℝ)⟩ : ℂ)‖ ≤ (113898299 / 1073741824 : ℝ)) (hw : ‖(RCKIT.EZ.toE c).d25 / (RCKIT.EZ.toE c).d35 - Complex.I‖ ≤ 67 / 5000)
    (hcell : |(RCKIT.EZ.toE c).sg.re - (-3 / 128 : ℝ)| ≤ (1 / 128 : ℝ) ∧ |(RCKIT.EZ.toE c).sg.im - (-1 / 128 : ℝ)| ≤ (1 / 128 : ℝ))
    (hr : (55 / 16 : ℝ) ≤ RCKIT.MRE.r13 (RCKIT.EZ.toE c) ∧ RCKIT.MRE.r13 (RCKIT.EZ.toE c) ≤ (7 / 2 : ℝ)) : False := by
  rcases le_or_gt (RCKIT.EZ.toE c).sg.re (-3 / 128 : ℝ) with hx0 | hx0 <;> rcases le_or_gt (RCKIT.EZ.toE c).sg.im (-1 / 128 : ℝ) with hy0 | hy0
  · have hq0_00 : |(RCKIT.EZ.toE c).sg.re - (-7 / 256 : ℝ)| ≤ (1 / 256 : ℝ) ∧ |(RCKIT.EZ.toE c).sg.im - (-3 / 256 : ℝ)| ≤ (1 / 256 : ℝ) := RCRK1S7.ZWC.GenSq.sq_00 hcell hx0 hy0 (by norm_num) (by norm_num) (by norm_num)
    exact RCRK1S1ZW.X.qPj1MMs196.k1L2_m7o256_m3o256_XL.quarter c σ P hA1 htau hw hq0_00 hr
  · have hq0_01 : |(RCKIT.EZ.toE c).sg.re - (-7 / 256 : ℝ)| ≤ (1 / 256 : ℝ) ∧ |(RCKIT.EZ.toE c).sg.im - (-1 / 256 : ℝ)| ≤ (1 / 256 : ℝ) := RCRK1S7.ZWC.GenSq.sq_01 hcell hx0 hy0 (by norm_num) (by norm_num) (by norm_num)
    exact RCRK1S1ZW.X.qPj1MMs196.k1L2_m7o256_m1o256_XL.quarter c σ P hA1 htau hw hq0_01 hr
  · have hq0_10 : |(RCKIT.EZ.toE c).sg.re - (-5 / 256 : ℝ)| ≤ (1 / 256 : ℝ) ∧ |(RCKIT.EZ.toE c).sg.im - (-3 / 256 : ℝ)| ≤ (1 / 256 : ℝ) := RCRK1S7.ZWC.GenSq.sq_10 hcell hx0 hy0 (by norm_num) (by norm_num) (by norm_num)
    exact RCRK1S1ZW.X.qPj1MMs196.k1L2_m5o256_m3o256_XL.quarter c σ P hA1 htau hw hq0_10 hr
  · have hq0_11 : |(RCKIT.EZ.toE c).sg.re - (-5 / 256 : ℝ)| ≤ (1 / 256 : ℝ) ∧ |(RCKIT.EZ.toE c).sg.im - (-1 / 256 : ℝ)| ≤ (1 / 256 : ℝ) := RCRK1S7.ZWC.GenSq.sq_11 hcell hx0 hy0 (by norm_num) (by norm_num) (by norm_num)
    rcases le_or_gt (RCKIT.EZ.toE c).sg.re (-5 / 256 : ℝ) with hx1 | hx1 <;> rcases le_or_gt (RCKIT.EZ.toE c).sg.im (-1 / 256 : ℝ) with hy1 | hy1
    · have hq1_00 : |(RCKIT.EZ.toE c).sg.re - (-11 / 512 : ℝ)| ≤ (1 / 512 : ℝ) ∧ |(RCKIT.EZ.toE c).sg.im - (-3 / 512 : ℝ)| ≤ (1 / 512 : ℝ) := RCRK1S7.ZWC.GenSq.sq_00 hq0_11 hx1 hy1 (by norm_num) (by norm_num) (by norm_num)
      exact RCRK1S1ZW.X.qPj1MMs196.k1L3_m11o512_m3o512_XL.quarter c σ P hA1 htau hw hq1_00 hr
    · have hq1_01 : |(RCKIT.EZ.toE c).sg.re - (-11 / 512 : ℝ)| ≤ (1 / 512 : ℝ) ∧ |(RCKIT.EZ.toE c).sg.im - (-1 / 512 : ℝ)| ≤ (1 / 512 : ℝ) := RCRK1S7.ZWC.GenSq.sq_01 hq0_11 hx1 hy1 (by norm_num) (by norm_num) (by norm_num)
      exact RCRK1S1ZW.X.qPj1MMs196.k1L3_m11o512_m1o512_XL.quarter c σ P hA1 htau hw hq1_01 hr
    · have hq1_10 : |(RCKIT.EZ.toE c).sg.re - (-9 / 512 : ℝ)| ≤ (1 / 512 : ℝ) ∧ |(RCKIT.EZ.toE c).sg.im - (-3 / 512 : ℝ)| ≤ (1 / 512 : ℝ) := RCRK1S7.ZWC.GenSq.sq_10 hq0_11 hx1 hy1 (by norm_num) (by norm_num) (by norm_num)
      exact RCRK1S1ZW.X.qPj1MMs196.k1L3_m9o512_m3o512_XL.quarter c σ P hA1 htau hw hq1_10 hr
    · have hq1_11 : |(RCKIT.EZ.toE c).sg.re - (-9 / 512 : ℝ)| ≤ (1 / 512 : ℝ) ∧ |(RCKIT.EZ.toE c).sg.im - (-1 / 512 : ℝ)| ≤ (1 / 512 : ℝ) := RCRK1S7.ZWC.GenSq.sq_11 hq0_11 hx1 hy1 (by norm_num) (by norm_num) (by norm_num)
      exact RCRK1S1ZW.X.qPj1MMs196.k1L3_m9o512_m1o512_XL.quarter c σ P hA1 htau hw hq1_11 hr

/-- the excl square qPj1MMs196_k1_X1_-3/128_-3/128 is empty -/
theorem excl_1_m3o128_m3o128 (c : RCOEZ.Chart) (σ : ℝ) {zw : ℂ} (P : RCRK1S7.ZW.PtZB zw σ c)
    (hA1 : InBox RCRK1S1R3.A1qPj1MMs196.bcsA1 RCRK1S1R3.A1qPj1MMs196.bhsA1 (RCRK1S1H1.R3A1.cpIn (RCKIT.EZ.toE c) (⟨(-1 / 64 : ℝ), (-1 / 64 : ℝ)⟩ : ℂ) (((1 / 64 : ℝ) : ℝ) : ℂ)))
    (htau : ‖(RCKIT.EZ.toE c).tau - (⟨(-339516626265102907567573699 / 618970019642690137449562112 : ℝ), (307706044641317275660767805 / 618970019642690137449562112 : ℝ)⟩ : ℂ)‖ ≤ (113898299 / 1073741824 : ℝ)) (hw : ‖(RCKIT.EZ.toE c).d25 / (RCKIT.EZ.toE c).d35 - Complex.I‖ ≤ 67 / 5000)
    (hcell : |(RCKIT.EZ.toE c).sg.re - (-3 / 128 : ℝ)| ≤ (1 / 128 : ℝ) ∧ |(RCKIT.EZ.toE c).sg.im - (-3 / 128 : ℝ)| ≤ (1 / 128 : ℝ))
    (hr : (55 / 16 : ℝ) ≤ RCKIT.MRE.r13 (RCKIT.EZ.toE c) ∧ RCKIT.MRE.r13 (RCKIT.EZ.toE c) ≤ (7 / 2 : ℝ)) : False := by
  rcases le_or_gt (RCKIT.EZ.toE c).sg.re (-3 / 128 : ℝ) with hx0 | hx0 <;> rcases le_or_gt (RCKIT.EZ.toE c).sg.im (-3 / 128 : ℝ) with hy0 | hy0
  · have hq0_00 : |(RCKIT.EZ.toE c).sg.re - (-7 / 256 : ℝ)| ≤ (1 / 256 : ℝ) ∧ |(RCKIT.EZ.toE c).sg.im - (-7 / 256 : ℝ)| ≤ (1 / 256 : ℝ) := RCRK1S7.ZWC.GenSq.sq_00 hcell hx0 hy0 (by norm_num) (by norm_num) (by norm_num)
    exact (RCRK1S7.ZWC.GenOut.out_disc P.sgS (a := (3 / 128 : ℝ)) (b := (3 / 128 : ℝ)) (by norm_num) (by norm_num) (Or.inr (RCRK1S7.ZWC.GenSq.hi_of_sq hq0_00.1 (by norm_num))) (Or.inr (RCRK1S7.ZWC.GenSq.hi_of_sq hq0_00.2 (by norm_num))) (by norm_num)).elim
  · have hq0_01 : |(RCKIT.EZ.toE c).sg.re - (-7 / 256 : ℝ)| ≤ (1 / 256 : ℝ) ∧ |(RCKIT.EZ.toE c).sg.im - (-5 / 256 : ℝ)| ≤ (1 / 256 : ℝ) := RCRK1S7.ZWC.GenSq.sq_01 hcell hx0 hy0 (by norm_num) (by norm_num) (by norm_num)
    exact RCRK1S1ZW.X.qPj1MMs196.k1L2_m7o256_m5o256_XL.quarter c σ P hA1 htau hw hq0_01 hr
  · have hq0_10 : |(RCKIT.EZ.toE c).sg.re - (-5 / 256 : ℝ)| ≤ (1 / 256 : ℝ) ∧ |(RCKIT.EZ.toE c).sg.im - (-7 / 256 : ℝ)| ≤ (1 / 256 : ℝ) := RCRK1S7.ZWC.GenSq.sq_10 hcell hx0 hy0 (by norm_num) (by norm_num) (by norm_num)
    exact RCRK1S1ZW.X.qPj1MMs196.k1L2_m5o256_m7o256_XL.quarter c σ P hA1 htau hw hq0_10 hr
  · have hq0_11 : |(RCKIT.EZ.toE c).sg.re - (-5 / 256 : ℝ)| ≤ (1 / 256 : ℝ) ∧ |(RCKIT.EZ.toE c).sg.im - (-5 / 256 : ℝ)| ≤ (1 / 256 : ℝ) := RCRK1S7.ZWC.GenSq.sq_11 hcell hx0 hy0 (by norm_num) (by norm_num) (by norm_num)
    exact RCRK1S1ZW.X.qPj1MMs196.k1L2_m5o256_m5o256_XL.quarter c σ P hA1 htau hw hq0_11 hr

end RCRK1S1ZW.X.qPj1MMs196.k1

#print axioms RCRK1S1ZW.X.qPj1MMs196.k1.excl_1_m3o128_m1o128
#print axioms RCRK1S1ZW.X.qPj1MMs196.k1.excl_1_m3o128_m3o128
