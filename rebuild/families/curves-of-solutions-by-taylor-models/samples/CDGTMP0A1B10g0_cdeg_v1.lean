import CDGTMP0A1BoxK_cdeg_v1
import CDGTMRowSeg10_cdeg_v1
import CDGTMLeaf_cdeg_v1

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! # CDGTMP0A1B10g0_cdeg_v1 (cdeg, r224/tm/gen_tmC_v1.py from race147i gen_tm839_v3): line P0A1, box sums of row 10, columns [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]: 11 chunks of <= 32 nonzero terms in row segments -/

open L8B.K5G L8B.ChKey L8B.CountLe C127Asm.HULit HUTM

namespace HUTM.C3P0A1.B10_00

theorem b0_0 : boxN2 UNf RNf 0 ((CDGTM.RowSeg.sg10_0.drop 0).take 4) ≤ 0 := by decide +kernel
theorem bsend0 : boxN2 UNf RNf 0 (CDGTM.RowSeg.sg10_0.drop 4) ≤ 0 := boxN2_nil UNf RNf 0 CDGTM.RowSeg.sg10_0 4 rfl
theorem bseg0 : boxN2 UNf RNf 0 CDGTM.RowSeg.sg10_0 ≤ 0 :=
  le_trans (boxN2_step UNf RNf 0 CDGTM.RowSeg.sg10_0 0 4 b0_0 bsend0) (by decide +kernel : (0 + 0) ≤ 0)
theorem browe : boxN2 UNf RNf 0 (CDGTM.RowSeg.sg10_0) ≤ 0 := bseg0
theorem bfin : boxN2 UNf RNf 0 (CdegC42iii.fK10.drop 0) ≤ 0 :=
  box_row CDGTM.RowSeg.hrow10 (le_trans browe (by decide +kernel : 0 ≤ 0))

end HUTM.C3P0A1.B10_00

namespace HUTM.C3P0A1.B10_01

theorem b0_0 : boxN2 UNf RNf 1 ((CDGTM.RowSeg.sg10_0.drop 0).take 4) ≤ 0 := by decide +kernel
theorem bsend0 : boxN2 UNf RNf 1 (CDGTM.RowSeg.sg10_0.drop 4) ≤ 0 := boxN2_nil UNf RNf 1 CDGTM.RowSeg.sg10_0 4 rfl
theorem bseg0 : boxN2 UNf RNf 1 CDGTM.RowSeg.sg10_0 ≤ 0 :=
  le_trans (boxN2_step UNf RNf 1 CDGTM.RowSeg.sg10_0 0 4 b0_0 bsend0) (by decide +kernel : (0 + 0) ≤ 0)
theorem browe : boxN2 UNf RNf 1 (CDGTM.RowSeg.sg10_0) ≤ 0 := bseg0
theorem bfin : boxN2 UNf RNf 1 (CdegC42iii.fK10.drop 0) ≤ 0 :=
  box_row CDGTM.RowSeg.hrow10 (le_trans browe (by decide +kernel : 0 ≤ 0))

end HUTM.C3P0A1.B10_01

namespace HUTM.C3P0A1.B10_02

theorem b0_0 : boxN2 UNf RNf 2 ((CDGTM.RowSeg.sg10_0.drop 0).take 4) ≤ 0 := by decide +kernel
theorem bsend0 : boxN2 UNf RNf 2 (CDGTM.RowSeg.sg10_0.drop 4) ≤ 0 := boxN2_nil UNf RNf 2 CDGTM.RowSeg.sg10_0 4 rfl
theorem bseg0 : boxN2 UNf RNf 2 CDGTM.RowSeg.sg10_0 ≤ 0 :=
  le_trans (boxN2_step UNf RNf 2 CDGTM.RowSeg.sg10_0 0 4 b0_0 bsend0) (by decide +kernel : (0 + 0) ≤ 0)
theorem browe : boxN2 UNf RNf 2 (CDGTM.RowSeg.sg10_0) ≤ 0 := bseg0
theorem bfin : boxN2 UNf RNf 2 (CdegC42iii.fK10.drop 0) ≤ 0 :=
  box_row CDGTM.RowSeg.hrow10 (le_trans browe (by decide +kernel : 0 ≤ 0))

end HUTM.C3P0A1.B10_02

namespace HUTM.C3P0A1.B10_03

theorem b0_0 : boxN2 UNf RNf 3 ((CDGTM.RowSeg.sg10_0.drop 0).take 4) ≤ 0 := by decide +kernel
theorem bsend0 : boxN2 UNf RNf 3 (CDGTM.RowSeg.sg10_0.drop 4) ≤ 0 := boxN2_nil UNf RNf 3 CDGTM.RowSeg.sg10_0 4 rfl
theorem bseg0 : boxN2 UNf RNf 3 CDGTM.RowSeg.sg10_0 ≤ 0 :=
  le_trans (boxN2_step UNf RNf 3 CDGTM.RowSeg.sg10_0 0 4 b0_0 bsend0) (by decide +kernel : (0 + 0) ≤ 0)
theorem browe : boxN2 UNf RNf 3 (CDGTM.RowSeg.sg10_0) ≤ 0 := bseg0
theorem bfin : boxN2 UNf RNf 3 (CdegC42iii.fK10.drop 0) ≤ 0 :=
  box_row CDGTM.RowSeg.hrow10 (le_trans browe (by decide +kernel : 0 ≤ 0))

end HUTM.C3P0A1.B10_03

namespace HUTM.C3P0A1.B10_04

theorem b0_0 : boxN2 UNf RNf 4 ((CDGTM.RowSeg.sg10_0.drop 0).take 4) ≤ 0 := by decide +kernel
theorem bsend0 : boxN2 UNf RNf 4 (CDGTM.RowSeg.sg10_0.drop 4) ≤ 0 := boxN2_nil UNf RNf 4 CDGTM.RowSeg.sg10_0 4 rfl
theorem bseg0 : boxN2 UNf RNf 4 CDGTM.RowSeg.sg10_0 ≤ 0 :=
  le_trans (boxN2_step UNf RNf 4 CDGTM.RowSeg.sg10_0 0 4 b0_0 bsend0) (by decide +kernel : (0 + 0) ≤ 0)
theorem browe : boxN2 UNf RNf 4 (CDGTM.RowSeg.sg10_0) ≤ 0 := bseg0
theorem bfin : boxN2 UNf RNf 4 (CdegC42iii.fK10.drop 0) ≤ 0 :=
  box_row CDGTM.RowSeg.hrow10 (le_trans browe (by decide +kernel : 0 ≤ 0))

end HUTM.C3P0A1.B10_04

namespace HUTM.C3P0A1.B10_05

theorem b0_0 : boxN2 UNf RNf 5 ((CDGTM.RowSeg.sg10_0.drop 0).take 4) ≤ 0 := by decide +kernel
theorem bsend0 : boxN2 UNf RNf 5 (CDGTM.RowSeg.sg10_0.drop 4) ≤ 0 := boxN2_nil UNf RNf 5 CDGTM.RowSeg.sg10_0 4 rfl
theorem bseg0 : boxN2 UNf RNf 5 CDGTM.RowSeg.sg10_0 ≤ 0 :=
  le_trans (boxN2_step UNf RNf 5 CDGTM.RowSeg.sg10_0 0 4 b0_0 bsend0) (by decide +kernel : (0 + 0) ≤ 0)
theorem browe : boxN2 UNf RNf 5 (CDGTM.RowSeg.sg10_0) ≤ 0 := bseg0
theorem bfin : boxN2 UNf RNf 5 (CdegC42iii.fK10.drop 0) ≤ 0 :=
  box_row CDGTM.RowSeg.hrow10 (le_trans browe (by decide +kernel : 0 ≤ 0))

end HUTM.C3P0A1.B10_05

namespace HUTM.C3P0A1.B10_06

theorem b0_0 : boxN2 UNf RNf 6 ((CDGTM.RowSeg.sg10_0.drop 0).take 4) ≤ 0 := by decide +kernel
theorem bsend0 : boxN2 UNf RNf 6 (CDGTM.RowSeg.sg10_0.drop 4) ≤ 0 := boxN2_nil UNf RNf 6 CDGTM.RowSeg.sg10_0 4 rfl
theorem bseg0 : boxN2 UNf RNf 6 CDGTM.RowSeg.sg10_0 ≤ 0 :=
  le_trans (boxN2_step UNf RNf 6 CDGTM.RowSeg.sg10_0 0 4 b0_0 bsend0) (by decide +kernel : (0 + 0) ≤ 0)
theorem browe : boxN2 UNf RNf 6 (CDGTM.RowSeg.sg10_0) ≤ 0 := bseg0
theorem bfin : boxN2 UNf RNf 6 (CdegC42iii.fK10.drop 0) ≤ 0 :=
  box_row CDGTM.RowSeg.hrow10 (le_trans browe (by decide +kernel : 0 ≤ 0))

end HUTM.C3P0A1.B10_06

namespace HUTM.C3P0A1.B10_07

theorem b0_0 : boxN2 UNf RNf 7 ((CDGTM.RowSeg.sg10_0.drop 0).take 4) ≤ 0 := by decide +kernel
theorem bsend0 : boxN2 UNf RNf 7 (CDGTM.RowSeg.sg10_0.drop 4) ≤ 0 := boxN2_nil UNf RNf 7 CDGTM.RowSeg.sg10_0 4 rfl
theorem bseg0 : boxN2 UNf RNf 7 CDGTM.RowSeg.sg10_0 ≤ 0 :=
  le_trans (boxN2_step UNf RNf 7 CDGTM.RowSeg.sg10_0 0 4 b0_0 bsend0) (by decide +kernel : (0 + 0) ≤ 0)
theorem browe : boxN2 UNf RNf 7 (CDGTM.RowSeg.sg10_0) ≤ 0 := bseg0
theorem bfin : boxN2 UNf RNf 7 (CdegC42iii.fK10.drop 0) ≤ 0 :=
  box_row CDGTM.RowSeg.hrow10 (le_trans browe (by decide +kernel : 0 ≤ 0))

end HUTM.C3P0A1.B10_07

namespace HUTM.C3P0A1.B10_08

theorem b0_0 : boxN2 UNf RNf 8 ((CDGTM.RowSeg.sg10_0.drop 0).take 4) ≤ 0 := by decide +kernel
theorem bsend0 : boxN2 UNf RNf 8 (CDGTM.RowSeg.sg10_0.drop 4) ≤ 0 := boxN2_nil UNf RNf 8 CDGTM.RowSeg.sg10_0 4 rfl
theorem bseg0 : boxN2 UNf RNf 8 CDGTM.RowSeg.sg10_0 ≤ 0 :=
  le_trans (boxN2_step UNf RNf 8 CDGTM.RowSeg.sg10_0 0 4 b0_0 bsend0) (by decide +kernel : (0 + 0) ≤ 0)
theorem browe : boxN2 UNf RNf 8 (CDGTM.RowSeg.sg10_0) ≤ 0 := bseg0
theorem bfin : boxN2 UNf RNf 8 (CdegC42iii.fK10.drop 0) ≤ 0 :=
  box_row CDGTM.RowSeg.hrow10 (le_trans browe (by decide +kernel : 0 ≤ 0))

end HUTM.C3P0A1.B10_08

namespace HUTM.C3P0A1.B10_09

theorem b0_0 : boxN2 UNf RNf 9 ((CDGTM.RowSeg.sg10_0.drop 0).take 4) ≤ 1852673427797059126777135760139006525652319754650249024631321344126610074238976 := by decide +kernel
theorem bsend0 : boxN2 UNf RNf 9 (CDGTM.RowSeg.sg10_0.drop 4) ≤ 0 := boxN2_nil UNf RNf 9 CDGTM.RowSeg.sg10_0 4 rfl
theorem bseg0 : boxN2 UNf RNf 9 CDGTM.RowSeg.sg10_0 ≤ 1852673427797059126777135760139006525652319754650249024631321344126610074238976 :=
  le_trans (boxN2_step UNf RNf 9 CDGTM.RowSeg.sg10_0 0 4 b0_0 bsend0) (by decide +kernel : (1852673427797059126777135760139006525652319754650249024631321344126610074238976 + 0) ≤ 1852673427797059126777135760139006525652319754650249024631321344126610074238976)
theorem browe : boxN2 UNf RNf 9 (CDGTM.RowSeg.sg10_0) ≤ 1852673427797059126777135760139006525652319754650249024631321344126610074238976 := bseg0
theorem bfin : boxN2 UNf RNf 9 (CdegC42iii.fK10.drop 0) ≤ 1852673427797059126777135760139006525652319754650249024631321344126610074238976 :=
  box_row CDGTM.RowSeg.hrow10 (le_trans browe (by decide +kernel : 1852673427797059126777135760139006525652319754650249024631321344126610074238976 ≤ 1852673427797059126777135760139006525652319754650249024631321344126610074238976))

end HUTM.C3P0A1.B10_09

namespace HUTM.C3P0A1.B10_10

theorem b0_0 : boxN2 UNf RNf 10 ((CDGTM.RowSeg.sg10_0.drop 0).take 4) ≤ 0 := by decide +kernel
theorem bsend0 : boxN2 UNf RNf 10 (CDGTM.RowSeg.sg10_0.drop 4) ≤ 0 := boxN2_nil UNf RNf 10 CDGTM.RowSeg.sg10_0 4 rfl
theorem bseg0 : boxN2 UNf RNf 10 CDGTM.RowSeg.sg10_0 ≤ 0 :=
  le_trans (boxN2_step UNf RNf 10 CDGTM.RowSeg.sg10_0 0 4 b0_0 bsend0) (by decide +kernel : (0 + 0) ≤ 0)
theorem browe : boxN2 UNf RNf 10 (CDGTM.RowSeg.sg10_0) ≤ 0 := bseg0
theorem bfin : boxN2 UNf RNf 10 (CdegC42iii.fK10.drop 0) ≤ 0 :=
  box_row CDGTM.RowSeg.hrow10 (le_trans browe (by decide +kernel : 0 ≤ 0))

end HUTM.C3P0A1.B10_10

#print axioms HUTM.C3P0A1.B10_00.bfin
#print axioms HUTM.C3P0A1.B10_01.bfin
#print axioms HUTM.C3P0A1.B10_02.bfin
#print axioms HUTM.C3P0A1.B10_03.bfin
#print axioms HUTM.C3P0A1.B10_04.bfin
#print axioms HUTM.C3P0A1.B10_05.bfin
#print axioms HUTM.C3P0A1.B10_06.bfin
#print axioms HUTM.C3P0A1.B10_07.bfin
#print axioms HUTM.C3P0A1.B10_08.bfin
#print axioms HUTM.C3P0A1.B10_09.bfin
#print axioms HUTM.C3P0A1.B10_10.bfin
