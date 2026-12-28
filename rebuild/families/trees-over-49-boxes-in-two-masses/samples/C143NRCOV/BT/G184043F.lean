import C143ONR.LeafPackV1
import C143T0TM2SoundS21_tm2h1
import C143NRCOV.BT.G184043FP0
import C143NRCOV.BT.G184043FP1
import C143NRCOV.BT.G184043FP2
import C143NRCOV.BT.G184043FP3
import C143NRCOV.BT.G184043FP4
import C143NRCOV.BT.G184043FP5
import C143NRCOV.BT.G184043FP6
import C143NRCOV.BT.G184043FP7
import C143NRCOV.BT.G184043FP8
import C143NRCOV.BT.G184043FP9
import C143NRCOV.BT.G184043FP10
import C143NRCOV.BT.G184043FP11
import C143NRCOV.BT.G184043FP12
import C143NRCOV.BT.G184043FP13
import C143NRCOV.BT.G184043FP14
import C143NRCOV.BT.G184043FP15
import C143NRCOV.BT.G184043FP16
import C143NRCOV.BT.G184043FP17

set_option Elab.async false

namespace C143NRCOV.BTF.G184043

open Smale6AllMasses.C143NonReal.FastCheckV2
open Smale6AllMasses.C143NonReal.TM2CheckV1

open Smale6AllMasses.C143NonReal.TM2Sound
open Smale6AllMasses.C143NonReal.CollarC.TreeG

private theorem allX_append_ok (m2c h2 m3c h3 : Int) (xs ys : List SheetTree)
    (hx : checkAllSheetTreesX tm2h_killProd m2c h2 m3c h3 xs = true) (hy : checkAllSheetTreesX tm2h_killProd m2c h2 m3c h3 ys = true) :
    checkAllSheetTreesX tm2h_killProd m2c h2 m3c h3 (xs ++ ys) = true := by
  unfold checkAllSheetTreesX at *
  simp [List.all_append, hx, hy]

noncomputable def boxTrees : List SheetTree :=
  P0.boxTrees ++ (P1.boxTrees ++ (P2.boxTrees ++ (P3.boxTrees ++ (P4.boxTrees ++ (P5.boxTrees ++ (P6.boxTrees ++ (P7.boxTrees ++ (P8.boxTrees ++ (P9.boxTrees ++ (P10.boxTrees ++ (P11.boxTrees ++ (P12.boxTrees ++ (P13.boxTrees ++ (P14.boxTrees ++ (P15.boxTrees ++ (P16.boxTrees ++ (P17.boxTrees)))))))))))))))))

theorem boxTrees_ok : checkAllSheetTreesX tm2h_killProd 908502145630204928 2305843009213760 258254417031924608 2305843009213760 boxTrees = true := by
  unfold boxTrees
  exact allX_append_ok _ _ _ _ _ _ P0.boxTrees_ok (allX_append_ok _ _ _ _ _ _ P1.boxTrees_ok (allX_append_ok _ _ _ _ _ _ P2.boxTrees_ok (allX_append_ok _ _ _ _ _ _ P3.boxTrees_ok (allX_append_ok _ _ _ _ _ _ P4.boxTrees_ok (allX_append_ok _ _ _ _ _ _ P5.boxTrees_ok (allX_append_ok _ _ _ _ _ _ P6.boxTrees_ok (allX_append_ok _ _ _ _ _ _ P7.boxTrees_ok (allX_append_ok _ _ _ _ _ _ P8.boxTrees_ok (allX_append_ok _ _ _ _ _ _ P9.boxTrees_ok (allX_append_ok _ _ _ _ _ _ P10.boxTrees_ok (allX_append_ok _ _ _ _ _ _ P11.boxTrees_ok (allX_append_ok _ _ _ _ _ _ P12.boxTrees_ok (allX_append_ok _ _ _ _ _ _ P13.boxTrees_ok (allX_append_ok _ _ _ _ _ _ P14.boxTrees_ok (allX_append_ok _ _ _ _ _ _ P15.boxTrees_ok (allX_append_ok _ _ _ _ _ _ P16.boxTrees_ok (P17.boxTrees_ok)))))))))))))))))

#print axioms C143NRCOV.BTF.G184043.boxTrees_ok

end C143NRCOV.BTF.G184043
