import C143ONR.LeafPackV1
import C143T0TM2SoundS21_tm2h1
import C143L1b.MVF0001X
import C143NRCOV.BTA.G022001P0

set_option Elab.async false

namespace C143NRCOV.BTA.G022001

open Smale6AllMasses.C143NonReal.FastCheckV2
open Smale6AllMasses.C143NonReal.TM2CheckV1

open Smale6AllMasses.C143NonReal.TM2Sound
open Smale6AllMasses.C143NonReal.CollarC.TreeG

private theorem allX_append_ok (m2c h2 m3c h3 : Int) (xs ys : List SheetTree)
    (hx : checkAllSheetTreesX tm2h_killProd m2c h2 m3c h3 xs = true) (hy : checkAllSheetTreesX tm2h_killProd m2c h2 m3c h3 ys = true) :
    checkAllSheetTreesX tm2h_killProd m2c h2 m3c h3 (xs ++ ys) = true := by
  unfold checkAllSheetTreesX at *
  simp [List.all_append, hx, hy]

/-- the old list C143L1b.G022001 (module C143L1b.MVF0001X) and one more tree -/
noncomputable def boxTrees : List SheetTree := C143L1b.G022001.boxTrees ++ P0.boxTrees

theorem boxTrees_ok : checkAllSheetTreesX tm2h_killProd 161409010644946688 2305843009213760 64563604257968768 2305843009213760 boxTrees = true := by
  unfold boxTrees
  exact allX_append_ok _ _ _ _ _ _ C143L1b.G022001.boxTrees_ok P0.boxTrees_ok

#print axioms C143NRCOV.BTA.G022001.boxTrees_ok

end C143NRCOV.BTA.G022001
