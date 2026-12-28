import C143ONR.LeafPackV1
import C143T0TM2SoundS21_tm2h1
import C143NRE1K.BT.G026007P0
import C143NRE1K.BT.G026007P1
import C143NRE1K.BT.G026007P2
import C143NRE1K.BT.G026007P3
import C143NRE1K.BT.G026007P4
import C143NRE1K.BT.G026007P5
import C143NRE1K.BT.G026007P6
import C143NRE1K.BT.G026007P7
import C143NRE1K.BT.G026007P8
import C143NRE1K.BT.G026007P9
import C143NRE1K.BT.G026007P10
import C143NRE1K.BT.G026007P11
import C143NRE1K.BT.G026007P12
import C143NRE1K.BT.G026007P13

set_option Elab.async false

namespace C143L1b.G026007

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
  P0.boxTrees ++ (P1.boxTrees ++ (P2.boxTrees ++ (P3.boxTrees ++ (P4.boxTrees ++ (P5.boxTrees ++ (P6.boxTrees ++ (P7.boxTrees ++ (P8.boxTrees ++ (P9.boxTrees ++ (P10.boxTrees ++ (P11.boxTrees ++ (P12.boxTrees ++ (P13.boxTrees)))))))))))))

theorem boxTrees_ok : checkAllSheetTreesX tm2h_killProd 179855754718656768 2305843009213760 92233720368533888 2305843009213760 boxTrees = true := by
  unfold boxTrees
  exact allX_append_ok _ _ _ _ _ _ P0.boxTrees_ok (allX_append_ok _ _ _ _ _ _ P1.boxTrees_ok (allX_append_ok _ _ _ _ _ _ P2.boxTrees_ok (allX_append_ok _ _ _ _ _ _ P3.boxTrees_ok (allX_append_ok _ _ _ _ _ _ P4.boxTrees_ok (allX_append_ok _ _ _ _ _ _ P5.boxTrees_ok (allX_append_ok _ _ _ _ _ _ P6.boxTrees_ok (allX_append_ok _ _ _ _ _ _ P7.boxTrees_ok (allX_append_ok _ _ _ _ _ _ P8.boxTrees_ok (allX_append_ok _ _ _ _ _ _ P9.boxTrees_ok (allX_append_ok _ _ _ _ _ _ P10.boxTrees_ok (allX_append_ok _ _ _ _ _ _ P11.boxTrees_ok (allX_append_ok _ _ _ _ _ _ P12.boxTrees_ok (P13.boxTrees_ok)))))))))))))

#print axioms C143L1b.G026007.boxTrees_ok

end C143L1b.G026007
