import C143ONR.LeafPackV1
import C143T0TM2SoundS21_tm2h1
import C143NRE1K.BT.G164039P8S0
import C143NRE1K.BT.G164039P8S1
import C143NRE1K.BT.G164039P8S2
import C143NRE1K.BT.G164039P8S3

set_option Elab.async false

namespace C143L1b.G164039.P8

open Smale6AllMasses.C143NonReal.FastCheckV2
open Smale6AllMasses.C143NonReal.TM2CheckV1

open Smale6AllMasses.C143NonReal.TM2Sound
open Smale6AllMasses.C143NonReal.CollarC.TreeG

private theorem all_cons_ok {a : Type} (f : a -> Bool) (x : a) (xs : List a)
    (hx : f x = true) (hxs : xs.all f = true) : (x :: xs).all f = true := by simp [hx, hxs]

private theorem checkSheetTreeX_split_of_ok (m2c h2 m3c h3 : Int) (sw se nw ne : SheetTree)
    (hh : (h2 % 2 == 0 && h3 % 2 == 0 && 0 < h2 && 0 < h3) = true)
    (hsw : checkSheetTreeG (checkTM2LeafX tm2h_killProd) (m2c - h2 / 2) (h2 / 2) (m3c - h3 / 2) (h3 / 2) sw = true)
    (hse : checkSheetTreeG (checkTM2LeafX tm2h_killProd) (m2c + h2 / 2) (h2 / 2) (m3c - h3 / 2) (h3 / 2) se = true)
    (hnw : checkSheetTreeG (checkTM2LeafX tm2h_killProd) (m2c - h2 / 2) (h2 / 2) (m3c + h3 / 2) (h3 / 2) nw = true)
    (hne : checkSheetTreeG (checkTM2LeafX tm2h_killProd) (m2c + h2 / 2) (h2 / 2) (m3c + h3 / 2) (h3 / 2) ne = true)
    (he : (checkTreeEdgeCompat sw se false && checkTreeEdgeCompat nw ne false &&
           checkTreeEdgeCompat sw nw true && checkTreeEdgeCompat se ne true) = true) :
    checkSheetTreeG (checkTM2LeafX tm2h_killProd) m2c h2 m3c h3 (SheetTree.split sw se nw ne) = true := by
  unfold checkSheetTreeG
  simp only [hh, Bool.not_true, Bool.false_eq_true, ite_false]
  simp only [Bool.and_eq_true] at he; simp only [Bool.and_eq_true]
  exact And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro hsw hse) hnw) hne) he.1.1.1) he.1.1.2) he.1.2) he.2

noncomputable def s105_r : SheetTree := SheetTree.split s105_r0 s105_r1 s105_r2 s105_r3
theorem s105_r_ok : checkSheetTreeG (checkTM2LeafX tm2h_killProd) 816268425261654528 2305843009213760 239807672958214528 2305843009213760 s105_r = true :=
  checkSheetTreeX_split_of_ok 816268425261654528 2305843009213760 239807672958214528 2305843009213760 s105_r0 s105_r1 s105_r2 s105_r3 (by decide +kernel)
    s105_r0_ok s105_r1_ok s105_r2_ok s105_r3_ok (by decide +kernel)

noncomputable def boxTrees : List SheetTree := [s105_r]

theorem boxTrees_ok : checkAllSheetTreesX tm2h_killProd 816268425261654528 2305843009213760 239807672958214528 2305843009213760 boxTrees = true := by
  unfold checkAllSheetTreesX boxTrees
  exact all_cons_ok _ _ _ s105_r_ok rfl

#print axioms C143L1b.G164039.P8.boxTrees_ok

end C143L1b.G164039.P8
