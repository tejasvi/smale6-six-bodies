import C143ONR.LeafPackV1
import C143E4H.FamE4HV1
import C143E4HU.MS_101S001_r0
import C143E4HU.MS_101S001_r1
import C143E4HU.MS_101S001_r2
import C143E4HU.MS_101S001_r3

set_option Elab.async false
set_option maxRecDepth 20000

namespace C143E4HU.S_101.P1

open Smale6AllMasses.C143NonReal.FastCheckV2
open Smale6AllMasses.C143NonReal.TM2CheckV1
open Smale6AllMasses.C143NonReal.CollarC.TreeG

private theorem checkSheetTreeG_split_of_ok (LC : Int -> Int -> Int -> Int -> TM2LeafCert -> Bool)
    (m2c h2 m3c h3 : Int) (sw se nw ne : SheetTree)
    (hh : (h2 % 2 == 0 && h3 % 2 == 0 && 0 < h2 && 0 < h3) = true)
    (hsw : checkSheetTreeG LC (m2c - h2 / 2) (h2 / 2) (m3c - h3 / 2) (h3 / 2) sw = true)
    (hse : checkSheetTreeG LC (m2c + h2 / 2) (h2 / 2) (m3c - h3 / 2) (h3 / 2) se = true)
    (hnw : checkSheetTreeG LC (m2c - h2 / 2) (h2 / 2) (m3c + h3 / 2) (h3 / 2) nw = true)
    (hne : checkSheetTreeG LC (m2c + h2 / 2) (h2 / 2) (m3c + h3 / 2) (h3 / 2) ne = true)
    (he : (checkTreeEdgeCompat sw se false && checkTreeEdgeCompat nw ne false &&
           checkTreeEdgeCompat sw nw true && checkTreeEdgeCompat se ne true) = true) :
    checkSheetTreeG LC m2c h2 m3c h3 (SheetTree.split sw se nw ne) = true := by
  unfold checkSheetTreeG
  simp only [hh, Bool.not_true, Bool.false_eq_true, ite_false]
  simp only [Bool.and_eq_true] at he; simp only [Bool.and_eq_true]
  exact And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro hsw hse) hnw) hne) he.1.1.1) he.1.1.2) he.1.2) he.2

private theorem allG_cons_ok {a : Type} (f : a -> Bool) (x : a) (xs : List a)
    (hx : f x = true) (hxs : xs.all f = true) : (x :: xs).all f = true := by simp [hx, hxs]

private theorem allG_append_ok {a : Type} (f : a -> Bool) (xs ys : List a)
    (hx : xs.all f = true) (hy : ys.all f = true) : (xs ++ ys).all f = true := by
  simp [List.all_append, hx, hy]

noncomputable def s001_r : SheetTree := SheetTree.split C143E4HU.S_101.S001_r0.s001_r0 C143E4HU.S_101.S001_r1.s001_r1 C143E4HU.S_101.S001_r2.s001_r2 C143E4HU.S_101.S001_r3.s001_r3
theorem s001_r_ok : checkSheetTreeG Smale6AllMasses.C143NonReal.CollarC.FamE4H.LCE4bS2 1151795604700004352 1125899906842624 144115188075855872 144115188075855872 s001_r = true :=
  checkSheetTreeG_split_of_ok Smale6AllMasses.C143NonReal.CollarC.FamE4H.LCE4bS2 1151795604700004352 1125899906842624 144115188075855872 144115188075855872 C143E4HU.S_101.S001_r0.s001_r0 C143E4HU.S_101.S001_r1.s001_r1 C143E4HU.S_101.S001_r2.s001_r2 C143E4HU.S_101.S001_r3.s001_r3 (by decide +kernel)
    C143E4HU.S_101.S001_r0.s001_r0_ok C143E4HU.S_101.S001_r1.s001_r1_ok C143E4HU.S_101.S001_r2.s001_r2_ok C143E4HU.S_101.S001_r3.s001_r3_ok (by decide +kernel)
noncomputable def b001 : List SheetTree := [s001_r]
theorem b001_ok : (b001).all (checkSheetTreeG Smale6AllMasses.C143NonReal.CollarC.FamE4H.LCE4bS2 1151795604700004352 1125899906842624 144115188075855872 144115188075855872) = true :=
  allG_cons_ok _ _ _ s001_r_ok rfl

noncomputable def trees : List SheetTree :=
  b001

theorem trees_ok : trees.all (checkSheetTreeG Smale6AllMasses.C143NonReal.CollarC.FamE4H.LCE4bS2 1151795604700004352 1125899906842624 144115188075855872 144115188075855872) = true := by
  unfold trees
  exact b001_ok

#print axioms C143E4HU.S_101.P1.trees_ok

end C143E4HU.S_101.P1
