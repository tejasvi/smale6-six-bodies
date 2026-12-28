import C143C3D.MD3_00P0
import C143C3D.MD3_00P1
import C143C3D.MD3_00P2
import C143C3D.MD3_00P3
import C143C3D.MD3_00P4
import C143C3D.MD3_00P5
import C143C3D.MD3_00P6
import C143C3D.MD3_00P7
import C143C3D.MD3_00P8
import C143C3D.MD3_00P9

set_option Elab.async false
set_option maxRecDepth 20000

namespace C143C3D.D3_00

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

noncomputable def boxTrees : List SheetTree :=
  C143C3D.D3_00.P0.b000 ++ (C143C3D.D3_00.P1.b001 ++ (C143C3D.D3_00.P2.b002 ++ (C143C3D.D3_00.P2.b003 ++ (C143C3D.D3_00.P2.b004 ++ (C143C3D.D3_00.P2.b005 ++ (C143C3D.D3_00.P2.b006 ++ (C143C3D.D3_00.P2.b007 ++ (C143C3D.D3_00.P2.b008 ++ (C143C3D.D3_00.P3.b009 ++ (C143C3D.D3_00.P3.b010 ++ (C143C3D.D3_00.P3.b011 ++ (C143C3D.D3_00.P3.b012 ++ (C143C3D.D3_00.P4.b013 ++ (C143C3D.D3_00.P4.b014 ++ (C143C3D.D3_00.P5.b015 ++ (C143C3D.D3_00.P6.b016 ++ (C143C3D.D3_00.P7.b017 ++ (C143C3D.D3_00.P8.b018 ++ (C143C3D.D3_00.P9.b019)))))))))))))))))))

theorem boxTrees_ok : boxTrees.all (checkSheetTreeG Smale6AllMasses.C143NonReal.CollarC.Box.LC7 184084634768769024 3940649673949184 4503599627370496 4503599627370496) = true := by
  unfold boxTrees
  exact allG_append_ok _ _ _ C143C3D.D3_00.P0.b000_ok (allG_append_ok _ _ _ C143C3D.D3_00.P1.b001_ok (allG_append_ok _ _ _ C143C3D.D3_00.P2.b002_ok (allG_append_ok _ _ _ C143C3D.D3_00.P2.b003_ok (allG_append_ok _ _ _ C143C3D.D3_00.P2.b004_ok (allG_append_ok _ _ _ C143C3D.D3_00.P2.b005_ok (allG_append_ok _ _ _ C143C3D.D3_00.P2.b006_ok (allG_append_ok _ _ _ C143C3D.D3_00.P2.b007_ok (allG_append_ok _ _ _ C143C3D.D3_00.P2.b008_ok (allG_append_ok _ _ _ C143C3D.D3_00.P3.b009_ok (allG_append_ok _ _ _ C143C3D.D3_00.P3.b010_ok (allG_append_ok _ _ _ C143C3D.D3_00.P3.b011_ok (allG_append_ok _ _ _ C143C3D.D3_00.P3.b012_ok (allG_append_ok _ _ _ C143C3D.D3_00.P4.b013_ok (allG_append_ok _ _ _ C143C3D.D3_00.P4.b014_ok (allG_append_ok _ _ _ C143C3D.D3_00.P5.b015_ok (allG_append_ok _ _ _ C143C3D.D3_00.P6.b016_ok (allG_append_ok _ _ _ C143C3D.D3_00.P7.b017_ok (allG_append_ok _ _ _ C143C3D.D3_00.P8.b018_ok (C143C3D.D3_00.P9.b019_ok)))))))))))))))))))

#print axioms C143C3D.D3_00.boxTrees_ok

end C143C3D.D3_00
