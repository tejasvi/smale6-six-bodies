import C143C10H3.RF3.C2.MC2v5c003710m71eRRP0
import C143C10H3.RF3.C2.MC2v5c003710m71eRRP1

set_option Elab.async false
set_option maxRecDepth 20000

namespace C143C10H3.RF3.C2.C2v5c003710m71eRR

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
  C143C10H3.RF3.C2.C2v5c003710m71eRR.P0.b000 ++ (C143C10H3.RF3.C2.C2v5c003710m71eRR.P0.b001 ++ (C143C10H3.RF3.C2.C2v5c003710m71eRR.P1.b002))

theorem boxTrees_ok : boxTrees.all (checkSheetTreeG Smale6AllMasses.C143NonReal.CollarC.Fam71.LC71 1124492531959070720 281474976710656 1442559255642112 35184372088832) = true := by
  unfold boxTrees
  exact allG_append_ok _ _ _ C143C10H3.RF3.C2.C2v5c003710m71eRR.P0.b000_ok (allG_append_ok _ _ _ C143C10H3.RF3.C2.C2v5c003710m71eRR.P0.b001_ok (C143C10H3.RF3.C2.C2v5c003710m71eRR.P1.b002_ok))

#print axioms C143C10H3.RF3.C2.C2v5c003710m71eRR.boxTrees_ok

end C143C10H3.RF3.C2.C2v5c003710m71eRR
