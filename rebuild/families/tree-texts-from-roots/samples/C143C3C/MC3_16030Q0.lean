import C143C3C.MC3_16030P0
import C143C3C.MC3_16030P1
import C143C3C.MC3_16030P2
import C143C3C.MC3_16030P3
import C143C3C.MC3_16030P4
import C143C3C.MC3_16030P5
import C143C3C.MC3_16030P6
import C143C3C.MC3_16030P7
import C143C3C.MC3_16030P8
import C143C3C.MC3_16030P9
import C143C3C.MC3_16030P10
import C143C3C.MC3_16030P11

set_option Elab.async false
set_option maxRecDepth 20000

namespace C143C3C.C3_16030.Q0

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

noncomputable def s000_r0 : SheetTree := SheetTree.split C143C3C.C3_16030.P0.s000_r00 C143C3C.C3_16030.P1.s000_r01 C143C3C.C3_16030.P2.s000_r02 C143C3C.C3_16030.P2.s000_r03
theorem s000_r0_ok : checkSheetTreeG Smale6AllMasses.C143NonReal.CollarC.Box.LC7 (205142481463934976 - 439804651110400 / 2) (439804651110400 / 2) (55450570411999232 - 281474976710656 / 2) (281474976710656 / 2) s000_r0 = true :=
  checkSheetTreeG_split_of_ok Smale6AllMasses.C143NonReal.CollarC.Box.LC7 (205142481463934976 - 439804651110400 / 2) (439804651110400 / 2) (55450570411999232 - 281474976710656 / 2) (281474976710656 / 2) C143C3C.C3_16030.P0.s000_r00 C143C3C.C3_16030.P1.s000_r01 C143C3C.C3_16030.P2.s000_r02 C143C3C.C3_16030.P2.s000_r03 (by decide +kernel)
    C143C3C.C3_16030.P0.s000_r00_ok C143C3C.C3_16030.P1.s000_r01_ok C143C3C.C3_16030.P2.s000_r02_ok C143C3C.C3_16030.P2.s000_r03_ok (by decide +kernel)
noncomputable def s000_r10 : SheetTree := SheetTree.split C143C3C.C3_16030.P3.s000_r100 C143C3C.C3_16030.P3.s000_r101 C143C3C.C3_16030.P3.s000_r102 C143C3C.C3_16030.P4.s000_r103
theorem s000_r10_ok : checkSheetTreeG Smale6AllMasses.C143NonReal.CollarC.Box.LC7 ((205142481463934976 + 439804651110400 / 2) - (439804651110400 / 2) / 2) ((439804651110400 / 2) / 2) ((55450570411999232 - 281474976710656 / 2) - (281474976710656 / 2) / 2) ((281474976710656 / 2) / 2) s000_r10 = true :=
  checkSheetTreeG_split_of_ok Smale6AllMasses.C143NonReal.CollarC.Box.LC7 ((205142481463934976 + 439804651110400 / 2) - (439804651110400 / 2) / 2) ((439804651110400 / 2) / 2) ((55450570411999232 - 281474976710656 / 2) - (281474976710656 / 2) / 2) ((281474976710656 / 2) / 2) C143C3C.C3_16030.P3.s000_r100 C143C3C.C3_16030.P3.s000_r101 C143C3C.C3_16030.P3.s000_r102 C143C3C.C3_16030.P4.s000_r103 (by decide +kernel)
    C143C3C.C3_16030.P3.s000_r100_ok C143C3C.C3_16030.P3.s000_r101_ok C143C3C.C3_16030.P3.s000_r102_ok C143C3C.C3_16030.P4.s000_r103_ok (by decide +kernel)
noncomputable def s000_r11 : SheetTree := SheetTree.split C143C3C.C3_16030.P4.s000_r110 C143C3C.C3_16030.P5.s000_r111 C143C3C.C3_16030.P5.s000_r112 C143C3C.C3_16030.P6.s000_r113
theorem s000_r11_ok : checkSheetTreeG Smale6AllMasses.C143NonReal.CollarC.Box.LC7 ((205142481463934976 + 439804651110400 / 2) + (439804651110400 / 2) / 2) ((439804651110400 / 2) / 2) ((55450570411999232 - 281474976710656 / 2) - (281474976710656 / 2) / 2) ((281474976710656 / 2) / 2) s000_r11 = true :=
  checkSheetTreeG_split_of_ok Smale6AllMasses.C143NonReal.CollarC.Box.LC7 ((205142481463934976 + 439804651110400 / 2) + (439804651110400 / 2) / 2) ((439804651110400 / 2) / 2) ((55450570411999232 - 281474976710656 / 2) - (281474976710656 / 2) / 2) ((281474976710656 / 2) / 2) C143C3C.C3_16030.P4.s000_r110 C143C3C.C3_16030.P5.s000_r111 C143C3C.C3_16030.P5.s000_r112 C143C3C.C3_16030.P6.s000_r113 (by decide +kernel)
    C143C3C.C3_16030.P4.s000_r110_ok C143C3C.C3_16030.P5.s000_r111_ok C143C3C.C3_16030.P5.s000_r112_ok C143C3C.C3_16030.P6.s000_r113_ok (by decide +kernel)
noncomputable def s000_r1 : SheetTree := SheetTree.split s000_r10 s000_r11 C143C3C.C3_16030.P6.s000_r12 C143C3C.C3_16030.P7.s000_r13
theorem s000_r1_ok : checkSheetTreeG Smale6AllMasses.C143NonReal.CollarC.Box.LC7 (205142481463934976 + 439804651110400 / 2) (439804651110400 / 2) (55450570411999232 - 281474976710656 / 2) (281474976710656 / 2) s000_r1 = true :=
  checkSheetTreeG_split_of_ok Smale6AllMasses.C143NonReal.CollarC.Box.LC7 (205142481463934976 + 439804651110400 / 2) (439804651110400 / 2) (55450570411999232 - 281474976710656 / 2) (281474976710656 / 2) s000_r10 s000_r11 C143C3C.C3_16030.P6.s000_r12 C143C3C.C3_16030.P7.s000_r13 (by decide +kernel)
    s000_r10_ok s000_r11_ok C143C3C.C3_16030.P6.s000_r12_ok C143C3C.C3_16030.P7.s000_r13_ok (by decide +kernel)
noncomputable def s000_r2 : SheetTree := SheetTree.split C143C3C.C3_16030.P8.s000_r20 C143C3C.C3_16030.P8.s000_r21 C143C3C.C3_16030.P9.s000_r22 C143C3C.C3_16030.P9.s000_r23
theorem s000_r2_ok : checkSheetTreeG Smale6AllMasses.C143NonReal.CollarC.Box.LC7 (205142481463934976 - 439804651110400 / 2) (439804651110400 / 2) (55450570411999232 + 281474976710656 / 2) (281474976710656 / 2) s000_r2 = true :=
  checkSheetTreeG_split_of_ok Smale6AllMasses.C143NonReal.CollarC.Box.LC7 (205142481463934976 - 439804651110400 / 2) (439804651110400 / 2) (55450570411999232 + 281474976710656 / 2) (281474976710656 / 2) C143C3C.C3_16030.P8.s000_r20 C143C3C.C3_16030.P8.s000_r21 C143C3C.C3_16030.P9.s000_r22 C143C3C.C3_16030.P9.s000_r23 (by decide +kernel)
    C143C3C.C3_16030.P8.s000_r20_ok C143C3C.C3_16030.P8.s000_r21_ok C143C3C.C3_16030.P9.s000_r22_ok C143C3C.C3_16030.P9.s000_r23_ok (by decide +kernel)
noncomputable def s000_r3 : SheetTree := SheetTree.split C143C3C.C3_16030.P10.s000_r30 C143C3C.C3_16030.P10.s000_r31 C143C3C.C3_16030.P11.s000_r32 C143C3C.C3_16030.P11.s000_r33
theorem s000_r3_ok : checkSheetTreeG Smale6AllMasses.C143NonReal.CollarC.Box.LC7 (205142481463934976 + 439804651110400 / 2) (439804651110400 / 2) (55450570411999232 + 281474976710656 / 2) (281474976710656 / 2) s000_r3 = true :=
  checkSheetTreeG_split_of_ok Smale6AllMasses.C143NonReal.CollarC.Box.LC7 (205142481463934976 + 439804651110400 / 2) (439804651110400 / 2) (55450570411999232 + 281474976710656 / 2) (281474976710656 / 2) C143C3C.C3_16030.P10.s000_r30 C143C3C.C3_16030.P10.s000_r31 C143C3C.C3_16030.P11.s000_r32 C143C3C.C3_16030.P11.s000_r33 (by decide +kernel)
    C143C3C.C3_16030.P10.s000_r30_ok C143C3C.C3_16030.P10.s000_r31_ok C143C3C.C3_16030.P11.s000_r32_ok C143C3C.C3_16030.P11.s000_r33_ok (by decide +kernel)
noncomputable def s000_r : SheetTree := SheetTree.split s000_r0 s000_r1 s000_r2 s000_r3
theorem s000_r_ok : checkSheetTreeG Smale6AllMasses.C143NonReal.CollarC.Box.LC7 205142481463934976 439804651110400 55450570411999232 281474976710656 s000_r = true :=
  checkSheetTreeG_split_of_ok Smale6AllMasses.C143NonReal.CollarC.Box.LC7 205142481463934976 439804651110400 55450570411999232 281474976710656 s000_r0 s000_r1 s000_r2 s000_r3 (by decide +kernel)
    s000_r0_ok s000_r1_ok s000_r2_ok s000_r3_ok (by decide +kernel)
noncomputable def b000 : List SheetTree := [s000_r]
theorem b000_ok : (b000).all (checkSheetTreeG Smale6AllMasses.C143NonReal.CollarC.Box.LC7 205142481463934976 439804651110400 55450570411999232 281474976710656) = true :=
  allG_cons_ok _ _ _ s000_r_ok rfl

#print axioms C143C3C.C3_16030.Q0.b000_ok

end C143C3C.C3_16030.Q0
