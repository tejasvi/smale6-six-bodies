import Mathlib
import C41Case1_v1
import C41C1_C1XY_xM11_yP27_h5_Anc
import C41C1_C1XY_xM11_yP27_h5_L0_S
import C41C1_C1XY_xM11_yP27_h5_L0_P0
import C41C1_C1XY_xM11_yP27_h5_L0_P1
import C41C1_C1XY_xM11_yP27_h5_L0_P2
import C41C1_C1XY_xM11_yP27_h5_L0_P3
import C41C1_C1XY_xM11_yP27_h5_L0_P4
import C41C1_C1XY_xM11_yP27_h5_L1_S
import C41C1_C1XY_xM11_yP27_h5_L1_P0
import C41C1_C1XY_xM11_yP27_h5_L1_P1
import C41C1_C1XY_xM11_yP27_h5_L1_P2
import C41C1_C1XY_xM11_yP27_h5_L1_P3
import C41C1_C1XY_xM11_yP27_h5_L1_P4
import C41C1_C1XY_xM11_yP27_h5_L2_S
import C41C1_C1XY_xM11_yP27_h5_L2_P0
import C41C1_C1XY_xM11_yP27_h5_L2_P1
import C41C1_C1XY_xM11_yP27_h5_L2_P2
import C41C1_C1XY_xM11_yP27_h5_L2_P3
import C41C1_C1XY_xM11_yP27_h5_L2_P4
import C41C1_C1XY_xM11_yP27_h5_L3_S
import C41C1_C1XY_xM11_yP27_h5_L3_P0
import C41C1_C1XY_xM11_yP27_h5_L3_P1
import C41C1_C1XY_xM11_yP27_h5_L3_P2
import C41C1_C1XY_xM11_yP27_h5_L3_P3
import C41C1_C1XY_xM11_yP27_h5_L3_P4
import C41C1_C1XY_xM11_yP27_h5_L4_S
import C41C1_C1XY_xM11_yP27_h5_L4_P0
import C41C1_C1XY_xM11_yP27_h5_L4_P1
import C41C1_C1XY_xM11_yP27_h5_L4_P2
import C41C1_C1XY_xM11_yP27_h5_L4_P3
import C41C1_C1XY_xM11_yP27_h5_L4_P4
import C41C1_C1XY_xM11_yP27_h5_L5_S
import C41C1_C1XY_xM11_yP27_h5_L5_P0
import C41C1_C1XY_xM11_yP27_h5_L5_P1
import C41C1_C1XY_xM11_yP27_h5_L5_P2
import C41C1_C1XY_xM11_yP27_h5_L5_P3
import C41C1_C1XY_xM11_yP27_h5_L5_P4
import C41C1_C1XY_xM11_yP27_h5_L6_S
import C41C1_C1XY_xM11_yP27_h5_L6_P0
import C41C1_C1XY_xM11_yP27_h5_L6_P1
import C41C1_C1XY_xM11_yP27_h5_L6_P2
import C41C1_C1XY_xM11_yP27_h5_L6_P3
import C41C1_C1XY_xM11_yP27_h5_L6_P4
namespace Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.Final
open TTR41CX.T1 R147KTTRW.C1NKB Smale6AllMasses.C41Case1Ops Smale6AllMasses.C41Case1 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5

private lemma split_x {ch : C1Chart} {c1 c2 r1 r2 : Real}
    (hL : BoxCovered1 ch (c1 - r1 / 2) c2 (r1 / 2) r2)
    (hR : BoxCovered1 ch (c1 + r1 / 2) c2 (r1 / 2) r2) :
    BoxCovered1 ch c1 c2 r1 r2 := by
  intro p x y hp hin
  have hx := abs_le.mp hin.1
  rcases le_total x c1 with hle | hge
  . exact hL p x y hp (And.intro (abs_le.mpr (And.intro (by linarith) (by linarith))) hin.2)
  . exact hR p x y hp (And.intro (abs_le.mpr (And.intro (by linarith) (by linarith))) hin.2)

private lemma split_y {ch : C1Chart} {c1 c2 r1 r2 : Real}
    (hL : BoxCovered1 ch c1 (c2 - r2 / 2) r1 (r2 / 2))
    (hR : BoxCovered1 ch c1 (c2 + r2 / 2) r1 (r2 / 2)) :
    BoxCovered1 ch c1 c2 r1 r2 := by
  intro p x y hp hin
  have hy := abs_le.mp hin.2
  rcases le_total (ch.snd y) c2 with hle | hge
  . exact hL p x y hp (And.intro hin.1 (abs_le.mpr (And.intro (by linarith) (by linarith))))
  . exact hR p x y hp (And.intro hin.1 (abs_le.mpr (And.intro (by linarith) (by linarith))))

private lemma box_of_eq {ch : C1Chart} {c1 c2 r1 r2 c1' c2' r1' r2' : Real}
    (h : BoxCovered1 ch c1 c2 r1 r2)
    (h1 : c1 = c1') (h2 : c2 = c2') (h3 : r1 = r1') (h4 : r2 = r2') :
    BoxCovered1 ch c1' c2' r1' r2' := by
  subst h1; subst h2; subst h3; subst h4; exact h

private lemma leaf_0 : BoxCovered1 C1Chart.XY ((-47 : Real) / (128 : Real)) ((105 : Real) / (128 : Real)) ((1 : Real) / (128 : Real)) ((1 : Real) / (128 : Real)) := by
  have h := boxCovered1_of_c1xy (rfl : Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L0.x0.ip = Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L0.x0.iq) (rfl : Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L0.y0.ip = Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L0.y0.iq) Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L0.okStruct (checkC1XYClasses_append c1P c1K c1Kd c1S3h Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L0.x0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L0.y0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L0.dx Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L0.dy Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L0.bc _ _ (checkC1XYClasses_append c1P c1K c1Kd c1S3h Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L0.x0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L0.y0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L0.dx Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L0.dy Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L0.bc _ _ (checkC1XYClasses_append c1P c1K c1Kd c1S3h Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L0.x0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L0.y0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L0.dx Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L0.dy Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L0.bc _ _ (checkC1XYClasses_append c1P c1K c1Kd c1S3h Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L0.x0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L0.y0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L0.dx Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L0.dy Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L0.bc _ _ Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L0.okP0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L0.okP1) Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L0.okP2) Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L0.okP3) Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L0.okP4)
  exact box_of_eq h (by norm_num [Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L0.x0, p00, p01, p10, p11, Pt.val, dv, c1P]) (by norm_num [Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L0.y0, p00, p01, p10, p11, Pt.val, dv, c1P]) (by norm_num [Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L0.dx, c1P]) (by norm_num [Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L0.dy, c1P])
private lemma leaf_1 : BoxCovered1 C1Chart.XY ((-47 : Real) / (128 : Real)) ((107 : Real) / (128 : Real)) ((1 : Real) / (128 : Real)) ((1 : Real) / (128 : Real)) := by
  have h := boxCovered1_of_c1xy (rfl : Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L1.x0.ip = Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L1.x0.iq) (rfl : Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L1.y0.ip = Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L1.y0.iq) Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L1.okStruct (checkC1XYClasses_append c1P c1K c1Kd c1S3h Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L1.x0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L1.y0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L1.dx Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L1.dy Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L1.bc _ _ (checkC1XYClasses_append c1P c1K c1Kd c1S3h Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L1.x0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L1.y0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L1.dx Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L1.dy Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L1.bc _ _ (checkC1XYClasses_append c1P c1K c1Kd c1S3h Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L1.x0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L1.y0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L1.dx Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L1.dy Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L1.bc _ _ (checkC1XYClasses_append c1P c1K c1Kd c1S3h Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L1.x0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L1.y0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L1.dx Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L1.dy Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L1.bc _ _ Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L1.okP0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L1.okP1) Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L1.okP2) Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L1.okP3) Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L1.okP4)
  exact box_of_eq h (by norm_num [Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L1.x0, p00, p01, p10, p11, Pt.val, dv, c1P]) (by norm_num [Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L1.y0, p00, p01, p10, p11, Pt.val, dv, c1P]) (by norm_num [Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L1.dx, c1P]) (by norm_num [Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L1.dy, c1P])
private lemma leaf_2 : BoxCovered1 C1Chart.XY ((-45 : Real) / (128 : Real)) ((105 : Real) / (128 : Real)) ((1 : Real) / (128 : Real)) ((1 : Real) / (128 : Real)) := by
  have h := boxCovered1_of_c1xy (rfl : Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L2.x0.ip = Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L2.x0.iq) (rfl : Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L2.y0.ip = Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L2.y0.iq) Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L2.okStruct (checkC1XYClasses_append c1P c1K c1Kd c1S3h Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L2.x0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L2.y0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L2.dx Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L2.dy Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L2.bc _ _ (checkC1XYClasses_append c1P c1K c1Kd c1S3h Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L2.x0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L2.y0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L2.dx Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L2.dy Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L2.bc _ _ (checkC1XYClasses_append c1P c1K c1Kd c1S3h Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L2.x0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L2.y0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L2.dx Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L2.dy Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L2.bc _ _ (checkC1XYClasses_append c1P c1K c1Kd c1S3h Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L2.x0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L2.y0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L2.dx Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L2.dy Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L2.bc _ _ Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L2.okP0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L2.okP1) Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L2.okP2) Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L2.okP3) Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L2.okP4)
  exact box_of_eq h (by norm_num [Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L2.x0, p00, p01, p10, p11, Pt.val, dv, c1P]) (by norm_num [Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L2.y0, p00, p01, p10, p11, Pt.val, dv, c1P]) (by norm_num [Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L2.dx, c1P]) (by norm_num [Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L2.dy, c1P])
private lemma leaf_3 : BoxCovered1 C1Chart.XY ((-45 : Real) / (128 : Real)) ((107 : Real) / (128 : Real)) ((1 : Real) / (128 : Real)) ((1 : Real) / (128 : Real)) := by
  have h := boxCovered1_of_c1xy (rfl : Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L3.x0.ip = Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L3.x0.iq) (rfl : Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L3.y0.ip = Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L3.y0.iq) Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L3.okStruct (checkC1XYClasses_append c1P c1K c1Kd c1S3h Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L3.x0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L3.y0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L3.dx Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L3.dy Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L3.bc _ _ (checkC1XYClasses_append c1P c1K c1Kd c1S3h Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L3.x0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L3.y0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L3.dx Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L3.dy Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L3.bc _ _ (checkC1XYClasses_append c1P c1K c1Kd c1S3h Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L3.x0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L3.y0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L3.dx Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L3.dy Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L3.bc _ _ (checkC1XYClasses_append c1P c1K c1Kd c1S3h Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L3.x0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L3.y0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L3.dx Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L3.dy Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L3.bc _ _ Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L3.okP0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L3.okP1) Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L3.okP2) Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L3.okP3) Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L3.okP4)
  exact box_of_eq h (by norm_num [Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L3.x0, p00, p01, p10, p11, Pt.val, dv, c1P]) (by norm_num [Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L3.y0, p00, p01, p10, p11, Pt.val, dv, c1P]) (by norm_num [Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L3.dx, c1P]) (by norm_num [Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L3.dy, c1P])
private lemma leaf_4 : BoxCovered1 C1Chart.XY ((-23 : Real) / (64 : Real)) ((55 : Real) / (64 : Real)) ((1 : Real) / (64 : Real)) ((1 : Real) / (64 : Real)) := by
  have h := boxCovered1_of_c1xy (rfl : Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L4.x0.ip = Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L4.x0.iq) (rfl : Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L4.y0.ip = Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L4.y0.iq) Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L4.okStruct (checkC1XYClasses_append c1P c1K c1Kd c1S3h Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L4.x0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L4.y0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L4.dx Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L4.dy Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L4.bc _ _ (checkC1XYClasses_append c1P c1K c1Kd c1S3h Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L4.x0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L4.y0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L4.dx Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L4.dy Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L4.bc _ _ (checkC1XYClasses_append c1P c1K c1Kd c1S3h Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L4.x0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L4.y0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L4.dx Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L4.dy Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L4.bc _ _ (checkC1XYClasses_append c1P c1K c1Kd c1S3h Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L4.x0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L4.y0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L4.dx Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L4.dy Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L4.bc _ _ Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L4.okP0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L4.okP1) Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L4.okP2) Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L4.okP3) Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L4.okP4)
  exact box_of_eq h (by norm_num [Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L4.x0, p00, p01, p10, p11, Pt.val, dv, c1P]) (by norm_num [Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L4.y0, p00, p01, p10, p11, Pt.val, dv, c1P]) (by norm_num [Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L4.dx, c1P]) (by norm_num [Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L4.dy, c1P])
private lemma leaf_5 : BoxCovered1 C1Chart.XY ((-21 : Real) / (64 : Real)) ((53 : Real) / (64 : Real)) ((1 : Real) / (64 : Real)) ((1 : Real) / (64 : Real)) := by
  have h := boxCovered1_of_c1xy (rfl : Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L5.x0.ip = Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L5.x0.iq) (rfl : Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L5.y0.ip = Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L5.y0.iq) Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L5.okStruct (checkC1XYClasses_append c1P c1K c1Kd c1S3h Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L5.x0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L5.y0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L5.dx Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L5.dy Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L5.bc _ _ (checkC1XYClasses_append c1P c1K c1Kd c1S3h Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L5.x0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L5.y0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L5.dx Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L5.dy Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L5.bc _ _ (checkC1XYClasses_append c1P c1K c1Kd c1S3h Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L5.x0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L5.y0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L5.dx Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L5.dy Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L5.bc _ _ (checkC1XYClasses_append c1P c1K c1Kd c1S3h Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L5.x0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L5.y0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L5.dx Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L5.dy Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L5.bc _ _ Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L5.okP0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L5.okP1) Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L5.okP2) Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L5.okP3) Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L5.okP4)
  exact box_of_eq h (by norm_num [Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L5.x0, p00, p01, p10, p11, Pt.val, dv, c1P]) (by norm_num [Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L5.y0, p00, p01, p10, p11, Pt.val, dv, c1P]) (by norm_num [Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L5.dx, c1P]) (by norm_num [Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L5.dy, c1P])
private lemma leaf_6 : BoxCovered1 C1Chart.XY ((-21 : Real) / (64 : Real)) ((55 : Real) / (64 : Real)) ((1 : Real) / (64 : Real)) ((1 : Real) / (64 : Real)) := by
  have h := boxCovered1_of_c1xy (rfl : Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L6.x0.ip = Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L6.x0.iq) (rfl : Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L6.y0.ip = Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L6.y0.iq) Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L6.okStruct (checkC1XYClasses_append c1P c1K c1Kd c1S3h Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L6.x0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L6.y0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L6.dx Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L6.dy Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L6.bc _ _ (checkC1XYClasses_append c1P c1K c1Kd c1S3h Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L6.x0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L6.y0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L6.dx Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L6.dy Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L6.bc _ _ (checkC1XYClasses_append c1P c1K c1Kd c1S3h Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L6.x0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L6.y0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L6.dx Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L6.dy Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L6.bc _ _ (checkC1XYClasses_append c1P c1K c1Kd c1S3h Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L6.x0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L6.y0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L6.dx Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L6.dy Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L6.bc _ _ Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L6.okP0 Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L6.okP1) Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L6.okP2) Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L6.okP3) Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L6.okP4)
  exact box_of_eq h (by norm_num [Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L6.x0, p00, p01, p10, p11, Pt.val, dv, c1P]) (by norm_num [Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L6.y0, p00, p01, p10, p11, Pt.val, dv, c1P]) (by norm_num [Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L6.dx, c1P]) (by norm_num [Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.L6.dy, c1P])

private lemma cov_0 : BoxCovered1 C1Chart.XY ((-47 : Real) / (128 : Real)) ((53 : Real) / (64 : Real)) ((1 : Real) / (128 : Real)) ((1 : Real) / (64 : Real)) :=
  split_y (box_of_eq leaf_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (box_of_eq leaf_1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
private lemma cov_1 : BoxCovered1 C1Chart.XY ((-45 : Real) / (128 : Real)) ((53 : Real) / (64 : Real)) ((1 : Real) / (128 : Real)) ((1 : Real) / (64 : Real)) :=
  split_y (box_of_eq leaf_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (box_of_eq leaf_3 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
private lemma cov_2 : BoxCovered1 C1Chart.XY ((-23 : Real) / (64 : Real)) ((53 : Real) / (64 : Real)) ((1 : Real) / (64 : Real)) ((1 : Real) / (64 : Real)) :=
  split_x (box_of_eq cov_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (box_of_eq cov_1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
private lemma cov_3 : BoxCovered1 C1Chart.XY ((-23 : Real) / (64 : Real)) ((27 : Real) / (32 : Real)) ((1 : Real) / (64 : Real)) ((1 : Real) / (32 : Real)) :=
  split_y (box_of_eq cov_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (box_of_eq leaf_4 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
private lemma cov_4 : BoxCovered1 C1Chart.XY ((-21 : Real) / (64 : Real)) ((27 : Real) / (32 : Real)) ((1 : Real) / (64 : Real)) ((1 : Real) / (32 : Real)) :=
  split_y (box_of_eq leaf_5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (box_of_eq leaf_6 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
private lemma cov_5 : BoxCovered1 C1Chart.XY ((-11 : Real) / (32 : Real)) ((27 : Real) / (32 : Real)) ((1 : Real) / (32 : Real)) ((1 : Real) / (32 : Real)) :=
  split_x (box_of_eq cov_3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (box_of_eq cov_4 (by norm_num) (by norm_num) (by norm_num) (by norm_num))

theorem tile_C1XY_xM11_yP27_h5_covered : BoxCovered1 C1Chart.XY ((-11 : Real) / (32 : Real)) ((27 : Real) / (32 : Real)) ((1 : Real) / (32 : Real)) ((1 : Real) / (32 : Real)) :=
  cov_5

end Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.Final

#print axioms Smale6AllMasses.C41C1_C1XY_xM11_yP27_h5.Final.tile_C1XY_xM11_yP27_h5_covered
