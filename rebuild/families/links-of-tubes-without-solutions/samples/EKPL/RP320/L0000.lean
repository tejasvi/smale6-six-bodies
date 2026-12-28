import APH.LinkV2
import APHK.RP320.B0000
import APHK.RP320.B0001
import APHK.RP320.B0002
import APHK.RP320.B0003
import P55L.LW320.Am26_m1_13_b3.S16
import P55L.LW320.Am26_m1_13_b3.S16_1
import P55L.LW320.Am26_m1_13_b3.S16_14
import P55L.LW320.Am26_m1_13_b3.S16_16
import P55L.LW320.Am26_m1_13_b3.S16_2
import P55L.LW320.Am26_m1_13_b3.S16_21
import P55L.LW320.Am26_m1_13_b3.S16_22
import P55L.LW320.Am26_m1_13_b3.S16_25
import P55L.LW320.Am26_m1_13_b3.S16_26
import P55L.LW320.Am26_m1_13_b3.S16_27
import P55L.LW320.Am26_m1_13_b3.S16_4

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! written by ekChart1 coreA/pole/linkgen.py: curve I, uncut tubes of t11b2b that are dead by the masses, sizes and phase, both lifts (APH.chkQ, anyTwin1), as Q12F.TubeKillK at the constants of the tubes -/

namespace EKPL.RP320.L0000

noncomputable section

open MixTM5 MixTMKitsW192 P55E Q12R

def r1_T : RecD := ⟨P55L.LW320.Am26_m1_13_b3.S16.r0_pc, P55L.LW320.Am26_m1_13_b3.S16.r0_h, P55L.LW320.Am26_m1_13_b3.S16.r0_rR, P55L.LW320.Am26_m1_13_b3.S16.r0_rI, APHK.RP320.B0000.r1.wd, APHK.RP320.B0000.r1.cen⟩
theorem r1_rec : recOK K9 K6 ts6 P55L.LW320.Am26_m1_13_b3.S16.r0_nw.1 r1_T = true := by decide +kernel
theorem r1_agr : EKPS.Link.agr r1_T APHK.RP320.B0000.r1 = true := by decide +kernel
theorem r1_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW320.Am26_m1_13_b3.S16.r0_pc P55L.LW320.Am26_m1_13_b3.S16.r0_h P55L.LW320.Am26_m1_13_b3.S16.r0_rR P55L.LW320.Am26_m1_13_b3.S16.r0_rI P55L.LW320.Am26_m1_13_b3.S16.r0_nw.1 :=
  APH.LinkP.tubeKillK_of_P (T := r1_T) r1_rec rfl r1_agr APHK.RP320.B0000.c1

def r2_T : RecD := ⟨P55L.LW320.Am26_m1_13_b3.S16.r1_pc, P55L.LW320.Am26_m1_13_b3.S16.r1_h, P55L.LW320.Am26_m1_13_b3.S16.r1_rR, P55L.LW320.Am26_m1_13_b3.S16.r1_rI, APHK.RP320.B0000.r2.wd, APHK.RP320.B0000.r2.cen⟩
theorem r2_rec : recOK K9 K6 ts6 P55L.LW320.Am26_m1_13_b3.S16.r1_nw.1 r2_T = true := by decide +kernel
theorem r2_agr : EKPS.Link.agr r2_T APHK.RP320.B0000.r2 = true := by decide +kernel
theorem r2_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW320.Am26_m1_13_b3.S16.r1_pc P55L.LW320.Am26_m1_13_b3.S16.r1_h P55L.LW320.Am26_m1_13_b3.S16.r1_rR P55L.LW320.Am26_m1_13_b3.S16.r1_rI P55L.LW320.Am26_m1_13_b3.S16.r1_nw.1 :=
  APH.LinkP.tubeKillK_of_P (T := r2_T) r2_rec rfl r2_agr APHK.RP320.B0000.c2

def r3_T : RecD := ⟨P55L.LW320.Am26_m1_13_b3.S16.r5_pc, P55L.LW320.Am26_m1_13_b3.S16.r5_h, P55L.LW320.Am26_m1_13_b3.S16.r5_rR, P55L.LW320.Am26_m1_13_b3.S16.r5_rI, APHK.RP320.B0000.r3.wd, APHK.RP320.B0000.r3.cen⟩
theorem r3_rec : recOK K9 K6 ts6 P55L.LW320.Am26_m1_13_b3.S16.r5_nw.1 r3_T = true := by decide +kernel
theorem r3_agr : EKPS.Link.agr r3_T APHK.RP320.B0000.r3 = true := by decide +kernel
theorem r3_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW320.Am26_m1_13_b3.S16.r5_pc P55L.LW320.Am26_m1_13_b3.S16.r5_h P55L.LW320.Am26_m1_13_b3.S16.r5_rR P55L.LW320.Am26_m1_13_b3.S16.r5_rI P55L.LW320.Am26_m1_13_b3.S16.r5_nw.1 :=
  APH.LinkP.tubeKillK_of_P (T := r3_T) r3_rec rfl r3_agr APHK.RP320.B0000.c3

def r4_T : RecD := ⟨P55L.LW320.Am26_m1_13_b3.S16.r6_pc, P55L.LW320.Am26_m1_13_b3.S16.r6_h, P55L.LW320.Am26_m1_13_b3.S16.r6_rR, P55L.LW320.Am26_m1_13_b3.S16.r6_rI, APHK.RP320.B0000.r4.wd, APHK.RP320.B0000.r4.cen⟩
theorem r4_rec : recOK K9 K6 ts6 P55L.LW320.Am26_m1_13_b3.S16.r6_nw.1 r4_T = true := by decide +kernel
theorem r4_agr : EKPS.Link.agr r4_T APHK.RP320.B0000.r4 = true := by decide +kernel
theorem r4_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW320.Am26_m1_13_b3.S16.r6_pc P55L.LW320.Am26_m1_13_b3.S16.r6_h P55L.LW320.Am26_m1_13_b3.S16.r6_rR P55L.LW320.Am26_m1_13_b3.S16.r6_rI P55L.LW320.Am26_m1_13_b3.S16.r6_nw.1 :=
  APH.LinkP.tubeKillK_of_P (T := r4_T) r4_rec rfl r4_agr APHK.RP320.B0000.c4

def r5_T : RecD := ⟨P55L.LW320.Am26_m1_13_b3.S16.r10_pc, P55L.LW320.Am26_m1_13_b3.S16.r10_h, P55L.LW320.Am26_m1_13_b3.S16.r10_rR, P55L.LW320.Am26_m1_13_b3.S16.r10_rI, APHK.RP320.B0000.r5.wd, APHK.RP320.B0000.r5.cen⟩
theorem r5_rec : recOK K9 K6 ts6 P55L.LW320.Am26_m1_13_b3.S16.r10_nw.1 r5_T = true := by decide +kernel
theorem r5_agr : EKPS.Link.agr r5_T APHK.RP320.B0000.r5 = true := by decide +kernel
theorem r5_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW320.Am26_m1_13_b3.S16.r10_pc P55L.LW320.Am26_m1_13_b3.S16.r10_h P55L.LW320.Am26_m1_13_b3.S16.r10_rR P55L.LW320.Am26_m1_13_b3.S16.r10_rI P55L.LW320.Am26_m1_13_b3.S16.r10_nw.1 :=
  APH.LinkP.tubeKillK_of_P (T := r5_T) r5_rec rfl r5_agr APHK.RP320.B0000.c5

def r6_T : RecD := ⟨P55L.LW320.Am26_m1_13_b3.S16.r11_pc, P55L.LW320.Am26_m1_13_b3.S16.r11_h, P55L.LW320.Am26_m1_13_b3.S16.r11_rR, P55L.LW320.Am26_m1_13_b3.S16.r11_rI, APHK.RP320.B0000.r6.wd, APHK.RP320.B0000.r6.cen⟩
theorem r6_rec : recOK K9 K6 ts6 P55L.LW320.Am26_m1_13_b3.S16.r11_nw.1 r6_T = true := by decide +kernel
theorem r6_agr : EKPS.Link.agr r6_T APHK.RP320.B0000.r6 = true := by decide +kernel
theorem r6_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW320.Am26_m1_13_b3.S16.r11_pc P55L.LW320.Am26_m1_13_b3.S16.r11_h P55L.LW320.Am26_m1_13_b3.S16.r11_rR P55L.LW320.Am26_m1_13_b3.S16.r11_rI P55L.LW320.Am26_m1_13_b3.S16.r11_nw.1 :=
  APH.LinkP.tubeKillK_of_P (T := r6_T) r6_rec rfl r6_agr APHK.RP320.B0000.c6

def r7_T : RecD := ⟨P55L.LW320.Am26_m1_13_b3.S16_1.r15_pc, P55L.LW320.Am26_m1_13_b3.S16_1.r15_h, P55L.LW320.Am26_m1_13_b3.S16_1.r15_rR, P55L.LW320.Am26_m1_13_b3.S16_1.r15_rI, APHK.RP320.B0000.r7.wd, APHK.RP320.B0000.r7.cen⟩
theorem r7_rec : recOK K9 K6 ts6 P55L.LW320.Am26_m1_13_b3.S16_1.r15_nw.1 r7_T = true := by decide +kernel
theorem r7_agr : EKPS.Link.agr r7_T APHK.RP320.B0000.r7 = true := by decide +kernel
theorem r7_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW320.Am26_m1_13_b3.S16_1.r15_pc P55L.LW320.Am26_m1_13_b3.S16_1.r15_h P55L.LW320.Am26_m1_13_b3.S16_1.r15_rR P55L.LW320.Am26_m1_13_b3.S16_1.r15_rI P55L.LW320.Am26_m1_13_b3.S16_1.r15_nw.1 :=
  APH.LinkP.tubeKillK_of_P (T := r7_T) r7_rec rfl r7_agr APHK.RP320.B0000.c7

def r8_T : RecD := ⟨P55L.LW320.Am26_m1_13_b3.S16_1.r19_pc, P55L.LW320.Am26_m1_13_b3.S16_1.r19_h, P55L.LW320.Am26_m1_13_b3.S16_1.r19_rR, P55L.LW320.Am26_m1_13_b3.S16_1.r19_rI, APHK.RP320.B0000.r8.wd, APHK.RP320.B0000.r8.cen⟩
theorem r8_rec : recOK K9 K6 ts6 P55L.LW320.Am26_m1_13_b3.S16_1.r19_nw.1 r8_T = true := by decide +kernel
theorem r8_agr : EKPS.Link.agr r8_T APHK.RP320.B0000.r8 = true := by decide +kernel
theorem r8_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW320.Am26_m1_13_b3.S16_1.r19_pc P55L.LW320.Am26_m1_13_b3.S16_1.r19_h P55L.LW320.Am26_m1_13_b3.S16_1.r19_rR P55L.LW320.Am26_m1_13_b3.S16_1.r19_rI P55L.LW320.Am26_m1_13_b3.S16_1.r19_nw.1 :=
  APH.LinkP.tubeKillK_of_P (T := r8_T) r8_rec rfl r8_agr APHK.RP320.B0000.c8

def r9_T : RecD := ⟨P55L.LW320.Am26_m1_13_b3.S16_2.r25_pc, P55L.LW320.Am26_m1_13_b3.S16_2.r25_h, P55L.LW320.Am26_m1_13_b3.S16_2.r25_rR, P55L.LW320.Am26_m1_13_b3.S16_2.r25_rI, APHK.RP320.B0000.r9.wd, APHK.RP320.B0000.r9.cen⟩
theorem r9_rec : recOK K9 K6 ts6 P55L.LW320.Am26_m1_13_b3.S16_2.r25_nw.1 r9_T = true := by decide +kernel
theorem r9_agr : EKPS.Link.agr r9_T APHK.RP320.B0000.r9 = true := by decide +kernel
theorem r9_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW320.Am26_m1_13_b3.S16_2.r25_pc P55L.LW320.Am26_m1_13_b3.S16_2.r25_h P55L.LW320.Am26_m1_13_b3.S16_2.r25_rR P55L.LW320.Am26_m1_13_b3.S16_2.r25_rI P55L.LW320.Am26_m1_13_b3.S16_2.r25_nw.1 :=
  APH.LinkP.tubeKillK_of_P (T := r9_T) r9_rec rfl r9_agr APHK.RP320.B0000.c9

def r10_T : RecD := ⟨P55L.LW320.Am26_m1_13_b3.S16_2.r28_pc, P55L.LW320.Am26_m1_13_b3.S16_2.r28_h, P55L.LW320.Am26_m1_13_b3.S16_2.r28_rR, P55L.LW320.Am26_m1_13_b3.S16_2.r28_rI, APHK.RP320.B0000.r10.wd, APHK.RP320.B0000.r10.cen⟩
theorem r10_rec : recOK K9 K6 ts6 P55L.LW320.Am26_m1_13_b3.S16_2.r28_nw.1 r10_T = true := by decide +kernel
theorem r10_agr : EKPS.Link.agr r10_T APHK.RP320.B0000.r10 = true := by decide +kernel
theorem r10_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW320.Am26_m1_13_b3.S16_2.r28_pc P55L.LW320.Am26_m1_13_b3.S16_2.r28_h P55L.LW320.Am26_m1_13_b3.S16_2.r28_rR P55L.LW320.Am26_m1_13_b3.S16_2.r28_rI P55L.LW320.Am26_m1_13_b3.S16_2.r28_nw.1 :=
  APH.LinkP.tubeKillK_of_P (T := r10_T) r10_rec rfl r10_agr APHK.RP320.B0000.c10

def r11_T : RecD := ⟨P55L.LW320.Am26_m1_13_b3.S16_2.r35_pc, P55L.LW320.Am26_m1_13_b3.S16_2.r35_h, P55L.LW320.Am26_m1_13_b3.S16_2.r35_rR, P55L.LW320.Am26_m1_13_b3.S16_2.r35_rI, APHK.RP320.B0000.r11.wd, APHK.RP320.B0000.r11.cen⟩
theorem r11_rec : recOK K9 K6 ts6 P55L.LW320.Am26_m1_13_b3.S16_2.r35_nw.1 r11_T = true := by decide +kernel
theorem r11_agr : EKPS.Link.agr r11_T APHK.RP320.B0000.r11 = true := by decide +kernel
theorem r11_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW320.Am26_m1_13_b3.S16_2.r35_pc P55L.LW320.Am26_m1_13_b3.S16_2.r35_h P55L.LW320.Am26_m1_13_b3.S16_2.r35_rR P55L.LW320.Am26_m1_13_b3.S16_2.r35_rI P55L.LW320.Am26_m1_13_b3.S16_2.r35_nw.1 :=
  APH.LinkP.tubeKillK_of_P (T := r11_T) r11_rec rfl r11_agr APHK.RP320.B0000.c11

def r12_T : RecD := ⟨P55L.LW320.Am26_m1_13_b3.S16_4.r54_pc, P55L.LW320.Am26_m1_13_b3.S16_4.r54_h, P55L.LW320.Am26_m1_13_b3.S16_4.r54_rR, P55L.LW320.Am26_m1_13_b3.S16_4.r54_rI, APHK.RP320.B0000.r12.wd, APHK.RP320.B0000.r12.cen⟩
theorem r12_rec : recOK K9 K6 ts6 P55L.LW320.Am26_m1_13_b3.S16_4.r54_nw.1 r12_T = true := by decide +kernel
theorem r12_agr : EKPS.Link.agr r12_T APHK.RP320.B0000.r12 = true := by decide +kernel
theorem r12_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW320.Am26_m1_13_b3.S16_4.r54_pc P55L.LW320.Am26_m1_13_b3.S16_4.r54_h P55L.LW320.Am26_m1_13_b3.S16_4.r54_rR P55L.LW320.Am26_m1_13_b3.S16_4.r54_rI P55L.LW320.Am26_m1_13_b3.S16_4.r54_nw.1 :=
  APH.LinkP.tubeKillK_of_P (T := r12_T) r12_rec rfl r12_agr APHK.RP320.B0000.c12

def r13_T : RecD := ⟨P55L.LW320.Am26_m1_13_b3.S16_14.r172_pc, P55L.LW320.Am26_m1_13_b3.S16_14.r172_h, P55L.LW320.Am26_m1_13_b3.S16_14.r172_rR, P55L.LW320.Am26_m1_13_b3.S16_14.r172_rI, APHK.RP320.B0001.r13.wd, APHK.RP320.B0001.r13.cen⟩
theorem r13_rec : recOK K9 K6 ts6 P55L.LW320.Am26_m1_13_b3.S16_14.r172_nw.1 r13_T = true := by decide +kernel
theorem r13_agr : EKPS.Link.agr r13_T APHK.RP320.B0001.r13 = true := by decide +kernel
theorem r13_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW320.Am26_m1_13_b3.S16_14.r172_pc P55L.LW320.Am26_m1_13_b3.S16_14.r172_h P55L.LW320.Am26_m1_13_b3.S16_14.r172_rR P55L.LW320.Am26_m1_13_b3.S16_14.r172_rI P55L.LW320.Am26_m1_13_b3.S16_14.r172_nw.1 :=
  APH.LinkP.tubeKillK_of_P (T := r13_T) r13_rec rfl r13_agr APHK.RP320.B0001.c13

def r14_T : RecD := ⟨P55L.LW320.Am26_m1_13_b3.S16_14.r175_pc, P55L.LW320.Am26_m1_13_b3.S16_14.r175_h, P55L.LW320.Am26_m1_13_b3.S16_14.r175_rR, P55L.LW320.Am26_m1_13_b3.S16_14.r175_rI, APHK.RP320.B0001.r14.wd, APHK.RP320.B0001.r14.cen⟩
theorem r14_rec : recOK K9 K6 ts6 P55L.LW320.Am26_m1_13_b3.S16_14.r175_nw.1 r14_T = true := by decide +kernel
theorem r14_agr : EKPS.Link.agr r14_T APHK.RP320.B0001.r14 = true := by decide +kernel
theorem r14_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW320.Am26_m1_13_b3.S16_14.r175_pc P55L.LW320.Am26_m1_13_b3.S16_14.r175_h P55L.LW320.Am26_m1_13_b3.S16_14.r175_rR P55L.LW320.Am26_m1_13_b3.S16_14.r175_rI P55L.LW320.Am26_m1_13_b3.S16_14.r175_nw.1 :=
  APH.LinkP.tubeKillK_of_P (T := r14_T) r14_rec rfl r14_agr APHK.RP320.B0001.c14

def r15_T : RecD := ⟨P55L.LW320.Am26_m1_13_b3.S16_14.r176_pc, P55L.LW320.Am26_m1_13_b3.S16_14.r176_h, P55L.LW320.Am26_m1_13_b3.S16_14.r176_rR, P55L.LW320.Am26_m1_13_b3.S16_14.r176_rI, APHK.RP320.B0001.r15.wd, APHK.RP320.B0001.r15.cen⟩
theorem r15_rec : recOK K9 K6 ts6 P55L.LW320.Am26_m1_13_b3.S16_14.r176_nw.1 r15_T = true := by decide +kernel
theorem r15_agr : EKPS.Link.agr r15_T APHK.RP320.B0001.r15 = true := by decide +kernel
theorem r15_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW320.Am26_m1_13_b3.S16_14.r176_pc P55L.LW320.Am26_m1_13_b3.S16_14.r176_h P55L.LW320.Am26_m1_13_b3.S16_14.r176_rR P55L.LW320.Am26_m1_13_b3.S16_14.r176_rI P55L.LW320.Am26_m1_13_b3.S16_14.r176_nw.1 :=
  APH.LinkP.tubeKillK_of_P (T := r15_T) r15_rec rfl r15_agr APHK.RP320.B0001.c15

def r16_T : RecD := ⟨P55L.LW320.Am26_m1_13_b3.S16_14.r177_pc, P55L.LW320.Am26_m1_13_b3.S16_14.r177_h, P55L.LW320.Am26_m1_13_b3.S16_14.r177_rR, P55L.LW320.Am26_m1_13_b3.S16_14.r177_rI, APHK.RP320.B0001.r16.wd, APHK.RP320.B0001.r16.cen⟩
theorem r16_rec : recOK K9 K6 ts6 P55L.LW320.Am26_m1_13_b3.S16_14.r177_nw.1 r16_T = true := by decide +kernel
theorem r16_agr : EKPS.Link.agr r16_T APHK.RP320.B0001.r16 = true := by decide +kernel
theorem r16_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW320.Am26_m1_13_b3.S16_14.r177_pc P55L.LW320.Am26_m1_13_b3.S16_14.r177_h P55L.LW320.Am26_m1_13_b3.S16_14.r177_rR P55L.LW320.Am26_m1_13_b3.S16_14.r177_rI P55L.LW320.Am26_m1_13_b3.S16_14.r177_nw.1 :=
  APH.LinkP.tubeKillK_of_P (T := r16_T) r16_rec rfl r16_agr APHK.RP320.B0001.c16

def r17_T : RecD := ⟨P55L.LW320.Am26_m1_13_b3.S16_14.r178_pc, P55L.LW320.Am26_m1_13_b3.S16_14.r178_h, P55L.LW320.Am26_m1_13_b3.S16_14.r178_rR, P55L.LW320.Am26_m1_13_b3.S16_14.r178_rI, APHK.RP320.B0001.r17.wd, APHK.RP320.B0001.r17.cen⟩
theorem r17_rec : recOK K9 K6 ts6 P55L.LW320.Am26_m1_13_b3.S16_14.r178_nw.1 r17_T = true := by decide +kernel
theorem r17_agr : EKPS.Link.agr r17_T APHK.RP320.B0001.r17 = true := by decide +kernel
theorem r17_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW320.Am26_m1_13_b3.S16_14.r178_pc P55L.LW320.Am26_m1_13_b3.S16_14.r178_h P55L.LW320.Am26_m1_13_b3.S16_14.r178_rR P55L.LW320.Am26_m1_13_b3.S16_14.r178_rI P55L.LW320.Am26_m1_13_b3.S16_14.r178_nw.1 :=
  APH.LinkP.tubeKillK_of_P (T := r17_T) r17_rec rfl r17_agr APHK.RP320.B0001.c17

def r18_T : RecD := ⟨P55L.LW320.Am26_m1_13_b3.S16_14.r179_pc, P55L.LW320.Am26_m1_13_b3.S16_14.r179_h, P55L.LW320.Am26_m1_13_b3.S16_14.r179_rR, P55L.LW320.Am26_m1_13_b3.S16_14.r179_rI, APHK.RP320.B0001.r18.wd, APHK.RP320.B0001.r18.cen⟩
theorem r18_rec : recOK K9 K6 ts6 P55L.LW320.Am26_m1_13_b3.S16_14.r179_nw.1 r18_T = true := by decide +kernel
theorem r18_agr : EKPS.Link.agr r18_T APHK.RP320.B0001.r18 = true := by decide +kernel
theorem r18_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW320.Am26_m1_13_b3.S16_14.r179_pc P55L.LW320.Am26_m1_13_b3.S16_14.r179_h P55L.LW320.Am26_m1_13_b3.S16_14.r179_rR P55L.LW320.Am26_m1_13_b3.S16_14.r179_rI P55L.LW320.Am26_m1_13_b3.S16_14.r179_nw.1 :=
  APH.LinkP.tubeKillK_of_P (T := r18_T) r18_rec rfl r18_agr APHK.RP320.B0001.c18

def r19_T : RecD := ⟨P55L.LW320.Am26_m1_13_b3.S16_16.r192_pc, P55L.LW320.Am26_m1_13_b3.S16_16.r192_h, P55L.LW320.Am26_m1_13_b3.S16_16.r192_rR, P55L.LW320.Am26_m1_13_b3.S16_16.r192_rI, APHK.RP320.B0001.r19.wd, APHK.RP320.B0001.r19.cen⟩
theorem r19_rec : recOK K9 K6 ts6 P55L.LW320.Am26_m1_13_b3.S16_16.r192_nw.1 r19_T = true := by decide +kernel
theorem r19_agr : EKPS.Link.agr r19_T APHK.RP320.B0001.r19 = true := by decide +kernel
theorem r19_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW320.Am26_m1_13_b3.S16_16.r192_pc P55L.LW320.Am26_m1_13_b3.S16_16.r192_h P55L.LW320.Am26_m1_13_b3.S16_16.r192_rR P55L.LW320.Am26_m1_13_b3.S16_16.r192_rI P55L.LW320.Am26_m1_13_b3.S16_16.r192_nw.1 :=
  APH.LinkP.tubeKillK_of_P (T := r19_T) r19_rec rfl r19_agr APHK.RP320.B0001.c19

def r20_T : RecD := ⟨P55L.LW320.Am26_m1_13_b3.S16_16.r199_pc, P55L.LW320.Am26_m1_13_b3.S16_16.r199_h, P55L.LW320.Am26_m1_13_b3.S16_16.r199_rR, P55L.LW320.Am26_m1_13_b3.S16_16.r199_rI, APHK.RP320.B0001.r20.wd, APHK.RP320.B0001.r20.cen⟩
theorem r20_rec : recOK K9 K6 ts6 P55L.LW320.Am26_m1_13_b3.S16_16.r199_nw.1 r20_T = true := by decide +kernel
theorem r20_agr : EKPS.Link.agr r20_T APHK.RP320.B0001.r20 = true := by decide +kernel
theorem r20_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW320.Am26_m1_13_b3.S16_16.r199_pc P55L.LW320.Am26_m1_13_b3.S16_16.r199_h P55L.LW320.Am26_m1_13_b3.S16_16.r199_rR P55L.LW320.Am26_m1_13_b3.S16_16.r199_rI P55L.LW320.Am26_m1_13_b3.S16_16.r199_nw.1 :=
  APH.LinkP.tubeKillK_of_P (T := r20_T) r20_rec rfl r20_agr APHK.RP320.B0001.c20

def r21_T : RecD := ⟨P55L.LW320.Am26_m1_13_b3.S16_16.r201_pc, P55L.LW320.Am26_m1_13_b3.S16_16.r201_h, P55L.LW320.Am26_m1_13_b3.S16_16.r201_rR, P55L.LW320.Am26_m1_13_b3.S16_16.r201_rI, APHK.RP320.B0001.r21.wd, APHK.RP320.B0001.r21.cen⟩
theorem r21_rec : recOK K9 K6 ts6 P55L.LW320.Am26_m1_13_b3.S16_16.r201_nw.1 r21_T = true := by decide +kernel
theorem r21_agr : EKPS.Link.agr r21_T APHK.RP320.B0001.r21 = true := by decide +kernel
theorem r21_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW320.Am26_m1_13_b3.S16_16.r201_pc P55L.LW320.Am26_m1_13_b3.S16_16.r201_h P55L.LW320.Am26_m1_13_b3.S16_16.r201_rR P55L.LW320.Am26_m1_13_b3.S16_16.r201_rI P55L.LW320.Am26_m1_13_b3.S16_16.r201_nw.1 :=
  APH.LinkP.tubeKillK_of_P (T := r21_T) r21_rec rfl r21_agr APHK.RP320.B0001.c21

def r22_T : RecD := ⟨P55L.LW320.Am26_m1_13_b3.S16_21.r256_pc, P55L.LW320.Am26_m1_13_b3.S16_21.r256_h, P55L.LW320.Am26_m1_13_b3.S16_21.r256_rR, P55L.LW320.Am26_m1_13_b3.S16_21.r256_rI, APHK.RP320.B0001.r22.wd, APHK.RP320.B0001.r22.cen⟩
theorem r22_rec : recOK K9 K6 ts6 P55L.LW320.Am26_m1_13_b3.S16_21.r256_nw.1 r22_T = true := by decide +kernel
theorem r22_agr : EKPS.Link.agr r22_T APHK.RP320.B0001.r22 = true := by decide +kernel
theorem r22_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW320.Am26_m1_13_b3.S16_21.r256_pc P55L.LW320.Am26_m1_13_b3.S16_21.r256_h P55L.LW320.Am26_m1_13_b3.S16_21.r256_rR P55L.LW320.Am26_m1_13_b3.S16_21.r256_rI P55L.LW320.Am26_m1_13_b3.S16_21.r256_nw.1 :=
  APH.LinkP.tubeKillK_of_P (T := r22_T) r22_rec rfl r22_agr APHK.RP320.B0001.c22

def r23_T : RecD := ⟨P55L.LW320.Am26_m1_13_b3.S16_21.r258_pc, P55L.LW320.Am26_m1_13_b3.S16_21.r258_h, P55L.LW320.Am26_m1_13_b3.S16_21.r258_rR, P55L.LW320.Am26_m1_13_b3.S16_21.r258_rI, APHK.RP320.B0001.r23.wd, APHK.RP320.B0001.r23.cen⟩
theorem r23_rec : recOK K9 K6 ts6 P55L.LW320.Am26_m1_13_b3.S16_21.r258_nw.1 r23_T = true := by decide +kernel
theorem r23_agr : EKPS.Link.agr r23_T APHK.RP320.B0001.r23 = true := by decide +kernel
theorem r23_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW320.Am26_m1_13_b3.S16_21.r258_pc P55L.LW320.Am26_m1_13_b3.S16_21.r258_h P55L.LW320.Am26_m1_13_b3.S16_21.r258_rR P55L.LW320.Am26_m1_13_b3.S16_21.r258_rI P55L.LW320.Am26_m1_13_b3.S16_21.r258_nw.1 :=
  APH.LinkP.tubeKillK_of_P (T := r23_T) r23_rec rfl r23_agr APHK.RP320.B0001.c23

def r24_T : RecD := ⟨P55L.LW320.Am26_m1_13_b3.S16_21.r260_pc, P55L.LW320.Am26_m1_13_b3.S16_21.r260_h, P55L.LW320.Am26_m1_13_b3.S16_21.r260_rR, P55L.LW320.Am26_m1_13_b3.S16_21.r260_rI, APHK.RP320.B0001.r24.wd, APHK.RP320.B0001.r24.cen⟩
theorem r24_rec : recOK K9 K6 ts6 P55L.LW320.Am26_m1_13_b3.S16_21.r260_nw.1 r24_T = true := by decide +kernel
theorem r24_agr : EKPS.Link.agr r24_T APHK.RP320.B0001.r24 = true := by decide +kernel
theorem r24_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW320.Am26_m1_13_b3.S16_21.r260_pc P55L.LW320.Am26_m1_13_b3.S16_21.r260_h P55L.LW320.Am26_m1_13_b3.S16_21.r260_rR P55L.LW320.Am26_m1_13_b3.S16_21.r260_rI P55L.LW320.Am26_m1_13_b3.S16_21.r260_nw.1 :=
  APH.LinkP.tubeKillK_of_P (T := r24_T) r24_rec rfl r24_agr APHK.RP320.B0001.c24

def r25_T : RecD := ⟨P55L.LW320.Am26_m1_13_b3.S16_22.r264_pc, P55L.LW320.Am26_m1_13_b3.S16_22.r264_h, P55L.LW320.Am26_m1_13_b3.S16_22.r264_rR, P55L.LW320.Am26_m1_13_b3.S16_22.r264_rI, APHK.RP320.B0002.r25.wd, APHK.RP320.B0002.r25.cen⟩
theorem r25_rec : recOK K9 K6 ts6 P55L.LW320.Am26_m1_13_b3.S16_22.r264_nw.1 r25_T = true := by decide +kernel
theorem r25_agr : EKPS.Link.agr r25_T APHK.RP320.B0002.r25 = true := by decide +kernel
theorem r25_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW320.Am26_m1_13_b3.S16_22.r264_pc P55L.LW320.Am26_m1_13_b3.S16_22.r264_h P55L.LW320.Am26_m1_13_b3.S16_22.r264_rR P55L.LW320.Am26_m1_13_b3.S16_22.r264_rI P55L.LW320.Am26_m1_13_b3.S16_22.r264_nw.1 :=
  APH.LinkP.tubeKillK_of_P (T := r25_T) r25_rec rfl r25_agr APHK.RP320.B0002.c25

def r26_T : RecD := ⟨P55L.LW320.Am26_m1_13_b3.S16_22.r266_pc, P55L.LW320.Am26_m1_13_b3.S16_22.r266_h, P55L.LW320.Am26_m1_13_b3.S16_22.r266_rR, P55L.LW320.Am26_m1_13_b3.S16_22.r266_rI, APHK.RP320.B0002.r26.wd, APHK.RP320.B0002.r26.cen⟩
theorem r26_rec : recOK K9 K6 ts6 P55L.LW320.Am26_m1_13_b3.S16_22.r266_nw.1 r26_T = true := by decide +kernel
theorem r26_agr : EKPS.Link.agr r26_T APHK.RP320.B0002.r26 = true := by decide +kernel
theorem r26_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW320.Am26_m1_13_b3.S16_22.r266_pc P55L.LW320.Am26_m1_13_b3.S16_22.r266_h P55L.LW320.Am26_m1_13_b3.S16_22.r266_rR P55L.LW320.Am26_m1_13_b3.S16_22.r266_rI P55L.LW320.Am26_m1_13_b3.S16_22.r266_nw.1 :=
  APH.LinkP.tubeKillK_of_P (T := r26_T) r26_rec rfl r26_agr APHK.RP320.B0002.c26

def r27_T : RecD := ⟨P55L.LW320.Am26_m1_13_b3.S16_22.r269_pc, P55L.LW320.Am26_m1_13_b3.S16_22.r269_h, P55L.LW320.Am26_m1_13_b3.S16_22.r269_rR, P55L.LW320.Am26_m1_13_b3.S16_22.r269_rI, APHK.RP320.B0002.r27.wd, APHK.RP320.B0002.r27.cen⟩
theorem r27_rec : recOK K9 K6 ts6 P55L.LW320.Am26_m1_13_b3.S16_22.r269_nw.1 r27_T = true := by decide +kernel
theorem r27_agr : EKPS.Link.agr r27_T APHK.RP320.B0002.r27 = true := by decide +kernel
theorem r27_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW320.Am26_m1_13_b3.S16_22.r269_pc P55L.LW320.Am26_m1_13_b3.S16_22.r269_h P55L.LW320.Am26_m1_13_b3.S16_22.r269_rR P55L.LW320.Am26_m1_13_b3.S16_22.r269_rI P55L.LW320.Am26_m1_13_b3.S16_22.r269_nw.1 :=
  APH.LinkP.tubeKillK_of_P (T := r27_T) r27_rec rfl r27_agr APHK.RP320.B0002.c27

def r28_T : RecD := ⟨P55L.LW320.Am26_m1_13_b3.S16_22.r270_pc, P55L.LW320.Am26_m1_13_b3.S16_22.r270_h, P55L.LW320.Am26_m1_13_b3.S16_22.r270_rR, P55L.LW320.Am26_m1_13_b3.S16_22.r270_rI, APHK.RP320.B0002.r28.wd, APHK.RP320.B0002.r28.cen⟩
theorem r28_rec : recOK K9 K6 ts6 P55L.LW320.Am26_m1_13_b3.S16_22.r270_nw.1 r28_T = true := by decide +kernel
theorem r28_agr : EKPS.Link.agr r28_T APHK.RP320.B0002.r28 = true := by decide +kernel
theorem r28_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW320.Am26_m1_13_b3.S16_22.r270_pc P55L.LW320.Am26_m1_13_b3.S16_22.r270_h P55L.LW320.Am26_m1_13_b3.S16_22.r270_rR P55L.LW320.Am26_m1_13_b3.S16_22.r270_rI P55L.LW320.Am26_m1_13_b3.S16_22.r270_nw.1 :=
  APH.LinkP.tubeKillK_of_P (T := r28_T) r28_rec rfl r28_agr APHK.RP320.B0002.c28

def r29_T : RecD := ⟨P55L.LW320.Am26_m1_13_b3.S16_25.r310_pc, P55L.LW320.Am26_m1_13_b3.S16_25.r310_h, P55L.LW320.Am26_m1_13_b3.S16_25.r310_rR, P55L.LW320.Am26_m1_13_b3.S16_25.r310_rI, APHK.RP320.B0002.r29.wd, APHK.RP320.B0002.r29.cen⟩
theorem r29_rec : recOK K9 K6 ts6 P55L.LW320.Am26_m1_13_b3.S16_25.r310_nw.1 r29_T = true := by decide +kernel
theorem r29_agr : EKPS.Link.agr r29_T APHK.RP320.B0002.r29 = true := by decide +kernel
theorem r29_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW320.Am26_m1_13_b3.S16_25.r310_pc P55L.LW320.Am26_m1_13_b3.S16_25.r310_h P55L.LW320.Am26_m1_13_b3.S16_25.r310_rR P55L.LW320.Am26_m1_13_b3.S16_25.r310_rI P55L.LW320.Am26_m1_13_b3.S16_25.r310_nw.1 :=
  APH.LinkP.tubeKillK_of_P (T := r29_T) r29_rec rfl r29_agr APHK.RP320.B0002.c29

def r30_T : RecD := ⟨P55L.LW320.Am26_m1_13_b3.S16_25.r311_pc, P55L.LW320.Am26_m1_13_b3.S16_25.r311_h, P55L.LW320.Am26_m1_13_b3.S16_25.r311_rR, P55L.LW320.Am26_m1_13_b3.S16_25.r311_rI, APHK.RP320.B0002.r30.wd, APHK.RP320.B0002.r30.cen⟩
theorem r30_rec : recOK K9 K6 ts6 P55L.LW320.Am26_m1_13_b3.S16_25.r311_nw.1 r30_T = true := by decide +kernel
theorem r30_agr : EKPS.Link.agr r30_T APHK.RP320.B0002.r30 = true := by decide +kernel
theorem r30_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW320.Am26_m1_13_b3.S16_25.r311_pc P55L.LW320.Am26_m1_13_b3.S16_25.r311_h P55L.LW320.Am26_m1_13_b3.S16_25.r311_rR P55L.LW320.Am26_m1_13_b3.S16_25.r311_rI P55L.LW320.Am26_m1_13_b3.S16_25.r311_nw.1 :=
  APH.LinkP.tubeKillK_of_P (T := r30_T) r30_rec rfl r30_agr APHK.RP320.B0002.c30

def r31_T : RecD := ⟨P55L.LW320.Am26_m1_13_b3.S16_26.r312_pc, P55L.LW320.Am26_m1_13_b3.S16_26.r312_h, P55L.LW320.Am26_m1_13_b3.S16_26.r312_rR, P55L.LW320.Am26_m1_13_b3.S16_26.r312_rI, APHK.RP320.B0002.r31.wd, APHK.RP320.B0002.r31.cen⟩
theorem r31_rec : recOK K9 K6 ts6 P55L.LW320.Am26_m1_13_b3.S16_26.r312_nw.1 r31_T = true := by decide +kernel
theorem r31_agr : EKPS.Link.agr r31_T APHK.RP320.B0002.r31 = true := by decide +kernel
theorem r31_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW320.Am26_m1_13_b3.S16_26.r312_pc P55L.LW320.Am26_m1_13_b3.S16_26.r312_h P55L.LW320.Am26_m1_13_b3.S16_26.r312_rR P55L.LW320.Am26_m1_13_b3.S16_26.r312_rI P55L.LW320.Am26_m1_13_b3.S16_26.r312_nw.1 :=
  APH.LinkP.tubeKillK_of_P (T := r31_T) r31_rec rfl r31_agr APHK.RP320.B0002.c31

def r32_T : RecD := ⟨P55L.LW320.Am26_m1_13_b3.S16_26.r313_pc, P55L.LW320.Am26_m1_13_b3.S16_26.r313_h, P55L.LW320.Am26_m1_13_b3.S16_26.r313_rR, P55L.LW320.Am26_m1_13_b3.S16_26.r313_rI, APHK.RP320.B0002.r32.wd, APHK.RP320.B0002.r32.cen⟩
theorem r32_rec : recOK K9 K6 ts6 P55L.LW320.Am26_m1_13_b3.S16_26.r313_nw.1 r32_T = true := by decide +kernel
theorem r32_agr : EKPS.Link.agr r32_T APHK.RP320.B0002.r32 = true := by decide +kernel
theorem r32_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW320.Am26_m1_13_b3.S16_26.r313_pc P55L.LW320.Am26_m1_13_b3.S16_26.r313_h P55L.LW320.Am26_m1_13_b3.S16_26.r313_rR P55L.LW320.Am26_m1_13_b3.S16_26.r313_rI P55L.LW320.Am26_m1_13_b3.S16_26.r313_nw.1 :=
  APH.LinkP.tubeKillK_of_P (T := r32_T) r32_rec rfl r32_agr APHK.RP320.B0002.c32

def r33_T : RecD := ⟨P55L.LW320.Am26_m1_13_b3.S16_26.r315_pc, P55L.LW320.Am26_m1_13_b3.S16_26.r315_h, P55L.LW320.Am26_m1_13_b3.S16_26.r315_rR, P55L.LW320.Am26_m1_13_b3.S16_26.r315_rI, APHK.RP320.B0002.r33.wd, APHK.RP320.B0002.r33.cen⟩
theorem r33_rec : recOK K9 K6 ts6 P55L.LW320.Am26_m1_13_b3.S16_26.r315_nw.1 r33_T = true := by decide +kernel
theorem r33_agr : EKPS.Link.agr r33_T APHK.RP320.B0002.r33 = true := by decide +kernel
theorem r33_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW320.Am26_m1_13_b3.S16_26.r315_pc P55L.LW320.Am26_m1_13_b3.S16_26.r315_h P55L.LW320.Am26_m1_13_b3.S16_26.r315_rR P55L.LW320.Am26_m1_13_b3.S16_26.r315_rI P55L.LW320.Am26_m1_13_b3.S16_26.r315_nw.1 :=
  APH.LinkP.tubeKillK_of_P (T := r33_T) r33_rec rfl r33_agr APHK.RP320.B0002.c33

def r34_T : RecD := ⟨P55L.LW320.Am26_m1_13_b3.S16_26.r317_pc, P55L.LW320.Am26_m1_13_b3.S16_26.r317_h, P55L.LW320.Am26_m1_13_b3.S16_26.r317_rR, P55L.LW320.Am26_m1_13_b3.S16_26.r317_rI, APHK.RP320.B0002.r34.wd, APHK.RP320.B0002.r34.cen⟩
theorem r34_rec : recOK K9 K6 ts6 P55L.LW320.Am26_m1_13_b3.S16_26.r317_nw.1 r34_T = true := by decide +kernel
theorem r34_agr : EKPS.Link.agr r34_T APHK.RP320.B0002.r34 = true := by decide +kernel
theorem r34_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW320.Am26_m1_13_b3.S16_26.r317_pc P55L.LW320.Am26_m1_13_b3.S16_26.r317_h P55L.LW320.Am26_m1_13_b3.S16_26.r317_rR P55L.LW320.Am26_m1_13_b3.S16_26.r317_rI P55L.LW320.Am26_m1_13_b3.S16_26.r317_nw.1 :=
  APH.LinkP.tubeKillK_of_P (T := r34_T) r34_rec rfl r34_agr APHK.RP320.B0002.c34

def r35_T : RecD := ⟨P55L.LW320.Am26_m1_13_b3.S16_26.r320_pc, P55L.LW320.Am26_m1_13_b3.S16_26.r320_h, P55L.LW320.Am26_m1_13_b3.S16_26.r320_rR, P55L.LW320.Am26_m1_13_b3.S16_26.r320_rI, APHK.RP320.B0002.r35.wd, APHK.RP320.B0002.r35.cen⟩
theorem r35_rec : recOK K9 K6 ts6 P55L.LW320.Am26_m1_13_b3.S16_26.r320_nw.1 r35_T = true := by decide +kernel
theorem r35_agr : EKPS.Link.agr r35_T APHK.RP320.B0002.r35 = true := by decide +kernel
theorem r35_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW320.Am26_m1_13_b3.S16_26.r320_pc P55L.LW320.Am26_m1_13_b3.S16_26.r320_h P55L.LW320.Am26_m1_13_b3.S16_26.r320_rR P55L.LW320.Am26_m1_13_b3.S16_26.r320_rI P55L.LW320.Am26_m1_13_b3.S16_26.r320_nw.1 :=
  APH.LinkP.tubeKillK_of_P (T := r35_T) r35_rec rfl r35_agr APHK.RP320.B0002.c35

def r36_T : RecD := ⟨P55L.LW320.Am26_m1_13_b3.S16_26.r322_pc, P55L.LW320.Am26_m1_13_b3.S16_26.r322_h, P55L.LW320.Am26_m1_13_b3.S16_26.r322_rR, P55L.LW320.Am26_m1_13_b3.S16_26.r322_rI, APHK.RP320.B0002.r36.wd, APHK.RP320.B0002.r36.cen⟩
theorem r36_rec : recOK K9 K6 ts6 P55L.LW320.Am26_m1_13_b3.S16_26.r322_nw.1 r36_T = true := by decide +kernel
theorem r36_agr : EKPS.Link.agr r36_T APHK.RP320.B0002.r36 = true := by decide +kernel
theorem r36_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW320.Am26_m1_13_b3.S16_26.r322_pc P55L.LW320.Am26_m1_13_b3.S16_26.r322_h P55L.LW320.Am26_m1_13_b3.S16_26.r322_rR P55L.LW320.Am26_m1_13_b3.S16_26.r322_rI P55L.LW320.Am26_m1_13_b3.S16_26.r322_nw.1 :=
  APH.LinkP.tubeKillK_of_P (T := r36_T) r36_rec rfl r36_agr APHK.RP320.B0002.c36

def r37_T : RecD := ⟨P55L.LW320.Am26_m1_13_b3.S16_27.r325_pc, P55L.LW320.Am26_m1_13_b3.S16_27.r325_h, P55L.LW320.Am26_m1_13_b3.S16_27.r325_rR, P55L.LW320.Am26_m1_13_b3.S16_27.r325_rI, APHK.RP320.B0003.r37.wd, APHK.RP320.B0003.r37.cen⟩
theorem r37_rec : recOK K9 K6 ts6 P55L.LW320.Am26_m1_13_b3.S16_27.r325_nw.1 r37_T = true := by decide +kernel
theorem r37_agr : EKPS.Link.agr r37_T APHK.RP320.B0003.r37 = true := by decide +kernel
theorem r37_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW320.Am26_m1_13_b3.S16_27.r325_pc P55L.LW320.Am26_m1_13_b3.S16_27.r325_h P55L.LW320.Am26_m1_13_b3.S16_27.r325_rR P55L.LW320.Am26_m1_13_b3.S16_27.r325_rI P55L.LW320.Am26_m1_13_b3.S16_27.r325_nw.1 :=
  APH.LinkP.tubeKillK_of_P (T := r37_T) r37_rec rfl r37_agr APHK.RP320.B0003.c37

def r38_T : RecD := ⟨P55L.LW320.Am26_m1_13_b3.S16_27.r326_pc, P55L.LW320.Am26_m1_13_b3.S16_27.r326_h, P55L.LW320.Am26_m1_13_b3.S16_27.r326_rR, P55L.LW320.Am26_m1_13_b3.S16_27.r326_rI, APHK.RP320.B0003.r38.wd, APHK.RP320.B0003.r38.cen⟩
theorem r38_rec : recOK K9 K6 ts6 P55L.LW320.Am26_m1_13_b3.S16_27.r326_nw.1 r38_T = true := by decide +kernel
theorem r38_agr : EKPS.Link.agr r38_T APHK.RP320.B0003.r38 = true := by decide +kernel
theorem r38_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW320.Am26_m1_13_b3.S16_27.r326_pc P55L.LW320.Am26_m1_13_b3.S16_27.r326_h P55L.LW320.Am26_m1_13_b3.S16_27.r326_rR P55L.LW320.Am26_m1_13_b3.S16_27.r326_rI P55L.LW320.Am26_m1_13_b3.S16_27.r326_nw.1 :=
  APH.LinkP.tubeKillK_of_P (T := r38_T) r38_rec rfl r38_agr APHK.RP320.B0003.c38

def r39_T : RecD := ⟨P55L.LW320.Am26_m1_13_b3.S16_27.r331_pc, P55L.LW320.Am26_m1_13_b3.S16_27.r331_h, P55L.LW320.Am26_m1_13_b3.S16_27.r331_rR, P55L.LW320.Am26_m1_13_b3.S16_27.r331_rI, APHK.RP320.B0003.r39.wd, APHK.RP320.B0003.r39.cen⟩
theorem r39_rec : recOK K9 K6 ts6 P55L.LW320.Am26_m1_13_b3.S16_27.r331_nw.1 r39_T = true := by decide +kernel
theorem r39_agr : EKPS.Link.agr r39_T APHK.RP320.B0003.r39 = true := by decide +kernel
theorem r39_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW320.Am26_m1_13_b3.S16_27.r331_pc P55L.LW320.Am26_m1_13_b3.S16_27.r331_h P55L.LW320.Am26_m1_13_b3.S16_27.r331_rR P55L.LW320.Am26_m1_13_b3.S16_27.r331_rI P55L.LW320.Am26_m1_13_b3.S16_27.r331_nw.1 :=
  APH.LinkP.tubeKillK_of_P (T := r39_T) r39_rec rfl r39_agr APHK.RP320.B0003.c39

def r40_T : RecD := ⟨P55L.LW320.Am26_m1_13_b3.S16_27.r333_pc, P55L.LW320.Am26_m1_13_b3.S16_27.r333_h, P55L.LW320.Am26_m1_13_b3.S16_27.r333_rR, P55L.LW320.Am26_m1_13_b3.S16_27.r333_rI, APHK.RP320.B0003.r40.wd, APHK.RP320.B0003.r40.cen⟩
theorem r40_rec : recOK K9 K6 ts6 P55L.LW320.Am26_m1_13_b3.S16_27.r333_nw.1 r40_T = true := by decide +kernel
theorem r40_agr : EKPS.Link.agr r40_T APHK.RP320.B0003.r40 = true := by decide +kernel
theorem r40_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW320.Am26_m1_13_b3.S16_27.r333_pc P55L.LW320.Am26_m1_13_b3.S16_27.r333_h P55L.LW320.Am26_m1_13_b3.S16_27.r333_rR P55L.LW320.Am26_m1_13_b3.S16_27.r333_rI P55L.LW320.Am26_m1_13_b3.S16_27.r333_nw.1 :=
  APH.LinkP.tubeKillK_of_P (T := r40_T) r40_rec rfl r40_agr APHK.RP320.B0003.c40

end

end EKPL.RP320.L0000

#print axioms EKPL.RP320.L0000.r1_killK
#print axioms EKPL.RP320.L0000.r2_killK
#print axioms EKPL.RP320.L0000.r3_killK
#print axioms EKPL.RP320.L0000.r4_killK
#print axioms EKPL.RP320.L0000.r5_killK
#print axioms EKPL.RP320.L0000.r6_killK
#print axioms EKPL.RP320.L0000.r7_killK
#print axioms EKPL.RP320.L0000.r8_killK
#print axioms EKPL.RP320.L0000.r9_killK
#print axioms EKPL.RP320.L0000.r10_killK
#print axioms EKPL.RP320.L0000.r11_killK
#print axioms EKPL.RP320.L0000.r12_killK
#print axioms EKPL.RP320.L0000.r13_killK
#print axioms EKPL.RP320.L0000.r14_killK
#print axioms EKPL.RP320.L0000.r15_killK
#print axioms EKPL.RP320.L0000.r16_killK
#print axioms EKPL.RP320.L0000.r17_killK
#print axioms EKPL.RP320.L0000.r18_killK
#print axioms EKPL.RP320.L0000.r19_killK
#print axioms EKPL.RP320.L0000.r20_killK
#print axioms EKPL.RP320.L0000.r21_killK
#print axioms EKPL.RP320.L0000.r22_killK
#print axioms EKPL.RP320.L0000.r23_killK
#print axioms EKPL.RP320.L0000.r24_killK
#print axioms EKPL.RP320.L0000.r25_killK
#print axioms EKPL.RP320.L0000.r26_killK
#print axioms EKPL.RP320.L0000.r27_killK
#print axioms EKPL.RP320.L0000.r28_killK
#print axioms EKPL.RP320.L0000.r29_killK
#print axioms EKPL.RP320.L0000.r30_killK
#print axioms EKPL.RP320.L0000.r31_killK
#print axioms EKPL.RP320.L0000.r32_killK
#print axioms EKPL.RP320.L0000.r33_killK
#print axioms EKPL.RP320.L0000.r34_killK
#print axioms EKPL.RP320.L0000.r35_killK
#print axioms EKPL.RP320.L0000.r36_killK
#print axioms EKPL.RP320.L0000.r37_killK
#print axioms EKPL.RP320.L0000.r38_killK
#print axioms EKPL.RP320.L0000.r39_killK
#print axioms EKPL.RP320.L0000.r40_killK
