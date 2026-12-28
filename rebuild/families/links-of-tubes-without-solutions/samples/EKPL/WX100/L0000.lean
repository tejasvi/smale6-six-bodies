import EKPK.WX100.B0000
import EKPK.WX100.B0001
import EKPS.LinkV1
import P55L.LW100.Am53_0_7_b3.S22
import P55L.LW100.Am53_0_7_b3.S25
import P55L.LW100.Am53_0_7_b3.S27
import P55L.LW100.Am53_0_7_b3.S28
import P55L.LW100.Am53_0_7_b3.S31
import P55L.LW100.Am53_0_7_b3.S32
import P55L.LW100.Am53_0_7_b3.S37
import P55L.LW100.Am53_0_7_b3.S40
import P55L.LW100.Am54_0_7_b3.S16
import P55L.LW100.Am54_0_7_b3.S19
import P55L.LW100.Am54_0_7_b3.S27
import P55L.LW100.Am54_0_7_b3.S28

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! written by ekChart1 coreA/pole/linkgen.py: curve I, uncut tubes of t11b2b that are dead by the masses and by sizes, both lifts (EKPS.chk), as Q12F.TubeKillK at the constants of the tubes -/

namespace EKPL.WX100.L0000

noncomputable section

open MixTM5 MixTMKitsW192 P55E Q12R

def r1_T : RecD := ⟨P55L.LW100.Am53_0_7_b3.S22.r0_pc, P55L.LW100.Am53_0_7_b3.S22.r0_h, P55L.LW100.Am53_0_7_b3.S22.r0_rR, P55L.LW100.Am53_0_7_b3.S22.r0_rI, EKPK.WX100.B0000.r1.wd, EKPK.WX100.B0000.r1.cen⟩
theorem r1_rec : recOK K9 K6 ts6 P55L.LW100.Am53_0_7_b3.S22.r0_nw.1 r1_T = true := by decide +kernel
theorem r1_agr : EKPS.Link.agr r1_T EKPK.WX100.B0000.r1 = true := by decide +kernel
theorem r1_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW100.Am53_0_7_b3.S22.r0_pc P55L.LW100.Am53_0_7_b3.S22.r0_h P55L.LW100.Am53_0_7_b3.S22.r0_rR P55L.LW100.Am53_0_7_b3.S22.r0_rI P55L.LW100.Am53_0_7_b3.S22.r0_nw.1 :=
  EKPS.Link.tubeKillK_of (T := r1_T) r1_rec rfl r1_agr EKPK.WX100.B0000.c1

def r2_T : RecD := ⟨P55L.LW100.Am53_0_7_b3.S22.r1_pc, P55L.LW100.Am53_0_7_b3.S22.r1_h, P55L.LW100.Am53_0_7_b3.S22.r1_rR, P55L.LW100.Am53_0_7_b3.S22.r1_rI, EKPK.WX100.B0000.r2.wd, EKPK.WX100.B0000.r2.cen⟩
theorem r2_rec : recOK K9 K6 ts6 P55L.LW100.Am53_0_7_b3.S22.r1_nw.1 r2_T = true := by decide +kernel
theorem r2_agr : EKPS.Link.agr r2_T EKPK.WX100.B0000.r2 = true := by decide +kernel
theorem r2_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW100.Am53_0_7_b3.S22.r1_pc P55L.LW100.Am53_0_7_b3.S22.r1_h P55L.LW100.Am53_0_7_b3.S22.r1_rR P55L.LW100.Am53_0_7_b3.S22.r1_rI P55L.LW100.Am53_0_7_b3.S22.r1_nw.1 :=
  EKPS.Link.tubeKillK_of (T := r2_T) r2_rec rfl r2_agr EKPK.WX100.B0000.c2

def r3_T : RecD := ⟨P55L.LW100.Am53_0_7_b3.S22.r2_pc, P55L.LW100.Am53_0_7_b3.S22.r2_h, P55L.LW100.Am53_0_7_b3.S22.r2_rR, P55L.LW100.Am53_0_7_b3.S22.r2_rI, EKPK.WX100.B0000.r3.wd, EKPK.WX100.B0000.r3.cen⟩
theorem r3_rec : recOK K9 K6 ts6 P55L.LW100.Am53_0_7_b3.S22.r2_nw.1 r3_T = true := by decide +kernel
theorem r3_agr : EKPS.Link.agr r3_T EKPK.WX100.B0000.r3 = true := by decide +kernel
theorem r3_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW100.Am53_0_7_b3.S22.r2_pc P55L.LW100.Am53_0_7_b3.S22.r2_h P55L.LW100.Am53_0_7_b3.S22.r2_rR P55L.LW100.Am53_0_7_b3.S22.r2_rI P55L.LW100.Am53_0_7_b3.S22.r2_nw.1 :=
  EKPS.Link.tubeKillK_of (T := r3_T) r3_rec rfl r3_agr EKPK.WX100.B0000.c3

def r4_T : RecD := ⟨P55L.LW100.Am53_0_7_b3.S22.r3_pc, P55L.LW100.Am53_0_7_b3.S22.r3_h, P55L.LW100.Am53_0_7_b3.S22.r3_rR, P55L.LW100.Am53_0_7_b3.S22.r3_rI, EKPK.WX100.B0000.r4.wd, EKPK.WX100.B0000.r4.cen⟩
theorem r4_rec : recOK K9 K6 ts6 P55L.LW100.Am53_0_7_b3.S22.r3_nw.1 r4_T = true := by decide +kernel
theorem r4_agr : EKPS.Link.agr r4_T EKPK.WX100.B0000.r4 = true := by decide +kernel
theorem r4_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW100.Am53_0_7_b3.S22.r3_pc P55L.LW100.Am53_0_7_b3.S22.r3_h P55L.LW100.Am53_0_7_b3.S22.r3_rR P55L.LW100.Am53_0_7_b3.S22.r3_rI P55L.LW100.Am53_0_7_b3.S22.r3_nw.1 :=
  EKPS.Link.tubeKillK_of (T := r4_T) r4_rec rfl r4_agr EKPK.WX100.B0000.c4

def r5_T : RecD := ⟨P55L.LW100.Am53_0_7_b3.S25.r0_pc, P55L.LW100.Am53_0_7_b3.S25.r0_h, P55L.LW100.Am53_0_7_b3.S25.r0_rR, P55L.LW100.Am53_0_7_b3.S25.r0_rI, EKPK.WX100.B0000.r5.wd, EKPK.WX100.B0000.r5.cen⟩
theorem r5_rec : recOK K9 K6 ts6 P55L.LW100.Am53_0_7_b3.S25.r0_nw.1 r5_T = true := by decide +kernel
theorem r5_agr : EKPS.Link.agr r5_T EKPK.WX100.B0000.r5 = true := by decide +kernel
theorem r5_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW100.Am53_0_7_b3.S25.r0_pc P55L.LW100.Am53_0_7_b3.S25.r0_h P55L.LW100.Am53_0_7_b3.S25.r0_rR P55L.LW100.Am53_0_7_b3.S25.r0_rI P55L.LW100.Am53_0_7_b3.S25.r0_nw.1 :=
  EKPS.Link.tubeKillK_of (T := r5_T) r5_rec rfl r5_agr EKPK.WX100.B0000.c5

def r6_T : RecD := ⟨P55L.LW100.Am53_0_7_b3.S25.r1_pc, P55L.LW100.Am53_0_7_b3.S25.r1_h, P55L.LW100.Am53_0_7_b3.S25.r1_rR, P55L.LW100.Am53_0_7_b3.S25.r1_rI, EKPK.WX100.B0000.r6.wd, EKPK.WX100.B0000.r6.cen⟩
theorem r6_rec : recOK K9 K6 ts6 P55L.LW100.Am53_0_7_b3.S25.r1_nw.1 r6_T = true := by decide +kernel
theorem r6_agr : EKPS.Link.agr r6_T EKPK.WX100.B0000.r6 = true := by decide +kernel
theorem r6_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW100.Am53_0_7_b3.S25.r1_pc P55L.LW100.Am53_0_7_b3.S25.r1_h P55L.LW100.Am53_0_7_b3.S25.r1_rR P55L.LW100.Am53_0_7_b3.S25.r1_rI P55L.LW100.Am53_0_7_b3.S25.r1_nw.1 :=
  EKPS.Link.tubeKillK_of (T := r6_T) r6_rec rfl r6_agr EKPK.WX100.B0000.c6

def r7_T : RecD := ⟨P55L.LW100.Am53_0_7_b3.S25.r2_pc, P55L.LW100.Am53_0_7_b3.S25.r2_h, P55L.LW100.Am53_0_7_b3.S25.r2_rR, P55L.LW100.Am53_0_7_b3.S25.r2_rI, EKPK.WX100.B0000.r7.wd, EKPK.WX100.B0000.r7.cen⟩
theorem r7_rec : recOK K9 K6 ts6 P55L.LW100.Am53_0_7_b3.S25.r2_nw.1 r7_T = true := by decide +kernel
theorem r7_agr : EKPS.Link.agr r7_T EKPK.WX100.B0000.r7 = true := by decide +kernel
theorem r7_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW100.Am53_0_7_b3.S25.r2_pc P55L.LW100.Am53_0_7_b3.S25.r2_h P55L.LW100.Am53_0_7_b3.S25.r2_rR P55L.LW100.Am53_0_7_b3.S25.r2_rI P55L.LW100.Am53_0_7_b3.S25.r2_nw.1 :=
  EKPS.Link.tubeKillK_of (T := r7_T) r7_rec rfl r7_agr EKPK.WX100.B0000.c7

def r8_T : RecD := ⟨P55L.LW100.Am53_0_7_b3.S25.r3_pc, P55L.LW100.Am53_0_7_b3.S25.r3_h, P55L.LW100.Am53_0_7_b3.S25.r3_rR, P55L.LW100.Am53_0_7_b3.S25.r3_rI, EKPK.WX100.B0000.r8.wd, EKPK.WX100.B0000.r8.cen⟩
theorem r8_rec : recOK K9 K6 ts6 P55L.LW100.Am53_0_7_b3.S25.r3_nw.1 r8_T = true := by decide +kernel
theorem r8_agr : EKPS.Link.agr r8_T EKPK.WX100.B0000.r8 = true := by decide +kernel
theorem r8_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW100.Am53_0_7_b3.S25.r3_pc P55L.LW100.Am53_0_7_b3.S25.r3_h P55L.LW100.Am53_0_7_b3.S25.r3_rR P55L.LW100.Am53_0_7_b3.S25.r3_rI P55L.LW100.Am53_0_7_b3.S25.r3_nw.1 :=
  EKPS.Link.tubeKillK_of (T := r8_T) r8_rec rfl r8_agr EKPK.WX100.B0000.c8

def r9_T : RecD := ⟨P55L.LW100.Am53_0_7_b3.S27.r0_pc, P55L.LW100.Am53_0_7_b3.S27.r0_h, P55L.LW100.Am53_0_7_b3.S27.r0_rR, P55L.LW100.Am53_0_7_b3.S27.r0_rI, EKPK.WX100.B0000.r9.wd, EKPK.WX100.B0000.r9.cen⟩
theorem r9_rec : recOK K9 K6 ts6 P55L.LW100.Am53_0_7_b3.S27.r0_nw.1 r9_T = true := by decide +kernel
theorem r9_agr : EKPS.Link.agr r9_T EKPK.WX100.B0000.r9 = true := by decide +kernel
theorem r9_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW100.Am53_0_7_b3.S27.r0_pc P55L.LW100.Am53_0_7_b3.S27.r0_h P55L.LW100.Am53_0_7_b3.S27.r0_rR P55L.LW100.Am53_0_7_b3.S27.r0_rI P55L.LW100.Am53_0_7_b3.S27.r0_nw.1 :=
  EKPS.Link.tubeKillK_of (T := r9_T) r9_rec rfl r9_agr EKPK.WX100.B0000.c9

def r10_T : RecD := ⟨P55L.LW100.Am53_0_7_b3.S27.r1_pc, P55L.LW100.Am53_0_7_b3.S27.r1_h, P55L.LW100.Am53_0_7_b3.S27.r1_rR, P55L.LW100.Am53_0_7_b3.S27.r1_rI, EKPK.WX100.B0000.r10.wd, EKPK.WX100.B0000.r10.cen⟩
theorem r10_rec : recOK K9 K6 ts6 P55L.LW100.Am53_0_7_b3.S27.r1_nw.1 r10_T = true := by decide +kernel
theorem r10_agr : EKPS.Link.agr r10_T EKPK.WX100.B0000.r10 = true := by decide +kernel
theorem r10_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW100.Am53_0_7_b3.S27.r1_pc P55L.LW100.Am53_0_7_b3.S27.r1_h P55L.LW100.Am53_0_7_b3.S27.r1_rR P55L.LW100.Am53_0_7_b3.S27.r1_rI P55L.LW100.Am53_0_7_b3.S27.r1_nw.1 :=
  EKPS.Link.tubeKillK_of (T := r10_T) r10_rec rfl r10_agr EKPK.WX100.B0000.c10

def r11_T : RecD := ⟨P55L.LW100.Am53_0_7_b3.S27.r2_pc, P55L.LW100.Am53_0_7_b3.S27.r2_h, P55L.LW100.Am53_0_7_b3.S27.r2_rR, P55L.LW100.Am53_0_7_b3.S27.r2_rI, EKPK.WX100.B0000.r11.wd, EKPK.WX100.B0000.r11.cen⟩
theorem r11_rec : recOK K9 K6 ts6 P55L.LW100.Am53_0_7_b3.S27.r2_nw.1 r11_T = true := by decide +kernel
theorem r11_agr : EKPS.Link.agr r11_T EKPK.WX100.B0000.r11 = true := by decide +kernel
theorem r11_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW100.Am53_0_7_b3.S27.r2_pc P55L.LW100.Am53_0_7_b3.S27.r2_h P55L.LW100.Am53_0_7_b3.S27.r2_rR P55L.LW100.Am53_0_7_b3.S27.r2_rI P55L.LW100.Am53_0_7_b3.S27.r2_nw.1 :=
  EKPS.Link.tubeKillK_of (T := r11_T) r11_rec rfl r11_agr EKPK.WX100.B0000.c11

def r12_T : RecD := ⟨P55L.LW100.Am53_0_7_b3.S27.r3_pc, P55L.LW100.Am53_0_7_b3.S27.r3_h, P55L.LW100.Am53_0_7_b3.S27.r3_rR, P55L.LW100.Am53_0_7_b3.S27.r3_rI, EKPK.WX100.B0000.r12.wd, EKPK.WX100.B0000.r12.cen⟩
theorem r12_rec : recOK K9 K6 ts6 P55L.LW100.Am53_0_7_b3.S27.r3_nw.1 r12_T = true := by decide +kernel
theorem r12_agr : EKPS.Link.agr r12_T EKPK.WX100.B0000.r12 = true := by decide +kernel
theorem r12_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW100.Am53_0_7_b3.S27.r3_pc P55L.LW100.Am53_0_7_b3.S27.r3_h P55L.LW100.Am53_0_7_b3.S27.r3_rR P55L.LW100.Am53_0_7_b3.S27.r3_rI P55L.LW100.Am53_0_7_b3.S27.r3_nw.1 :=
  EKPS.Link.tubeKillK_of (T := r12_T) r12_rec rfl r12_agr EKPK.WX100.B0000.c12

def r13_T : RecD := ⟨P55L.LW100.Am53_0_7_b3.S28.r0_pc, P55L.LW100.Am53_0_7_b3.S28.r0_h, P55L.LW100.Am53_0_7_b3.S28.r0_rR, P55L.LW100.Am53_0_7_b3.S28.r0_rI, EKPK.WX100.B0000.r13.wd, EKPK.WX100.B0000.r13.cen⟩
theorem r13_rec : recOK K9 K6 ts6 P55L.LW100.Am53_0_7_b3.S28.r0_nw.1 r13_T = true := by decide +kernel
theorem r13_agr : EKPS.Link.agr r13_T EKPK.WX100.B0000.r13 = true := by decide +kernel
theorem r13_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW100.Am53_0_7_b3.S28.r0_pc P55L.LW100.Am53_0_7_b3.S28.r0_h P55L.LW100.Am53_0_7_b3.S28.r0_rR P55L.LW100.Am53_0_7_b3.S28.r0_rI P55L.LW100.Am53_0_7_b3.S28.r0_nw.1 :=
  EKPS.Link.tubeKillK_of (T := r13_T) r13_rec rfl r13_agr EKPK.WX100.B0000.c13

def r14_T : RecD := ⟨P55L.LW100.Am53_0_7_b3.S28.r1_pc, P55L.LW100.Am53_0_7_b3.S28.r1_h, P55L.LW100.Am53_0_7_b3.S28.r1_rR, P55L.LW100.Am53_0_7_b3.S28.r1_rI, EKPK.WX100.B0000.r14.wd, EKPK.WX100.B0000.r14.cen⟩
theorem r14_rec : recOK K9 K6 ts6 P55L.LW100.Am53_0_7_b3.S28.r1_nw.1 r14_T = true := by decide +kernel
theorem r14_agr : EKPS.Link.agr r14_T EKPK.WX100.B0000.r14 = true := by decide +kernel
theorem r14_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW100.Am53_0_7_b3.S28.r1_pc P55L.LW100.Am53_0_7_b3.S28.r1_h P55L.LW100.Am53_0_7_b3.S28.r1_rR P55L.LW100.Am53_0_7_b3.S28.r1_rI P55L.LW100.Am53_0_7_b3.S28.r1_nw.1 :=
  EKPS.Link.tubeKillK_of (T := r14_T) r14_rec rfl r14_agr EKPK.WX100.B0000.c14

def r15_T : RecD := ⟨P55L.LW100.Am53_0_7_b3.S28.r2_pc, P55L.LW100.Am53_0_7_b3.S28.r2_h, P55L.LW100.Am53_0_7_b3.S28.r2_rR, P55L.LW100.Am53_0_7_b3.S28.r2_rI, EKPK.WX100.B0000.r15.wd, EKPK.WX100.B0000.r15.cen⟩
theorem r15_rec : recOK K9 K6 ts6 P55L.LW100.Am53_0_7_b3.S28.r2_nw.1 r15_T = true := by decide +kernel
theorem r15_agr : EKPS.Link.agr r15_T EKPK.WX100.B0000.r15 = true := by decide +kernel
theorem r15_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW100.Am53_0_7_b3.S28.r2_pc P55L.LW100.Am53_0_7_b3.S28.r2_h P55L.LW100.Am53_0_7_b3.S28.r2_rR P55L.LW100.Am53_0_7_b3.S28.r2_rI P55L.LW100.Am53_0_7_b3.S28.r2_nw.1 :=
  EKPS.Link.tubeKillK_of (T := r15_T) r15_rec rfl r15_agr EKPK.WX100.B0000.c15

def r16_T : RecD := ⟨P55L.LW100.Am53_0_7_b3.S28.r3_pc, P55L.LW100.Am53_0_7_b3.S28.r3_h, P55L.LW100.Am53_0_7_b3.S28.r3_rR, P55L.LW100.Am53_0_7_b3.S28.r3_rI, EKPK.WX100.B0000.r16.wd, EKPK.WX100.B0000.r16.cen⟩
theorem r16_rec : recOK K9 K6 ts6 P55L.LW100.Am53_0_7_b3.S28.r3_nw.1 r16_T = true := by decide +kernel
theorem r16_agr : EKPS.Link.agr r16_T EKPK.WX100.B0000.r16 = true := by decide +kernel
theorem r16_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW100.Am53_0_7_b3.S28.r3_pc P55L.LW100.Am53_0_7_b3.S28.r3_h P55L.LW100.Am53_0_7_b3.S28.r3_rR P55L.LW100.Am53_0_7_b3.S28.r3_rI P55L.LW100.Am53_0_7_b3.S28.r3_nw.1 :=
  EKPS.Link.tubeKillK_of (T := r16_T) r16_rec rfl r16_agr EKPK.WX100.B0000.c16

def r17_T : RecD := ⟨P55L.LW100.Am53_0_7_b3.S31.r0_pc, P55L.LW100.Am53_0_7_b3.S31.r0_h, P55L.LW100.Am53_0_7_b3.S31.r0_rR, P55L.LW100.Am53_0_7_b3.S31.r0_rI, EKPK.WX100.B0000.r17.wd, EKPK.WX100.B0000.r17.cen⟩
theorem r17_rec : recOK K9 K6 ts6 P55L.LW100.Am53_0_7_b3.S31.r0_nw.1 r17_T = true := by decide +kernel
theorem r17_agr : EKPS.Link.agr r17_T EKPK.WX100.B0000.r17 = true := by decide +kernel
theorem r17_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW100.Am53_0_7_b3.S31.r0_pc P55L.LW100.Am53_0_7_b3.S31.r0_h P55L.LW100.Am53_0_7_b3.S31.r0_rR P55L.LW100.Am53_0_7_b3.S31.r0_rI P55L.LW100.Am53_0_7_b3.S31.r0_nw.1 :=
  EKPS.Link.tubeKillK_of (T := r17_T) r17_rec rfl r17_agr EKPK.WX100.B0000.c17

def r18_T : RecD := ⟨P55L.LW100.Am53_0_7_b3.S31.r1_pc, P55L.LW100.Am53_0_7_b3.S31.r1_h, P55L.LW100.Am53_0_7_b3.S31.r1_rR, P55L.LW100.Am53_0_7_b3.S31.r1_rI, EKPK.WX100.B0000.r18.wd, EKPK.WX100.B0000.r18.cen⟩
theorem r18_rec : recOK K9 K6 ts6 P55L.LW100.Am53_0_7_b3.S31.r1_nw.1 r18_T = true := by decide +kernel
theorem r18_agr : EKPS.Link.agr r18_T EKPK.WX100.B0000.r18 = true := by decide +kernel
theorem r18_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW100.Am53_0_7_b3.S31.r1_pc P55L.LW100.Am53_0_7_b3.S31.r1_h P55L.LW100.Am53_0_7_b3.S31.r1_rR P55L.LW100.Am53_0_7_b3.S31.r1_rI P55L.LW100.Am53_0_7_b3.S31.r1_nw.1 :=
  EKPS.Link.tubeKillK_of (T := r18_T) r18_rec rfl r18_agr EKPK.WX100.B0000.c18

def r19_T : RecD := ⟨P55L.LW100.Am53_0_7_b3.S31.r2_pc, P55L.LW100.Am53_0_7_b3.S31.r2_h, P55L.LW100.Am53_0_7_b3.S31.r2_rR, P55L.LW100.Am53_0_7_b3.S31.r2_rI, EKPK.WX100.B0000.r19.wd, EKPK.WX100.B0000.r19.cen⟩
theorem r19_rec : recOK K9 K6 ts6 P55L.LW100.Am53_0_7_b3.S31.r2_nw.1 r19_T = true := by decide +kernel
theorem r19_agr : EKPS.Link.agr r19_T EKPK.WX100.B0000.r19 = true := by decide +kernel
theorem r19_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW100.Am53_0_7_b3.S31.r2_pc P55L.LW100.Am53_0_7_b3.S31.r2_h P55L.LW100.Am53_0_7_b3.S31.r2_rR P55L.LW100.Am53_0_7_b3.S31.r2_rI P55L.LW100.Am53_0_7_b3.S31.r2_nw.1 :=
  EKPS.Link.tubeKillK_of (T := r19_T) r19_rec rfl r19_agr EKPK.WX100.B0000.c19

def r20_T : RecD := ⟨P55L.LW100.Am53_0_7_b3.S31.r3_pc, P55L.LW100.Am53_0_7_b3.S31.r3_h, P55L.LW100.Am53_0_7_b3.S31.r3_rR, P55L.LW100.Am53_0_7_b3.S31.r3_rI, EKPK.WX100.B0000.r20.wd, EKPK.WX100.B0000.r20.cen⟩
theorem r20_rec : recOK K9 K6 ts6 P55L.LW100.Am53_0_7_b3.S31.r3_nw.1 r20_T = true := by decide +kernel
theorem r20_agr : EKPS.Link.agr r20_T EKPK.WX100.B0000.r20 = true := by decide +kernel
theorem r20_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW100.Am53_0_7_b3.S31.r3_pc P55L.LW100.Am53_0_7_b3.S31.r3_h P55L.LW100.Am53_0_7_b3.S31.r3_rR P55L.LW100.Am53_0_7_b3.S31.r3_rI P55L.LW100.Am53_0_7_b3.S31.r3_nw.1 :=
  EKPS.Link.tubeKillK_of (T := r20_T) r20_rec rfl r20_agr EKPK.WX100.B0000.c20

def r21_T : RecD := ⟨P55L.LW100.Am53_0_7_b3.S32.r0_pc, P55L.LW100.Am53_0_7_b3.S32.r0_h, P55L.LW100.Am53_0_7_b3.S32.r0_rR, P55L.LW100.Am53_0_7_b3.S32.r0_rI, EKPK.WX100.B0001.r21.wd, EKPK.WX100.B0001.r21.cen⟩
theorem r21_rec : recOK K9 K6 ts6 P55L.LW100.Am53_0_7_b3.S32.r0_nw.1 r21_T = true := by decide +kernel
theorem r21_agr : EKPS.Link.agr r21_T EKPK.WX100.B0001.r21 = true := by decide +kernel
theorem r21_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW100.Am53_0_7_b3.S32.r0_pc P55L.LW100.Am53_0_7_b3.S32.r0_h P55L.LW100.Am53_0_7_b3.S32.r0_rR P55L.LW100.Am53_0_7_b3.S32.r0_rI P55L.LW100.Am53_0_7_b3.S32.r0_nw.1 :=
  EKPS.Link.tubeKillK_of (T := r21_T) r21_rec rfl r21_agr EKPK.WX100.B0001.c21

def r22_T : RecD := ⟨P55L.LW100.Am53_0_7_b3.S32.r1_pc, P55L.LW100.Am53_0_7_b3.S32.r1_h, P55L.LW100.Am53_0_7_b3.S32.r1_rR, P55L.LW100.Am53_0_7_b3.S32.r1_rI, EKPK.WX100.B0001.r22.wd, EKPK.WX100.B0001.r22.cen⟩
theorem r22_rec : recOK K9 K6 ts6 P55L.LW100.Am53_0_7_b3.S32.r1_nw.1 r22_T = true := by decide +kernel
theorem r22_agr : EKPS.Link.agr r22_T EKPK.WX100.B0001.r22 = true := by decide +kernel
theorem r22_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW100.Am53_0_7_b3.S32.r1_pc P55L.LW100.Am53_0_7_b3.S32.r1_h P55L.LW100.Am53_0_7_b3.S32.r1_rR P55L.LW100.Am53_0_7_b3.S32.r1_rI P55L.LW100.Am53_0_7_b3.S32.r1_nw.1 :=
  EKPS.Link.tubeKillK_of (T := r22_T) r22_rec rfl r22_agr EKPK.WX100.B0001.c22

def r23_T : RecD := ⟨P55L.LW100.Am53_0_7_b3.S32.r2_pc, P55L.LW100.Am53_0_7_b3.S32.r2_h, P55L.LW100.Am53_0_7_b3.S32.r2_rR, P55L.LW100.Am53_0_7_b3.S32.r2_rI, EKPK.WX100.B0001.r23.wd, EKPK.WX100.B0001.r23.cen⟩
theorem r23_rec : recOK K9 K6 ts6 P55L.LW100.Am53_0_7_b3.S32.r2_nw.1 r23_T = true := by decide +kernel
theorem r23_agr : EKPS.Link.agr r23_T EKPK.WX100.B0001.r23 = true := by decide +kernel
theorem r23_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW100.Am53_0_7_b3.S32.r2_pc P55L.LW100.Am53_0_7_b3.S32.r2_h P55L.LW100.Am53_0_7_b3.S32.r2_rR P55L.LW100.Am53_0_7_b3.S32.r2_rI P55L.LW100.Am53_0_7_b3.S32.r2_nw.1 :=
  EKPS.Link.tubeKillK_of (T := r23_T) r23_rec rfl r23_agr EKPK.WX100.B0001.c23

def r24_T : RecD := ⟨P55L.LW100.Am53_0_7_b3.S32.r3_pc, P55L.LW100.Am53_0_7_b3.S32.r3_h, P55L.LW100.Am53_0_7_b3.S32.r3_rR, P55L.LW100.Am53_0_7_b3.S32.r3_rI, EKPK.WX100.B0001.r24.wd, EKPK.WX100.B0001.r24.cen⟩
theorem r24_rec : recOK K9 K6 ts6 P55L.LW100.Am53_0_7_b3.S32.r3_nw.1 r24_T = true := by decide +kernel
theorem r24_agr : EKPS.Link.agr r24_T EKPK.WX100.B0001.r24 = true := by decide +kernel
theorem r24_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW100.Am53_0_7_b3.S32.r3_pc P55L.LW100.Am53_0_7_b3.S32.r3_h P55L.LW100.Am53_0_7_b3.S32.r3_rR P55L.LW100.Am53_0_7_b3.S32.r3_rI P55L.LW100.Am53_0_7_b3.S32.r3_nw.1 :=
  EKPS.Link.tubeKillK_of (T := r24_T) r24_rec rfl r24_agr EKPK.WX100.B0001.c24

def r25_T : RecD := ⟨P55L.LW100.Am53_0_7_b3.S37.r0_pc, P55L.LW100.Am53_0_7_b3.S37.r0_h, P55L.LW100.Am53_0_7_b3.S37.r0_rR, P55L.LW100.Am53_0_7_b3.S37.r0_rI, EKPK.WX100.B0001.r25.wd, EKPK.WX100.B0001.r25.cen⟩
theorem r25_rec : recOK K9 K6 ts6 P55L.LW100.Am53_0_7_b3.S37.r0_nw.1 r25_T = true := by decide +kernel
theorem r25_agr : EKPS.Link.agr r25_T EKPK.WX100.B0001.r25 = true := by decide +kernel
theorem r25_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW100.Am53_0_7_b3.S37.r0_pc P55L.LW100.Am53_0_7_b3.S37.r0_h P55L.LW100.Am53_0_7_b3.S37.r0_rR P55L.LW100.Am53_0_7_b3.S37.r0_rI P55L.LW100.Am53_0_7_b3.S37.r0_nw.1 :=
  EKPS.Link.tubeKillK_of (T := r25_T) r25_rec rfl r25_agr EKPK.WX100.B0001.c25

def r26_T : RecD := ⟨P55L.LW100.Am53_0_7_b3.S37.r1_pc, P55L.LW100.Am53_0_7_b3.S37.r1_h, P55L.LW100.Am53_0_7_b3.S37.r1_rR, P55L.LW100.Am53_0_7_b3.S37.r1_rI, EKPK.WX100.B0001.r26.wd, EKPK.WX100.B0001.r26.cen⟩
theorem r26_rec : recOK K9 K6 ts6 P55L.LW100.Am53_0_7_b3.S37.r1_nw.1 r26_T = true := by decide +kernel
theorem r26_agr : EKPS.Link.agr r26_T EKPK.WX100.B0001.r26 = true := by decide +kernel
theorem r26_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW100.Am53_0_7_b3.S37.r1_pc P55L.LW100.Am53_0_7_b3.S37.r1_h P55L.LW100.Am53_0_7_b3.S37.r1_rR P55L.LW100.Am53_0_7_b3.S37.r1_rI P55L.LW100.Am53_0_7_b3.S37.r1_nw.1 :=
  EKPS.Link.tubeKillK_of (T := r26_T) r26_rec rfl r26_agr EKPK.WX100.B0001.c26

def r27_T : RecD := ⟨P55L.LW100.Am53_0_7_b3.S37.r2_pc, P55L.LW100.Am53_0_7_b3.S37.r2_h, P55L.LW100.Am53_0_7_b3.S37.r2_rR, P55L.LW100.Am53_0_7_b3.S37.r2_rI, EKPK.WX100.B0001.r27.wd, EKPK.WX100.B0001.r27.cen⟩
theorem r27_rec : recOK K9 K6 ts6 P55L.LW100.Am53_0_7_b3.S37.r2_nw.1 r27_T = true := by decide +kernel
theorem r27_agr : EKPS.Link.agr r27_T EKPK.WX100.B0001.r27 = true := by decide +kernel
theorem r27_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW100.Am53_0_7_b3.S37.r2_pc P55L.LW100.Am53_0_7_b3.S37.r2_h P55L.LW100.Am53_0_7_b3.S37.r2_rR P55L.LW100.Am53_0_7_b3.S37.r2_rI P55L.LW100.Am53_0_7_b3.S37.r2_nw.1 :=
  EKPS.Link.tubeKillK_of (T := r27_T) r27_rec rfl r27_agr EKPK.WX100.B0001.c27

def r28_T : RecD := ⟨P55L.LW100.Am53_0_7_b3.S37.r3_pc, P55L.LW100.Am53_0_7_b3.S37.r3_h, P55L.LW100.Am53_0_7_b3.S37.r3_rR, P55L.LW100.Am53_0_7_b3.S37.r3_rI, EKPK.WX100.B0001.r28.wd, EKPK.WX100.B0001.r28.cen⟩
theorem r28_rec : recOK K9 K6 ts6 P55L.LW100.Am53_0_7_b3.S37.r3_nw.1 r28_T = true := by decide +kernel
theorem r28_agr : EKPS.Link.agr r28_T EKPK.WX100.B0001.r28 = true := by decide +kernel
theorem r28_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW100.Am53_0_7_b3.S37.r3_pc P55L.LW100.Am53_0_7_b3.S37.r3_h P55L.LW100.Am53_0_7_b3.S37.r3_rR P55L.LW100.Am53_0_7_b3.S37.r3_rI P55L.LW100.Am53_0_7_b3.S37.r3_nw.1 :=
  EKPS.Link.tubeKillK_of (T := r28_T) r28_rec rfl r28_agr EKPK.WX100.B0001.c28

def r29_T : RecD := ⟨P55L.LW100.Am53_0_7_b3.S40.r0_pc, P55L.LW100.Am53_0_7_b3.S40.r0_h, P55L.LW100.Am53_0_7_b3.S40.r0_rR, P55L.LW100.Am53_0_7_b3.S40.r0_rI, EKPK.WX100.B0001.r29.wd, EKPK.WX100.B0001.r29.cen⟩
theorem r29_rec : recOK K9 K6 ts6 P55L.LW100.Am53_0_7_b3.S40.r0_nw.1 r29_T = true := by decide +kernel
theorem r29_agr : EKPS.Link.agr r29_T EKPK.WX100.B0001.r29 = true := by decide +kernel
theorem r29_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW100.Am53_0_7_b3.S40.r0_pc P55L.LW100.Am53_0_7_b3.S40.r0_h P55L.LW100.Am53_0_7_b3.S40.r0_rR P55L.LW100.Am53_0_7_b3.S40.r0_rI P55L.LW100.Am53_0_7_b3.S40.r0_nw.1 :=
  EKPS.Link.tubeKillK_of (T := r29_T) r29_rec rfl r29_agr EKPK.WX100.B0001.c29

def r30_T : RecD := ⟨P55L.LW100.Am53_0_7_b3.S40.r1_pc, P55L.LW100.Am53_0_7_b3.S40.r1_h, P55L.LW100.Am53_0_7_b3.S40.r1_rR, P55L.LW100.Am53_0_7_b3.S40.r1_rI, EKPK.WX100.B0001.r30.wd, EKPK.WX100.B0001.r30.cen⟩
theorem r30_rec : recOK K9 K6 ts6 P55L.LW100.Am53_0_7_b3.S40.r1_nw.1 r30_T = true := by decide +kernel
theorem r30_agr : EKPS.Link.agr r30_T EKPK.WX100.B0001.r30 = true := by decide +kernel
theorem r30_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW100.Am53_0_7_b3.S40.r1_pc P55L.LW100.Am53_0_7_b3.S40.r1_h P55L.LW100.Am53_0_7_b3.S40.r1_rR P55L.LW100.Am53_0_7_b3.S40.r1_rI P55L.LW100.Am53_0_7_b3.S40.r1_nw.1 :=
  EKPS.Link.tubeKillK_of (T := r30_T) r30_rec rfl r30_agr EKPK.WX100.B0001.c30

def r31_T : RecD := ⟨P55L.LW100.Am53_0_7_b3.S40.r2_pc, P55L.LW100.Am53_0_7_b3.S40.r2_h, P55L.LW100.Am53_0_7_b3.S40.r2_rR, P55L.LW100.Am53_0_7_b3.S40.r2_rI, EKPK.WX100.B0001.r31.wd, EKPK.WX100.B0001.r31.cen⟩
theorem r31_rec : recOK K9 K6 ts6 P55L.LW100.Am53_0_7_b3.S40.r2_nw.1 r31_T = true := by decide +kernel
theorem r31_agr : EKPS.Link.agr r31_T EKPK.WX100.B0001.r31 = true := by decide +kernel
theorem r31_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW100.Am53_0_7_b3.S40.r2_pc P55L.LW100.Am53_0_7_b3.S40.r2_h P55L.LW100.Am53_0_7_b3.S40.r2_rR P55L.LW100.Am53_0_7_b3.S40.r2_rI P55L.LW100.Am53_0_7_b3.S40.r2_nw.1 :=
  EKPS.Link.tubeKillK_of (T := r31_T) r31_rec rfl r31_agr EKPK.WX100.B0001.c31

def r32_T : RecD := ⟨P55L.LW100.Am53_0_7_b3.S40.r3_pc, P55L.LW100.Am53_0_7_b3.S40.r3_h, P55L.LW100.Am53_0_7_b3.S40.r3_rR, P55L.LW100.Am53_0_7_b3.S40.r3_rI, EKPK.WX100.B0001.r32.wd, EKPK.WX100.B0001.r32.cen⟩
theorem r32_rec : recOK K9 K6 ts6 P55L.LW100.Am53_0_7_b3.S40.r3_nw.1 r32_T = true := by decide +kernel
theorem r32_agr : EKPS.Link.agr r32_T EKPK.WX100.B0001.r32 = true := by decide +kernel
theorem r32_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW100.Am53_0_7_b3.S40.r3_pc P55L.LW100.Am53_0_7_b3.S40.r3_h P55L.LW100.Am53_0_7_b3.S40.r3_rR P55L.LW100.Am53_0_7_b3.S40.r3_rI P55L.LW100.Am53_0_7_b3.S40.r3_nw.1 :=
  EKPS.Link.tubeKillK_of (T := r32_T) r32_rec rfl r32_agr EKPK.WX100.B0001.c32

def r33_T : RecD := ⟨P55L.LW100.Am54_0_7_b3.S16.r0_pc, P55L.LW100.Am54_0_7_b3.S16.r0_h, P55L.LW100.Am54_0_7_b3.S16.r0_rR, P55L.LW100.Am54_0_7_b3.S16.r0_rI, EKPK.WX100.B0001.r33.wd, EKPK.WX100.B0001.r33.cen⟩
theorem r33_rec : recOK K9 K6 ts6 P55L.LW100.Am54_0_7_b3.S16.r0_nw.1 r33_T = true := by decide +kernel
theorem r33_agr : EKPS.Link.agr r33_T EKPK.WX100.B0001.r33 = true := by decide +kernel
theorem r33_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW100.Am54_0_7_b3.S16.r0_pc P55L.LW100.Am54_0_7_b3.S16.r0_h P55L.LW100.Am54_0_7_b3.S16.r0_rR P55L.LW100.Am54_0_7_b3.S16.r0_rI P55L.LW100.Am54_0_7_b3.S16.r0_nw.1 :=
  EKPS.Link.tubeKillK_of (T := r33_T) r33_rec rfl r33_agr EKPK.WX100.B0001.c33

def r34_T : RecD := ⟨P55L.LW100.Am54_0_7_b3.S16.r3_pc, P55L.LW100.Am54_0_7_b3.S16.r3_h, P55L.LW100.Am54_0_7_b3.S16.r3_rR, P55L.LW100.Am54_0_7_b3.S16.r3_rI, EKPK.WX100.B0001.r34.wd, EKPK.WX100.B0001.r34.cen⟩
theorem r34_rec : recOK K9 K6 ts6 P55L.LW100.Am54_0_7_b3.S16.r3_nw.1 r34_T = true := by decide +kernel
theorem r34_agr : EKPS.Link.agr r34_T EKPK.WX100.B0001.r34 = true := by decide +kernel
theorem r34_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW100.Am54_0_7_b3.S16.r3_pc P55L.LW100.Am54_0_7_b3.S16.r3_h P55L.LW100.Am54_0_7_b3.S16.r3_rR P55L.LW100.Am54_0_7_b3.S16.r3_rI P55L.LW100.Am54_0_7_b3.S16.r3_nw.1 :=
  EKPS.Link.tubeKillK_of (T := r34_T) r34_rec rfl r34_agr EKPK.WX100.B0001.c34

def r35_T : RecD := ⟨P55L.LW100.Am54_0_7_b3.S19.r0_pc, P55L.LW100.Am54_0_7_b3.S19.r0_h, P55L.LW100.Am54_0_7_b3.S19.r0_rR, P55L.LW100.Am54_0_7_b3.S19.r0_rI, EKPK.WX100.B0001.r35.wd, EKPK.WX100.B0001.r35.cen⟩
theorem r35_rec : recOK K9 K6 ts6 P55L.LW100.Am54_0_7_b3.S19.r0_nw.1 r35_T = true := by decide +kernel
theorem r35_agr : EKPS.Link.agr r35_T EKPK.WX100.B0001.r35 = true := by decide +kernel
theorem r35_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW100.Am54_0_7_b3.S19.r0_pc P55L.LW100.Am54_0_7_b3.S19.r0_h P55L.LW100.Am54_0_7_b3.S19.r0_rR P55L.LW100.Am54_0_7_b3.S19.r0_rI P55L.LW100.Am54_0_7_b3.S19.r0_nw.1 :=
  EKPS.Link.tubeKillK_of (T := r35_T) r35_rec rfl r35_agr EKPK.WX100.B0001.c35

def r36_T : RecD := ⟨P55L.LW100.Am54_0_7_b3.S19.r3_pc, P55L.LW100.Am54_0_7_b3.S19.r3_h, P55L.LW100.Am54_0_7_b3.S19.r3_rR, P55L.LW100.Am54_0_7_b3.S19.r3_rI, EKPK.WX100.B0001.r36.wd, EKPK.WX100.B0001.r36.cen⟩
theorem r36_rec : recOK K9 K6 ts6 P55L.LW100.Am54_0_7_b3.S19.r3_nw.1 r36_T = true := by decide +kernel
theorem r36_agr : EKPS.Link.agr r36_T EKPK.WX100.B0001.r36 = true := by decide +kernel
theorem r36_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW100.Am54_0_7_b3.S19.r3_pc P55L.LW100.Am54_0_7_b3.S19.r3_h P55L.LW100.Am54_0_7_b3.S19.r3_rR P55L.LW100.Am54_0_7_b3.S19.r3_rI P55L.LW100.Am54_0_7_b3.S19.r3_nw.1 :=
  EKPS.Link.tubeKillK_of (T := r36_T) r36_rec rfl r36_agr EKPK.WX100.B0001.c36

def r37_T : RecD := ⟨P55L.LW100.Am54_0_7_b3.S27.r0_pc, P55L.LW100.Am54_0_7_b3.S27.r0_h, P55L.LW100.Am54_0_7_b3.S27.r0_rR, P55L.LW100.Am54_0_7_b3.S27.r0_rI, EKPK.WX100.B0001.r37.wd, EKPK.WX100.B0001.r37.cen⟩
theorem r37_rec : recOK K9 K6 ts6 P55L.LW100.Am54_0_7_b3.S27.r0_nw.1 r37_T = true := by decide +kernel
theorem r37_agr : EKPS.Link.agr r37_T EKPK.WX100.B0001.r37 = true := by decide +kernel
theorem r37_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW100.Am54_0_7_b3.S27.r0_pc P55L.LW100.Am54_0_7_b3.S27.r0_h P55L.LW100.Am54_0_7_b3.S27.r0_rR P55L.LW100.Am54_0_7_b3.S27.r0_rI P55L.LW100.Am54_0_7_b3.S27.r0_nw.1 :=
  EKPS.Link.tubeKillK_of (T := r37_T) r37_rec rfl r37_agr EKPK.WX100.B0001.c37

def r38_T : RecD := ⟨P55L.LW100.Am54_0_7_b3.S27.r3_pc, P55L.LW100.Am54_0_7_b3.S27.r3_h, P55L.LW100.Am54_0_7_b3.S27.r3_rR, P55L.LW100.Am54_0_7_b3.S27.r3_rI, EKPK.WX100.B0001.r38.wd, EKPK.WX100.B0001.r38.cen⟩
theorem r38_rec : recOK K9 K6 ts6 P55L.LW100.Am54_0_7_b3.S27.r3_nw.1 r38_T = true := by decide +kernel
theorem r38_agr : EKPS.Link.agr r38_T EKPK.WX100.B0001.r38 = true := by decide +kernel
theorem r38_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW100.Am54_0_7_b3.S27.r3_pc P55L.LW100.Am54_0_7_b3.S27.r3_h P55L.LW100.Am54_0_7_b3.S27.r3_rR P55L.LW100.Am54_0_7_b3.S27.r3_rI P55L.LW100.Am54_0_7_b3.S27.r3_nw.1 :=
  EKPS.Link.tubeKillK_of (T := r38_T) r38_rec rfl r38_agr EKPK.WX100.B0001.c38

def r39_T : RecD := ⟨P55L.LW100.Am54_0_7_b3.S28.r0_pc, P55L.LW100.Am54_0_7_b3.S28.r0_h, P55L.LW100.Am54_0_7_b3.S28.r0_rR, P55L.LW100.Am54_0_7_b3.S28.r0_rI, EKPK.WX100.B0001.r39.wd, EKPK.WX100.B0001.r39.cen⟩
theorem r39_rec : recOK K9 K6 ts6 P55L.LW100.Am54_0_7_b3.S28.r0_nw.1 r39_T = true := by decide +kernel
theorem r39_agr : EKPS.Link.agr r39_T EKPK.WX100.B0001.r39 = true := by decide +kernel
theorem r39_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW100.Am54_0_7_b3.S28.r0_pc P55L.LW100.Am54_0_7_b3.S28.r0_h P55L.LW100.Am54_0_7_b3.S28.r0_rR P55L.LW100.Am54_0_7_b3.S28.r0_rI P55L.LW100.Am54_0_7_b3.S28.r0_nw.1 :=
  EKPS.Link.tubeKillK_of (T := r39_T) r39_rec rfl r39_agr EKPK.WX100.B0001.c39

def r40_T : RecD := ⟨P55L.LW100.Am54_0_7_b3.S28.r3_pc, P55L.LW100.Am54_0_7_b3.S28.r3_h, P55L.LW100.Am54_0_7_b3.S28.r3_rR, P55L.LW100.Am54_0_7_b3.S28.r3_rI, EKPK.WX100.B0001.r40.wd, EKPK.WX100.B0001.r40.cen⟩
theorem r40_rec : recOK K9 K6 ts6 P55L.LW100.Am54_0_7_b3.S28.r3_nw.1 r40_T = true := by decide +kernel
theorem r40_agr : EKPS.Link.agr r40_T EKPK.WX100.B0001.r40 = true := by decide +kernel
theorem r40_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW100.Am54_0_7_b3.S28.r3_pc P55L.LW100.Am54_0_7_b3.S28.r3_h P55L.LW100.Am54_0_7_b3.S28.r3_rR P55L.LW100.Am54_0_7_b3.S28.r3_rI P55L.LW100.Am54_0_7_b3.S28.r3_nw.1 :=
  EKPS.Link.tubeKillK_of (T := r40_T) r40_rec rfl r40_agr EKPK.WX100.B0001.c40

end

end EKPL.WX100.L0000

#print axioms EKPL.WX100.L0000.r1_killK
#print axioms EKPL.WX100.L0000.r2_killK
#print axioms EKPL.WX100.L0000.r3_killK
#print axioms EKPL.WX100.L0000.r4_killK
#print axioms EKPL.WX100.L0000.r5_killK
#print axioms EKPL.WX100.L0000.r6_killK
#print axioms EKPL.WX100.L0000.r7_killK
#print axioms EKPL.WX100.L0000.r8_killK
#print axioms EKPL.WX100.L0000.r9_killK
#print axioms EKPL.WX100.L0000.r10_killK
#print axioms EKPL.WX100.L0000.r11_killK
#print axioms EKPL.WX100.L0000.r12_killK
#print axioms EKPL.WX100.L0000.r13_killK
#print axioms EKPL.WX100.L0000.r14_killK
#print axioms EKPL.WX100.L0000.r15_killK
#print axioms EKPL.WX100.L0000.r16_killK
#print axioms EKPL.WX100.L0000.r17_killK
#print axioms EKPL.WX100.L0000.r18_killK
#print axioms EKPL.WX100.L0000.r19_killK
#print axioms EKPL.WX100.L0000.r20_killK
#print axioms EKPL.WX100.L0000.r21_killK
#print axioms EKPL.WX100.L0000.r22_killK
#print axioms EKPL.WX100.L0000.r23_killK
#print axioms EKPL.WX100.L0000.r24_killK
#print axioms EKPL.WX100.L0000.r25_killK
#print axioms EKPL.WX100.L0000.r26_killK
#print axioms EKPL.WX100.L0000.r27_killK
#print axioms EKPL.WX100.L0000.r28_killK
#print axioms EKPL.WX100.L0000.r29_killK
#print axioms EKPL.WX100.L0000.r30_killK
#print axioms EKPL.WX100.L0000.r31_killK
#print axioms EKPL.WX100.L0000.r32_killK
#print axioms EKPL.WX100.L0000.r33_killK
#print axioms EKPL.WX100.L0000.r34_killK
#print axioms EKPL.WX100.L0000.r35_killK
#print axioms EKPL.WX100.L0000.r36_killK
#print axioms EKPL.WX100.L0000.r37_killK
#print axioms EKPL.WX100.L0000.r38_killK
#print axioms EKPL.WX100.L0000.r39_killK
#print axioms EKPL.WX100.L0000.r40_killK
