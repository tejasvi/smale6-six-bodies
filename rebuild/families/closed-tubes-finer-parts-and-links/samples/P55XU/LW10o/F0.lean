import P55L.LW10.Am11_0_25_b0.S44
import P55L.LW10.Am11_0_25_b0.S44_1
import P55L.LW10.Am11_0_25_b0.S48
import P55L.LW10.Am11_0_25_b0.S48_1
import P55L.LW10.Am12_0_25_b0.S106
import P55L.LW10.Am12_0_25_b0.S107
import P55L.LW10.Am12_0_25_b0.S110
import P55L.LW10.Am12_0_25_b0.S111
import P55L.LW10.Am12_1_25_b0.S22
import P55L.LW10.Am12_1_25_b0.S22_1
import P55QT.LW10o.K0
import P55QT.LW10o.K100
import P55QT.LW10o.K104
import P55QT.LW10o.K108
import P55QT.LW10o.K112
import P55QT.LW10o.K116
import P55QT.LW10o.K12
import P55QT.LW10o.K20
import P55QT.LW10o.K28
import P55QT.LW10o.K36
import P55QT.LW10o.K40
import P55QT.LW10o.K44
import P55QT.LW10o.K48
import P55QT.LW10o.K52
import P55QT.LW10o.K58
import P55QT.LW10o.K62
import P55QT.LW10o.K66
import P55QT.LW10o.K72
import P55QT.LW10o.K8
import P55QT.LW10o.K80
import P55QT.LW10o.K86
import Q12R.PartV1
import Q12R.SoundV1
import Q12R.PartL
import Q12R.TB.xyz

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! written by emit_linkparts_v3.py (ziLink1b): curve I, LW10o: big tubes of t11b2b are dead by the finer tubes inside (no gauge end over either lift of any zero, every outer mass) -/

namespace P55XU.LW10o.F0

noncomputable section

open MixTM5 MixTMKitsW192 P55E Q12R

theorem r0_rec : recOK K9 K6 ts6 P55L.LW10.Am11_0_25_b0.S44.r0_nw.1 P55QT.LW10o.K0.r0_T = true := by decide +kernel
theorem r0_killZ : TubeKillZ K9 K6 (.D1 false) progD1m outD1m P55L.LW10.Am11_0_25_b0.S44.r0_pc P55L.LW10.Am11_0_25_b0.S44.r0_h P55L.LW10.Am11_0_25_b0.S44.r0_rR P55L.LW10.Am11_0_25_b0.S44.r0_rI P55L.LW10.Am11_0_25_b0.S44.r0_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K0.r0_T) r0_rec P55QT.LW10o.K0.r0_tb)

theorem r1_rec : recOK K9 K6 ts6 P55L.LW10.Am11_0_25_b0.S44.r1_nw.1 P55QT.LW10o.K0.r1_T = true := by decide +kernel
theorem r1_killZ : TubeKillZ K9 K6 (.D1 false) progD1m outD1m P55L.LW10.Am11_0_25_b0.S44.r1_pc P55L.LW10.Am11_0_25_b0.S44.r1_h P55L.LW10.Am11_0_25_b0.S44.r1_rR P55L.LW10.Am11_0_25_b0.S44.r1_rI P55L.LW10.Am11_0_25_b0.S44.r1_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K0.r1_T) r1_rec P55QT.LW10o.K0.r1_tb)

theorem r2_rec : recOK K9 K6 ts6 P55L.LW10.Am11_0_25_b0.S44.r2_nw.1 P55QT.LW10o.K0.r2_T = true := by decide +kernel
theorem r2_killZ : TubeKillZ K9 K6 (.D1 false) progD1m outD1m P55L.LW10.Am11_0_25_b0.S44.r2_pc P55L.LW10.Am11_0_25_b0.S44.r2_h P55L.LW10.Am11_0_25_b0.S44.r2_rR P55L.LW10.Am11_0_25_b0.S44.r2_rI P55L.LW10.Am11_0_25_b0.S44.r2_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K0.r2_T) r2_rec P55QT.LW10o.K0.r2_tb)

theorem r3_rec : recOK K9 K6 ts6 P55L.LW10.Am11_0_25_b0.S44.r3_nw.1 P55QT.LW10o.K0.r3_T = true := by decide +kernel
theorem r3_killZ : TubeKillZ K9 K6 (.D1 false) progD1m outD1m P55L.LW10.Am11_0_25_b0.S44.r3_pc P55L.LW10.Am11_0_25_b0.S44.r3_h P55L.LW10.Am11_0_25_b0.S44.r3_rR P55L.LW10.Am11_0_25_b0.S44.r3_rI P55L.LW10.Am11_0_25_b0.S44.r3_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K0.r3_T) r3_rec P55QT.LW10o.K0.r3_tb)

theorem r5_rec : recOK K9 K6 ts6 P55L.LW10.Am11_0_25_b0.S44.r5_nw.1 P55QT.LW10o.K8.r8_T = true := by decide +kernel
theorem r5_killZ : TubeKillZ K9 K6 (.D1 false) progD1m outD1m P55L.LW10.Am11_0_25_b0.S44.r5_pc P55L.LW10.Am11_0_25_b0.S44.r5_h P55L.LW10.Am11_0_25_b0.S44.r5_rR P55L.LW10.Am11_0_25_b0.S44.r5_rI P55L.LW10.Am11_0_25_b0.S44.r5_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K8.r8_T) r5_rec P55QT.LW10o.K8.r8_tb)

theorem r6_rec : recOK K9 K6 ts6 P55L.LW10.Am11_0_25_b0.S44.r6_nw.1 P55QT.LW10o.K8.r9_T = true := by decide +kernel
theorem r6_killZ : TubeKillZ K9 K6 (.D1 false) progD1m outD1m P55L.LW10.Am11_0_25_b0.S44.r6_pc P55L.LW10.Am11_0_25_b0.S44.r6_h P55L.LW10.Am11_0_25_b0.S44.r6_rR P55L.LW10.Am11_0_25_b0.S44.r6_rI P55L.LW10.Am11_0_25_b0.S44.r6_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K8.r9_T) r6_rec P55QT.LW10o.K8.r9_tb)

theorem r7_rec : recOK K9 K6 ts6 P55L.LW10.Am11_0_25_b0.S44.r7_nw.1 P55QT.LW10o.K8.r10_T = true := by decide +kernel
theorem r7_killZ : TubeKillZ K9 K6 (.D1 false) progD1m outD1m P55L.LW10.Am11_0_25_b0.S44.r7_pc P55L.LW10.Am11_0_25_b0.S44.r7_h P55L.LW10.Am11_0_25_b0.S44.r7_rR P55L.LW10.Am11_0_25_b0.S44.r7_rI P55L.LW10.Am11_0_25_b0.S44.r7_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K8.r10_T) r7_rec P55QT.LW10o.K8.r10_tb)

theorem r8_rec : recOK K9 K6 ts6 P55L.LW10.Am11_0_25_b0.S44.r8_nw.1 P55QT.LW10o.K8.r11_T = true := by decide +kernel
theorem r8_killZ : TubeKillZ K9 K6 (.D1 false) progD1m outD1m P55L.LW10.Am11_0_25_b0.S44.r8_pc P55L.LW10.Am11_0_25_b0.S44.r8_h P55L.LW10.Am11_0_25_b0.S44.r8_rR P55L.LW10.Am11_0_25_b0.S44.r8_rI P55L.LW10.Am11_0_25_b0.S44.r8_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K8.r11_T) r8_rec P55QT.LW10o.K8.r11_tb)

theorem r9_rec : recOK K9 K6 ts6 P55L.LW10.Am11_0_25_b0.S44.r9_nw.1 P55QT.LW10o.K12.r12_T = true := by decide +kernel
theorem r9_killZ : TubeKillZ K9 K6 (.D1 false) progD1m outD1m P55L.LW10.Am11_0_25_b0.S44.r9_pc P55L.LW10.Am11_0_25_b0.S44.r9_h P55L.LW10.Am11_0_25_b0.S44.r9_rR P55L.LW10.Am11_0_25_b0.S44.r9_rI P55L.LW10.Am11_0_25_b0.S44.r9_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K12.r12_T) r9_rec P55QT.LW10o.K12.r12_tb)

theorem r10_rec : recOK K9 K6 ts6 P55L.LW10.Am11_0_25_b0.S44.r10_nw.1 P55QT.LW10o.K12.r13_T = true := by decide +kernel
theorem r10_killZ : TubeKillZ K9 K6 (.D1 false) progD1m outD1m P55L.LW10.Am11_0_25_b0.S44.r10_pc P55L.LW10.Am11_0_25_b0.S44.r10_h P55L.LW10.Am11_0_25_b0.S44.r10_rR P55L.LW10.Am11_0_25_b0.S44.r10_rI P55L.LW10.Am11_0_25_b0.S44.r10_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K12.r13_T) r10_rec P55QT.LW10o.K12.r13_tb)

theorem r13_rec : recOK K9 K6 ts6 P55L.LW10.Am11_0_25_b0.S44_1.r13_nw.1 P55QT.LW10o.K20.r22_T = true := by decide +kernel
theorem r13_killZ : TubeKillZ K9 K6 (.D1 false) progD1m outD1m P55L.LW10.Am11_0_25_b0.S44_1.r13_pc P55L.LW10.Am11_0_25_b0.S44_1.r13_h P55L.LW10.Am11_0_25_b0.S44_1.r13_rR P55L.LW10.Am11_0_25_b0.S44_1.r13_rI P55L.LW10.Am11_0_25_b0.S44_1.r13_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K20.r22_T) r13_rec P55QT.LW10o.K20.r22_tb)

theorem r14_rec : recOK K9 K6 ts6 P55L.LW10.Am11_0_25_b0.S44_1.r14_nw.1 P55QT.LW10o.K20.r23_T = true := by decide +kernel
theorem r14_killZ : TubeKillZ K9 K6 (.D1 false) progD1m outD1m P55L.LW10.Am11_0_25_b0.S44_1.r14_pc P55L.LW10.Am11_0_25_b0.S44_1.r14_h P55L.LW10.Am11_0_25_b0.S44_1.r14_rR P55L.LW10.Am11_0_25_b0.S44_1.r14_rI P55L.LW10.Am11_0_25_b0.S44_1.r14_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K20.r23_T) r14_rec P55QT.LW10o.K20.r23_tb)

theorem r16_rec : recOK K9 K6 ts6 P55L.LW10.Am11_0_25_b0.S48.r0_nw.1 P55QT.LW10o.K28.r28_T = true := by decide +kernel
theorem r16_killZ : TubeKillZ K9 K6 (.D2 true) progD2p outD2p P55L.LW10.Am11_0_25_b0.S48.r0_pc P55L.LW10.Am11_0_25_b0.S48.r0_h P55L.LW10.Am11_0_25_b0.S48.r0_rR P55L.LW10.Am11_0_25_b0.S48.r0_rI P55L.LW10.Am11_0_25_b0.S48.r0_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K28.r28_T) r16_rec P55QT.LW10o.K28.r28_tb)

theorem r17_rec : recOK K9 K6 ts6 P55L.LW10.Am11_0_25_b0.S48.r1_nw.1 P55QT.LW10o.K28.r29_T = true := by decide +kernel
theorem r17_killZ : TubeKillZ K9 K6 (.D2 true) progD2p outD2p P55L.LW10.Am11_0_25_b0.S48.r1_pc P55L.LW10.Am11_0_25_b0.S48.r1_h P55L.LW10.Am11_0_25_b0.S48.r1_rR P55L.LW10.Am11_0_25_b0.S48.r1_rI P55L.LW10.Am11_0_25_b0.S48.r1_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K28.r29_T) r17_rec P55QT.LW10o.K28.r29_tb)

theorem r18_rec : recOK K9 K6 ts6 P55L.LW10.Am11_0_25_b0.S48.r2_nw.1 P55QT.LW10o.K28.r30_T = true := by decide +kernel
theorem r18_killZ : TubeKillZ K9 K6 (.D2 true) progD2p outD2p P55L.LW10.Am11_0_25_b0.S48.r2_pc P55L.LW10.Am11_0_25_b0.S48.r2_h P55L.LW10.Am11_0_25_b0.S48.r2_rR P55L.LW10.Am11_0_25_b0.S48.r2_rI P55L.LW10.Am11_0_25_b0.S48.r2_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K28.r30_T) r18_rec P55QT.LW10o.K28.r30_tb)

theorem r19_rec : recOK K9 K6 ts6 P55L.LW10.Am11_0_25_b0.S48.r3_nw.1 P55QT.LW10o.K28.r31_T = true := by decide +kernel
theorem r19_killZ : TubeKillZ K9 K6 (.D2 true) progD2p outD2p P55L.LW10.Am11_0_25_b0.S48.r3_pc P55L.LW10.Am11_0_25_b0.S48.r3_h P55L.LW10.Am11_0_25_b0.S48.r3_rR P55L.LW10.Am11_0_25_b0.S48.r3_rI P55L.LW10.Am11_0_25_b0.S48.r3_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K28.r31_T) r19_rec P55QT.LW10o.K28.r31_tb)

theorem r21_rec : recOK K9 K6 ts6 P55L.LW10.Am11_0_25_b0.S48.r5_nw.1 P55QT.LW10o.K36.r36_T = true := by decide +kernel
theorem r21_killZ : TubeKillZ K9 K6 (.D2 true) progD2p outD2p P55L.LW10.Am11_0_25_b0.S48.r5_pc P55L.LW10.Am11_0_25_b0.S48.r5_h P55L.LW10.Am11_0_25_b0.S48.r5_rR P55L.LW10.Am11_0_25_b0.S48.r5_rI P55L.LW10.Am11_0_25_b0.S48.r5_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K36.r36_T) r21_rec P55QT.LW10o.K36.r36_tb)

theorem r22_rec : recOK K9 K6 ts6 P55L.LW10.Am11_0_25_b0.S48.r6_nw.1 P55QT.LW10o.K36.r37_T = true := by decide +kernel
theorem r22_killZ : TubeKillZ K9 K6 (.D2 true) progD2p outD2p P55L.LW10.Am11_0_25_b0.S48.r6_pc P55L.LW10.Am11_0_25_b0.S48.r6_h P55L.LW10.Am11_0_25_b0.S48.r6_rR P55L.LW10.Am11_0_25_b0.S48.r6_rI P55L.LW10.Am11_0_25_b0.S48.r6_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K36.r37_T) r22_rec P55QT.LW10o.K36.r37_tb)

theorem r23_rec : recOK K9 K6 ts6 P55L.LW10.Am11_0_25_b0.S48.r7_nw.1 P55QT.LW10o.K36.r38_T = true := by decide +kernel
theorem r23_killZ : TubeKillZ K9 K6 (.D2 true) progD2p outD2p P55L.LW10.Am11_0_25_b0.S48.r7_pc P55L.LW10.Am11_0_25_b0.S48.r7_h P55L.LW10.Am11_0_25_b0.S48.r7_rR P55L.LW10.Am11_0_25_b0.S48.r7_rI P55L.LW10.Am11_0_25_b0.S48.r7_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K36.r38_T) r23_rec P55QT.LW10o.K36.r38_tb)

theorem r24_rec : recOK K9 K6 ts6 P55L.LW10.Am11_0_25_b0.S48.r8_nw.1 P55QT.LW10o.K36.r39_T = true := by decide +kernel
theorem r24_killZ : TubeKillZ K9 K6 (.D2 true) progD2p outD2p P55L.LW10.Am11_0_25_b0.S48.r8_pc P55L.LW10.Am11_0_25_b0.S48.r8_h P55L.LW10.Am11_0_25_b0.S48.r8_rR P55L.LW10.Am11_0_25_b0.S48.r8_rI P55L.LW10.Am11_0_25_b0.S48.r8_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K36.r39_T) r24_rec P55QT.LW10o.K36.r39_tb)

theorem r25_rec : recOK K9 K6 ts6 P55L.LW10.Am11_0_25_b0.S48.r9_nw.1 P55QT.LW10o.K40.r40_T = true := by decide +kernel
theorem r25_killZ : TubeKillZ K9 K6 (.D2 true) progD2p outD2p P55L.LW10.Am11_0_25_b0.S48.r9_pc P55L.LW10.Am11_0_25_b0.S48.r9_h P55L.LW10.Am11_0_25_b0.S48.r9_rR P55L.LW10.Am11_0_25_b0.S48.r9_rI P55L.LW10.Am11_0_25_b0.S48.r9_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K40.r40_T) r25_rec P55QT.LW10o.K40.r40_tb)

theorem r26_rec : recOK K9 K6 ts6 P55L.LW10.Am11_0_25_b0.S48.r10_nw.1 P55QT.LW10o.K40.r41_T = true := by decide +kernel
theorem r26_killZ : TubeKillZ K9 K6 (.D2 true) progD2p outD2p P55L.LW10.Am11_0_25_b0.S48.r10_pc P55L.LW10.Am11_0_25_b0.S48.r10_h P55L.LW10.Am11_0_25_b0.S48.r10_rR P55L.LW10.Am11_0_25_b0.S48.r10_rI P55L.LW10.Am11_0_25_b0.S48.r10_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K40.r41_T) r26_rec P55QT.LW10o.K40.r41_tb)

theorem r27_rec : recOK K9 K6 ts6 P55L.LW10.Am11_0_25_b0.S48.r11_nw.1 P55QT.LW10o.K40.r42_T = true := by decide +kernel
theorem r27_killZ : TubeKillZ K9 K6 (.D2 true) progD2p outD2p P55L.LW10.Am11_0_25_b0.S48.r11_pc P55L.LW10.Am11_0_25_b0.S48.r11_h P55L.LW10.Am11_0_25_b0.S48.r11_rR P55L.LW10.Am11_0_25_b0.S48.r11_rI P55L.LW10.Am11_0_25_b0.S48.r11_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K40.r42_T) r27_rec P55QT.LW10o.K40.r42_tb)

theorem r28_rec : recOK K9 K6 ts6 P55L.LW10.Am11_0_25_b0.S48_1.r12_nw.1 P55QT.LW10o.K40.r43_T = true := by decide +kernel
theorem r28_killZ : TubeKillZ K9 K6 (.D2 true) progD2p outD2p P55L.LW10.Am11_0_25_b0.S48_1.r12_pc P55L.LW10.Am11_0_25_b0.S48_1.r12_h P55L.LW10.Am11_0_25_b0.S48_1.r12_rR P55L.LW10.Am11_0_25_b0.S48_1.r12_rI P55L.LW10.Am11_0_25_b0.S48_1.r12_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K40.r43_T) r28_rec P55QT.LW10o.K40.r43_tb)

theorem r29_rec : recOK K9 K6 ts6 P55L.LW10.Am11_0_25_b0.S48_1.r13_nw.1 P55QT.LW10o.K44.r44_T = true := by decide +kernel
theorem r29_killZ : TubeKillZ K9 K6 (.D2 true) progD2p outD2p P55L.LW10.Am11_0_25_b0.S48_1.r13_pc P55L.LW10.Am11_0_25_b0.S48_1.r13_h P55L.LW10.Am11_0_25_b0.S48_1.r13_rR P55L.LW10.Am11_0_25_b0.S48_1.r13_rI P55L.LW10.Am11_0_25_b0.S48_1.r13_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K44.r44_T) r29_rec P55QT.LW10o.K44.r44_tb)

theorem r30_rec : recOK K9 K6 ts6 P55L.LW10.Am11_0_25_b0.S48_1.r14_nw.1 P55QT.LW10o.K44.r45_T = true := by decide +kernel
theorem r30_killZ : TubeKillZ K9 K6 (.D2 true) progD2p outD2p P55L.LW10.Am11_0_25_b0.S48_1.r14_pc P55L.LW10.Am11_0_25_b0.S48_1.r14_h P55L.LW10.Am11_0_25_b0.S48_1.r14_rR P55L.LW10.Am11_0_25_b0.S48_1.r14_rI P55L.LW10.Am11_0_25_b0.S48_1.r14_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K44.r45_T) r30_rec P55QT.LW10o.K44.r45_tb)

theorem r31_rec : recOK K9 K6 ts6 P55L.LW10.Am12_0_25_b0.S106.r0_nw.1 P55QT.LW10o.K44.r46_T = true := by decide +kernel
theorem r31_killZ : TubeKillZ K9 K6 .A progA outA P55L.LW10.Am12_0_25_b0.S106.r0_pc P55L.LW10.Am12_0_25_b0.S106.r0_h P55L.LW10.Am12_0_25_b0.S106.r0_rR P55L.LW10.Am12_0_25_b0.S106.r0_rI P55L.LW10.Am12_0_25_b0.S106.r0_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K44.r46_T) r31_rec P55QT.LW10o.K44.r46_tb)

theorem r32_rec : recOK K9 K6 ts6 P55L.LW10.Am12_0_25_b0.S106.r1_nw.1 P55QT.LW10o.K44.r47_T = true := by decide +kernel
theorem r32_killZ : TubeKillZ K9 K6 .A progA outA P55L.LW10.Am12_0_25_b0.S106.r1_pc P55L.LW10.Am12_0_25_b0.S106.r1_h P55L.LW10.Am12_0_25_b0.S106.r1_rR P55L.LW10.Am12_0_25_b0.S106.r1_rI P55L.LW10.Am12_0_25_b0.S106.r1_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K44.r47_T) r32_rec P55QT.LW10o.K44.r47_tb)

theorem r33_rec : recOK K9 K6 ts6 P55L.LW10.Am12_0_25_b0.S106.r2_nw.1 P55QT.LW10o.K48.r48_T = true := by decide +kernel
theorem r33_killZ : TubeKillZ K9 K6 .A progA outA P55L.LW10.Am12_0_25_b0.S106.r2_pc P55L.LW10.Am12_0_25_b0.S106.r2_h P55L.LW10.Am12_0_25_b0.S106.r2_rR P55L.LW10.Am12_0_25_b0.S106.r2_rI P55L.LW10.Am12_0_25_b0.S106.r2_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K48.r48_T) r33_rec P55QT.LW10o.K48.r48_tb)

theorem r35_rec : recOK K9 K6 ts6 P55L.LW10.Am12_0_25_b0.S106.r4_nw.1 P55QT.LW10o.K52.r53_T = true := by decide +kernel
theorem r35_killZ : TubeKillZ K9 K6 .A progA outA P55L.LW10.Am12_0_25_b0.S106.r4_pc P55L.LW10.Am12_0_25_b0.S106.r4_h P55L.LW10.Am12_0_25_b0.S106.r4_rR P55L.LW10.Am12_0_25_b0.S106.r4_rI P55L.LW10.Am12_0_25_b0.S106.r4_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K52.r53_T) r35_rec P55QT.LW10o.K52.r53_tb)

theorem r37_rec : recOK K9 K6 ts6 P55L.LW10.Am12_0_25_b0.S107.r0_nw.1 P55QT.LW10o.K58.r58_T = true := by decide +kernel
theorem r37_killZ : TubeKillZ K9 K6 .A progA outA P55L.LW10.Am12_0_25_b0.S107.r0_pc P55L.LW10.Am12_0_25_b0.S107.r0_h P55L.LW10.Am12_0_25_b0.S107.r0_rR P55L.LW10.Am12_0_25_b0.S107.r0_rI P55L.LW10.Am12_0_25_b0.S107.r0_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K58.r58_T) r37_rec P55QT.LW10o.K58.r58_tb)

theorem r38_rec : recOK K9 K6 ts6 P55L.LW10.Am12_0_25_b0.S107.r1_nw.1 P55QT.LW10o.K58.r59_T = true := by decide +kernel
theorem r38_killZ : TubeKillZ K9 K6 .A progA outA P55L.LW10.Am12_0_25_b0.S107.r1_pc P55L.LW10.Am12_0_25_b0.S107.r1_h P55L.LW10.Am12_0_25_b0.S107.r1_rR P55L.LW10.Am12_0_25_b0.S107.r1_rI P55L.LW10.Am12_0_25_b0.S107.r1_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K58.r59_T) r38_rec P55QT.LW10o.K58.r59_tb)

theorem r39_rec : recOK K9 K6 ts6 P55L.LW10.Am12_0_25_b0.S107.r2_nw.1 P55QT.LW10o.K58.r60_T = true := by decide +kernel
theorem r39_killZ : TubeKillZ K9 K6 .A progA outA P55L.LW10.Am12_0_25_b0.S107.r2_pc P55L.LW10.Am12_0_25_b0.S107.r2_h P55L.LW10.Am12_0_25_b0.S107.r2_rR P55L.LW10.Am12_0_25_b0.S107.r2_rI P55L.LW10.Am12_0_25_b0.S107.r2_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K58.r60_T) r39_rec P55QT.LW10o.K58.r60_tb)

theorem r41_rec : recOK K9 K6 ts6 P55L.LW10.Am12_0_25_b0.S107.r4_nw.1 P55QT.LW10o.K62.r65_T = true := by decide +kernel
theorem r41_killZ : TubeKillZ K9 K6 .A progA outA P55L.LW10.Am12_0_25_b0.S107.r4_pc P55L.LW10.Am12_0_25_b0.S107.r4_h P55L.LW10.Am12_0_25_b0.S107.r4_rR P55L.LW10.Am12_0_25_b0.S107.r4_rI P55L.LW10.Am12_0_25_b0.S107.r4_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K62.r65_T) r41_rec P55QT.LW10o.K62.r65_tb)

theorem r43_rec : recOK K9 K6 ts6 P55L.LW10.Am12_0_25_b0.S110.r0_nw.1 P55QT.LW10o.K66.r70_T = true := by decide +kernel
theorem r43_killZ : TubeKillZ K9 K6 .A progA outA P55L.LW10.Am12_0_25_b0.S110.r0_pc P55L.LW10.Am12_0_25_b0.S110.r0_h P55L.LW10.Am12_0_25_b0.S110.r0_rR P55L.LW10.Am12_0_25_b0.S110.r0_rI P55L.LW10.Am12_0_25_b0.S110.r0_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K66.r70_T) r43_rec P55QT.LW10o.K66.r70_tb)

theorem r44_rec : recOK K9 K6 ts6 P55L.LW10.Am12_0_25_b0.S110.r1_nw.1 P55QT.LW10o.K66.r71_T = true := by decide +kernel
theorem r44_killZ : TubeKillZ K9 K6 .A progA outA P55L.LW10.Am12_0_25_b0.S110.r1_pc P55L.LW10.Am12_0_25_b0.S110.r1_h P55L.LW10.Am12_0_25_b0.S110.r1_rR P55L.LW10.Am12_0_25_b0.S110.r1_rI P55L.LW10.Am12_0_25_b0.S110.r1_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K66.r71_T) r44_rec P55QT.LW10o.K66.r71_tb)

theorem r45_rec : recOK K9 K6 ts6 P55L.LW10.Am12_0_25_b0.S110.r2_nw.1 P55QT.LW10o.K72.r72_T = true := by decide +kernel
theorem r45_killZ : TubeKillZ K9 K6 .A progA outA P55L.LW10.Am12_0_25_b0.S110.r2_pc P55L.LW10.Am12_0_25_b0.S110.r2_h P55L.LW10.Am12_0_25_b0.S110.r2_rR P55L.LW10.Am12_0_25_b0.S110.r2_rI P55L.LW10.Am12_0_25_b0.S110.r2_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K72.r72_T) r45_rec P55QT.LW10o.K72.r72_tb)

theorem r49_rec : recOK K9 K6 ts6 P55L.LW10.Am12_0_25_b0.S111.r0_nw.1 P55QT.LW10o.K80.r85_T = true := by decide +kernel
theorem r49_killZ : TubeKillZ K9 K6 .A progA outA P55L.LW10.Am12_0_25_b0.S111.r0_pc P55L.LW10.Am12_0_25_b0.S111.r0_h P55L.LW10.Am12_0_25_b0.S111.r0_rR P55L.LW10.Am12_0_25_b0.S111.r0_rI P55L.LW10.Am12_0_25_b0.S111.r0_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K80.r85_T) r49_rec P55QT.LW10o.K80.r85_tb)

theorem r50_rec : recOK K9 K6 ts6 P55L.LW10.Am12_0_25_b0.S111.r1_nw.1 P55QT.LW10o.K86.r86_T = true := by decide +kernel
theorem r50_killZ : TubeKillZ K9 K6 .A progA outA P55L.LW10.Am12_0_25_b0.S111.r1_pc P55L.LW10.Am12_0_25_b0.S111.r1_h P55L.LW10.Am12_0_25_b0.S111.r1_rR P55L.LW10.Am12_0_25_b0.S111.r1_rI P55L.LW10.Am12_0_25_b0.S111.r1_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K86.r86_T) r50_rec P55QT.LW10o.K86.r86_tb)

theorem r51_rec : recOK K9 K6 ts6 P55L.LW10.Am12_0_25_b0.S111.r2_nw.1 P55QT.LW10o.K86.r87_T = true := by decide +kernel
theorem r51_killZ : TubeKillZ K9 K6 .A progA outA P55L.LW10.Am12_0_25_b0.S111.r2_pc P55L.LW10.Am12_0_25_b0.S111.r2_h P55L.LW10.Am12_0_25_b0.S111.r2_rR P55L.LW10.Am12_0_25_b0.S111.r2_rI P55L.LW10.Am12_0_25_b0.S111.r2_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K86.r87_T) r51_rec P55QT.LW10o.K86.r87_tb)

theorem r55_rec : recOK K9 K6 ts6 P55L.LW10.Am12_1_25_b0.S22.r0_nw.1 P55QT.LW10o.K100.r100_T = true := by decide +kernel
theorem r55_killZ : TubeKillZ K9 K6 (.D1 false) progD1m outD1m P55L.LW10.Am12_1_25_b0.S22.r0_pc P55L.LW10.Am12_1_25_b0.S22.r0_h P55L.LW10.Am12_1_25_b0.S22.r0_rR P55L.LW10.Am12_1_25_b0.S22.r0_rI P55L.LW10.Am12_1_25_b0.S22.r0_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K100.r100_T) r55_rec P55QT.LW10o.K100.r100_tb)

theorem r56_rec : recOK K9 K6 ts6 P55L.LW10.Am12_1_25_b0.S22.r1_nw.1 P55QT.LW10o.K100.r101_T = true := by decide +kernel
theorem r56_killZ : TubeKillZ K9 K6 (.D1 false) progD1m outD1m P55L.LW10.Am12_1_25_b0.S22.r1_pc P55L.LW10.Am12_1_25_b0.S22.r1_h P55L.LW10.Am12_1_25_b0.S22.r1_rR P55L.LW10.Am12_1_25_b0.S22.r1_rI P55L.LW10.Am12_1_25_b0.S22.r1_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K100.r101_T) r56_rec P55QT.LW10o.K100.r101_tb)

theorem r57_rec : recOK K9 K6 ts6 P55L.LW10.Am12_1_25_b0.S22.r2_nw.1 P55QT.LW10o.K100.r102_T = true := by decide +kernel
theorem r57_killZ : TubeKillZ K9 K6 (.D1 false) progD1m outD1m P55L.LW10.Am12_1_25_b0.S22.r2_pc P55L.LW10.Am12_1_25_b0.S22.r2_h P55L.LW10.Am12_1_25_b0.S22.r2_rR P55L.LW10.Am12_1_25_b0.S22.r2_rI P55L.LW10.Am12_1_25_b0.S22.r2_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K100.r102_T) r57_rec P55QT.LW10o.K100.r102_tb)

theorem r58_rec : recOK K9 K6 ts6 P55L.LW10.Am12_1_25_b0.S22.r3_nw.1 P55QT.LW10o.K100.r103_T = true := by decide +kernel
theorem r58_killZ : TubeKillZ K9 K6 (.D1 false) progD1m outD1m P55L.LW10.Am12_1_25_b0.S22.r3_pc P55L.LW10.Am12_1_25_b0.S22.r3_h P55L.LW10.Am12_1_25_b0.S22.r3_rR P55L.LW10.Am12_1_25_b0.S22.r3_rI P55L.LW10.Am12_1_25_b0.S22.r3_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K100.r103_T) r58_rec P55QT.LW10o.K100.r103_tb)

theorem r59_rec : recOK K9 K6 ts6 P55L.LW10.Am12_1_25_b0.S22.r4_nw.1 P55QT.LW10o.K104.r104_T = true := by decide +kernel
theorem r59_killZ : TubeKillZ K9 K6 (.D1 false) progD1m outD1m P55L.LW10.Am12_1_25_b0.S22.r4_pc P55L.LW10.Am12_1_25_b0.S22.r4_h P55L.LW10.Am12_1_25_b0.S22.r4_rR P55L.LW10.Am12_1_25_b0.S22.r4_rI P55L.LW10.Am12_1_25_b0.S22.r4_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K104.r104_T) r59_rec P55QT.LW10o.K104.r104_tb)

theorem r60_rec : recOK K9 K6 ts6 P55L.LW10.Am12_1_25_b0.S22.r5_nw.1 P55QT.LW10o.K104.r105_T = true := by decide +kernel
theorem r60_killZ : TubeKillZ K9 K6 (.D1 false) progD1m outD1m P55L.LW10.Am12_1_25_b0.S22.r5_pc P55L.LW10.Am12_1_25_b0.S22.r5_h P55L.LW10.Am12_1_25_b0.S22.r5_rR P55L.LW10.Am12_1_25_b0.S22.r5_rI P55L.LW10.Am12_1_25_b0.S22.r5_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K104.r105_T) r60_rec P55QT.LW10o.K104.r105_tb)

theorem r61_rec : recOK K9 K6 ts6 P55L.LW10.Am12_1_25_b0.S22.r6_nw.1 P55QT.LW10o.K104.r106_T = true := by decide +kernel
theorem r61_killZ : TubeKillZ K9 K6 (.D1 false) progD1m outD1m P55L.LW10.Am12_1_25_b0.S22.r6_pc P55L.LW10.Am12_1_25_b0.S22.r6_h P55L.LW10.Am12_1_25_b0.S22.r6_rR P55L.LW10.Am12_1_25_b0.S22.r6_rI P55L.LW10.Am12_1_25_b0.S22.r6_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K104.r106_T) r61_rec P55QT.LW10o.K104.r106_tb)

theorem r62_rec : recOK K9 K6 ts6 P55L.LW10.Am12_1_25_b0.S22.r7_nw.1 P55QT.LW10o.K104.r107_T = true := by decide +kernel
theorem r62_killZ : TubeKillZ K9 K6 (.D1 false) progD1m outD1m P55L.LW10.Am12_1_25_b0.S22.r7_pc P55L.LW10.Am12_1_25_b0.S22.r7_h P55L.LW10.Am12_1_25_b0.S22.r7_rR P55L.LW10.Am12_1_25_b0.S22.r7_rI P55L.LW10.Am12_1_25_b0.S22.r7_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K104.r107_T) r62_rec P55QT.LW10o.K104.r107_tb)

theorem r63_rec : recOK K9 K6 ts6 P55L.LW10.Am12_1_25_b0.S22.r8_nw.1 P55QT.LW10o.K108.r108_T = true := by decide +kernel
theorem r63_killZ : TubeKillZ K9 K6 (.D1 false) progD1m outD1m P55L.LW10.Am12_1_25_b0.S22.r8_pc P55L.LW10.Am12_1_25_b0.S22.r8_h P55L.LW10.Am12_1_25_b0.S22.r8_rR P55L.LW10.Am12_1_25_b0.S22.r8_rI P55L.LW10.Am12_1_25_b0.S22.r8_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K108.r108_T) r63_rec P55QT.LW10o.K108.r108_tb)

theorem r64_rec : recOK K9 K6 ts6 P55L.LW10.Am12_1_25_b0.S22.r9_nw.1 P55QT.LW10o.K108.r109_T = true := by decide +kernel
theorem r64_killZ : TubeKillZ K9 K6 (.D1 false) progD1m outD1m P55L.LW10.Am12_1_25_b0.S22.r9_pc P55L.LW10.Am12_1_25_b0.S22.r9_h P55L.LW10.Am12_1_25_b0.S22.r9_rR P55L.LW10.Am12_1_25_b0.S22.r9_rI P55L.LW10.Am12_1_25_b0.S22.r9_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K108.r109_T) r64_rec P55QT.LW10o.K108.r109_tb)

theorem r65_rec : recOK K9 K6 ts6 P55L.LW10.Am12_1_25_b0.S22.r10_nw.1 P55QT.LW10o.K108.r110_T = true := by decide +kernel
theorem r65_killZ : TubeKillZ K9 K6 (.D1 false) progD1m outD1m P55L.LW10.Am12_1_25_b0.S22.r10_pc P55L.LW10.Am12_1_25_b0.S22.r10_h P55L.LW10.Am12_1_25_b0.S22.r10_rR P55L.LW10.Am12_1_25_b0.S22.r10_rI P55L.LW10.Am12_1_25_b0.S22.r10_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K108.r110_T) r65_rec P55QT.LW10o.K108.r110_tb)

theorem r66_rec : recOK K9 K6 ts6 P55L.LW10.Am12_1_25_b0.S22.r11_nw.1 P55QT.LW10o.K108.r111_T = true := by decide +kernel
theorem r66_killZ : TubeKillZ K9 K6 (.D1 false) progD1m outD1m P55L.LW10.Am12_1_25_b0.S22.r11_pc P55L.LW10.Am12_1_25_b0.S22.r11_h P55L.LW10.Am12_1_25_b0.S22.r11_rR P55L.LW10.Am12_1_25_b0.S22.r11_rI P55L.LW10.Am12_1_25_b0.S22.r11_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K108.r111_T) r66_rec P55QT.LW10o.K108.r111_tb)

theorem r67_rec : recOK K9 K6 ts6 P55L.LW10.Am12_1_25_b0.S22_1.r12_nw.1 P55QT.LW10o.K112.r112_T = true := by decide +kernel
theorem r67_killZ : TubeKillZ K9 K6 (.D1 false) progD1m outD1m P55L.LW10.Am12_1_25_b0.S22_1.r12_pc P55L.LW10.Am12_1_25_b0.S22_1.r12_h P55L.LW10.Am12_1_25_b0.S22_1.r12_rR P55L.LW10.Am12_1_25_b0.S22_1.r12_rI P55L.LW10.Am12_1_25_b0.S22_1.r12_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K112.r112_T) r67_rec P55QT.LW10o.K112.r112_tb)

theorem r68_rec : recOK K9 K6 ts6 P55L.LW10.Am12_1_25_b0.S22_1.r13_nw.1 P55QT.LW10o.K112.r113_T = true := by decide +kernel
theorem r68_killZ : TubeKillZ K9 K6 (.D1 false) progD1m outD1m P55L.LW10.Am12_1_25_b0.S22_1.r13_pc P55L.LW10.Am12_1_25_b0.S22_1.r13_h P55L.LW10.Am12_1_25_b0.S22_1.r13_rR P55L.LW10.Am12_1_25_b0.S22_1.r13_rI P55L.LW10.Am12_1_25_b0.S22_1.r13_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K112.r113_T) r68_rec P55QT.LW10o.K112.r113_tb)

theorem r69_rec : recOK K9 K6 ts6 P55L.LW10.Am12_1_25_b0.S22_1.r14_nw.1 P55QT.LW10o.K112.r114_T = true := by decide +kernel
theorem r69_killZ : TubeKillZ K9 K6 (.D1 false) progD1m outD1m P55L.LW10.Am12_1_25_b0.S22_1.r14_pc P55L.LW10.Am12_1_25_b0.S22_1.r14_h P55L.LW10.Am12_1_25_b0.S22_1.r14_rR P55L.LW10.Am12_1_25_b0.S22_1.r14_rI P55L.LW10.Am12_1_25_b0.S22_1.r14_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K112.r114_T) r69_rec P55QT.LW10o.K112.r114_tb)

theorem r70_rec : recOK K9 K6 ts6 P55L.LW10.Am12_1_25_b0.S22_1.r15_nw.1 P55QT.LW10o.K112.r115_T = true := by decide +kernel
theorem r70_killZ : TubeKillZ K9 K6 (.D1 false) progD1m outD1m P55L.LW10.Am12_1_25_b0.S22_1.r15_pc P55L.LW10.Am12_1_25_b0.S22_1.r15_h P55L.LW10.Am12_1_25_b0.S22_1.r15_rR P55L.LW10.Am12_1_25_b0.S22_1.r15_rI P55L.LW10.Am12_1_25_b0.S22_1.r15_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K112.r115_T) r70_rec P55QT.LW10o.K112.r115_tb)

theorem r71_rec : recOK K9 K6 ts6 P55L.LW10.Am12_1_25_b0.S22_1.r16_nw.1 P55QT.LW10o.K116.r116_T = true := by decide +kernel
theorem r71_killZ : TubeKillZ K9 K6 (.D1 false) progD1m outD1m P55L.LW10.Am12_1_25_b0.S22_1.r16_pc P55L.LW10.Am12_1_25_b0.S22_1.r16_h P55L.LW10.Am12_1_25_b0.S22_1.r16_rR P55L.LW10.Am12_1_25_b0.S22_1.r16_rI P55L.LW10.Am12_1_25_b0.S22_1.r16_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K116.r116_T) r71_rec P55QT.LW10o.K116.r116_tb)

theorem r72_rec : recOK K9 K6 ts6 P55L.LW10.Am12_1_25_b0.S22_1.r17_nw.1 P55QT.LW10o.K116.r117_T = true := by decide +kernel
theorem r72_killZ : TubeKillZ K9 K6 (.D1 false) progD1m outD1m P55L.LW10.Am12_1_25_b0.S22_1.r17_pc P55L.LW10.Am12_1_25_b0.S22_1.r17_h P55L.LW10.Am12_1_25_b0.S22_1.r17_rR P55L.LW10.Am12_1_25_b0.S22_1.r17_rI P55L.LW10.Am12_1_25_b0.S22_1.r17_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K116.r117_T) r72_rec P55QT.LW10o.K116.r117_tb)

theorem r73_rec : recOK K9 K6 ts6 P55L.LW10.Am12_1_25_b0.S22_1.r18_nw.1 P55QT.LW10o.K116.r118_T = true := by decide +kernel
theorem r73_killZ : TubeKillZ K9 K6 (.D1 false) progD1m outD1m P55L.LW10.Am12_1_25_b0.S22_1.r18_pc P55L.LW10.Am12_1_25_b0.S22_1.r18_h P55L.LW10.Am12_1_25_b0.S22_1.r18_rR P55L.LW10.Am12_1_25_b0.S22_1.r18_rI P55L.LW10.Am12_1_25_b0.S22_1.r18_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K116.r118_T) r73_rec P55QT.LW10o.K116.r118_tb)

theorem r74_rec : recOK K9 K6 ts6 P55L.LW10.Am12_1_25_b0.S22_1.r19_nw.1 P55QT.LW10o.K116.r119_T = true := by decide +kernel
theorem r74_killZ : TubeKillZ K9 K6 (.D1 false) progD1m outD1m P55L.LW10.Am12_1_25_b0.S22_1.r19_pc P55L.LW10.Am12_1_25_b0.S22_1.r19_h P55L.LW10.Am12_1_25_b0.S22_1.r19_rR P55L.LW10.Am12_1_25_b0.S22_1.r19_rI P55L.LW10.Am12_1_25_b0.S22_1.r19_nw.1 :=
  killZ_of_kill (Q12R.kill_of (T := P55QT.LW10o.K116.r119_T) r74_rec P55QT.LW10o.K116.r119_tb)

end

end P55XU.LW10o.F0

#print axioms P55XU.LW10o.F0.r0_killZ
#print axioms P55XU.LW10o.F0.r1_killZ
#print axioms P55XU.LW10o.F0.r2_killZ
#print axioms P55XU.LW10o.F0.r3_killZ
#print axioms P55XU.LW10o.F0.r5_killZ
#print axioms P55XU.LW10o.F0.r6_killZ
#print axioms P55XU.LW10o.F0.r7_killZ
#print axioms P55XU.LW10o.F0.r8_killZ
#print axioms P55XU.LW10o.F0.r9_killZ
#print axioms P55XU.LW10o.F0.r10_killZ
#print axioms P55XU.LW10o.F0.r13_killZ
#print axioms P55XU.LW10o.F0.r14_killZ
#print axioms P55XU.LW10o.F0.r16_killZ
#print axioms P55XU.LW10o.F0.r17_killZ
#print axioms P55XU.LW10o.F0.r18_killZ
#print axioms P55XU.LW10o.F0.r19_killZ
#print axioms P55XU.LW10o.F0.r21_killZ
#print axioms P55XU.LW10o.F0.r22_killZ
#print axioms P55XU.LW10o.F0.r23_killZ
#print axioms P55XU.LW10o.F0.r24_killZ
#print axioms P55XU.LW10o.F0.r25_killZ
#print axioms P55XU.LW10o.F0.r26_killZ
#print axioms P55XU.LW10o.F0.r27_killZ
#print axioms P55XU.LW10o.F0.r28_killZ
#print axioms P55XU.LW10o.F0.r29_killZ
#print axioms P55XU.LW10o.F0.r30_killZ
#print axioms P55XU.LW10o.F0.r31_killZ
#print axioms P55XU.LW10o.F0.r32_killZ
#print axioms P55XU.LW10o.F0.r33_killZ
#print axioms P55XU.LW10o.F0.r35_killZ
#print axioms P55XU.LW10o.F0.r37_killZ
#print axioms P55XU.LW10o.F0.r38_killZ
#print axioms P55XU.LW10o.F0.r39_killZ
#print axioms P55XU.LW10o.F0.r41_killZ
#print axioms P55XU.LW10o.F0.r43_killZ
#print axioms P55XU.LW10o.F0.r44_killZ
#print axioms P55XU.LW10o.F0.r45_killZ
#print axioms P55XU.LW10o.F0.r49_killZ
#print axioms P55XU.LW10o.F0.r50_killZ
#print axioms P55XU.LW10o.F0.r51_killZ
#print axioms P55XU.LW10o.F0.r55_killZ
#print axioms P55XU.LW10o.F0.r56_killZ
#print axioms P55XU.LW10o.F0.r57_killZ
#print axioms P55XU.LW10o.F0.r58_killZ
#print axioms P55XU.LW10o.F0.r59_killZ
#print axioms P55XU.LW10o.F0.r60_killZ
#print axioms P55XU.LW10o.F0.r61_killZ
#print axioms P55XU.LW10o.F0.r62_killZ
#print axioms P55XU.LW10o.F0.r63_killZ
#print axioms P55XU.LW10o.F0.r64_killZ
#print axioms P55XU.LW10o.F0.r65_killZ
#print axioms P55XU.LW10o.F0.r66_killZ
#print axioms P55XU.LW10o.F0.r67_killZ
#print axioms P55XU.LW10o.F0.r68_killZ
#print axioms P55XU.LW10o.F0.r69_killZ
#print axioms P55XU.LW10o.F0.r70_killZ
#print axioms P55XU.LW10o.F0.r71_killZ
#print axioms P55XU.LW10o.F0.r72_killZ
#print axioms P55XU.LW10o.F0.r73_killZ
#print axioms P55XU.LW10o.F0.r74_killZ
