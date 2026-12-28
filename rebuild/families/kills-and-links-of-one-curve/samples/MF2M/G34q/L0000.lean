import MF2M.BoxV3
import MF2M.G34p.K0000
import P55L.LW513.Am62_1_31_b0.S25

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! MF2M.G34q.L0000 (mineFar2, 2026-12-25; input 3, curve I): tubes of t11b2b of kind D1 minus that are dead by the leaf MF2M (`MF2M.V3.chk3`), as `Q12F.TubeKillK` at the constants of the tubes -/

namespace MF2M.G34q.L0000

noncomputable section

open MixTM5 MixTMKitsW192 P55E Q12R

def LW513_r0_T : RecD := ⟨P55L.LW513.Am62_1_31_b0.S25.r0_pc, P55L.LW513.Am62_1_31_b0.S25.r0_h, P55L.LW513.Am62_1_31_b0.S25.r0_rR, P55L.LW513.Am62_1_31_b0.S25.r0_rI, MF2M.G34p.K0000.r0.wd, MF2M.G34p.K0000.r0.cen⟩
theorem LW513_r0_rec : recOK K9 K6 ts6 P55L.LW513.Am62_1_31_b0.S25.r0_nw.1 LW513_r0_T = true := by decide +kernel
theorem LW513_r0_agr : EKPS.Link.agr LW513_r0_T MF2M.G34p.K0000.r0 = true := by decide +kernel
theorem LW513_r0_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW513.Am62_1_31_b0.S25.r0_pc P55L.LW513.Am62_1_31_b0.S25.r0_h P55L.LW513.Am62_1_31_b0.S25.r0_rR P55L.LW513.Am62_1_31_b0.S25.r0_rI P55L.LW513.Am62_1_31_b0.S25.r0_nw.1 :=
  MF2M.V3.tubeKillK_of3 (T := LW513_r0_T) LW513_r0_rec LW513_r0_agr MF2M.G34p.K0000.r0_ok

def LW513_r1_T : RecD := ⟨P55L.LW513.Am62_1_31_b0.S25.r1_pc, P55L.LW513.Am62_1_31_b0.S25.r1_h, P55L.LW513.Am62_1_31_b0.S25.r1_rR, P55L.LW513.Am62_1_31_b0.S25.r1_rI, MF2M.G34p.K0000.r1.wd, MF2M.G34p.K0000.r1.cen⟩
theorem LW513_r1_rec : recOK K9 K6 ts6 P55L.LW513.Am62_1_31_b0.S25.r1_nw.1 LW513_r1_T = true := by decide +kernel
theorem LW513_r1_agr : EKPS.Link.agr LW513_r1_T MF2M.G34p.K0000.r1 = true := by decide +kernel
theorem LW513_r1_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW513.Am62_1_31_b0.S25.r1_pc P55L.LW513.Am62_1_31_b0.S25.r1_h P55L.LW513.Am62_1_31_b0.S25.r1_rR P55L.LW513.Am62_1_31_b0.S25.r1_rI P55L.LW513.Am62_1_31_b0.S25.r1_nw.1 :=
  MF2M.V3.tubeKillK_of3 (T := LW513_r1_T) LW513_r1_rec LW513_r1_agr MF2M.G34p.K0000.r1_ok

def LW513_r2_T : RecD := ⟨P55L.LW513.Am62_1_31_b0.S25.r2_pc, P55L.LW513.Am62_1_31_b0.S25.r2_h, P55L.LW513.Am62_1_31_b0.S25.r2_rR, P55L.LW513.Am62_1_31_b0.S25.r2_rI, MF2M.G34p.K0000.r2.wd, MF2M.G34p.K0000.r2.cen⟩
theorem LW513_r2_rec : recOK K9 K6 ts6 P55L.LW513.Am62_1_31_b0.S25.r2_nw.1 LW513_r2_T = true := by decide +kernel
theorem LW513_r2_agr : EKPS.Link.agr LW513_r2_T MF2M.G34p.K0000.r2 = true := by decide +kernel
theorem LW513_r2_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW513.Am62_1_31_b0.S25.r2_pc P55L.LW513.Am62_1_31_b0.S25.r2_h P55L.LW513.Am62_1_31_b0.S25.r2_rR P55L.LW513.Am62_1_31_b0.S25.r2_rI P55L.LW513.Am62_1_31_b0.S25.r2_nw.1 :=
  MF2M.V3.tubeKillK_of3 (T := LW513_r2_T) LW513_r2_rec LW513_r2_agr MF2M.G34p.K0000.r2_ok

def LW513_r3_T : RecD := ⟨P55L.LW513.Am62_1_31_b0.S25.r3_pc, P55L.LW513.Am62_1_31_b0.S25.r3_h, P55L.LW513.Am62_1_31_b0.S25.r3_rR, P55L.LW513.Am62_1_31_b0.S25.r3_rI, MF2M.G34p.K0000.r3.wd, MF2M.G34p.K0000.r3.cen⟩
theorem LW513_r3_rec : recOK K9 K6 ts6 P55L.LW513.Am62_1_31_b0.S25.r3_nw.1 LW513_r3_T = true := by decide +kernel
theorem LW513_r3_agr : EKPS.Link.agr LW513_r3_T MF2M.G34p.K0000.r3 = true := by decide +kernel
theorem LW513_r3_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW513.Am62_1_31_b0.S25.r3_pc P55L.LW513.Am62_1_31_b0.S25.r3_h P55L.LW513.Am62_1_31_b0.S25.r3_rR P55L.LW513.Am62_1_31_b0.S25.r3_rI P55L.LW513.Am62_1_31_b0.S25.r3_nw.1 :=
  MF2M.V3.tubeKillK_of3 (T := LW513_r3_T) LW513_r3_rec LW513_r3_agr MF2M.G34p.K0000.r3_ok

def LW513_r4_T : RecD := ⟨P55L.LW513.Am62_1_31_b0.S25.r4_pc, P55L.LW513.Am62_1_31_b0.S25.r4_h, P55L.LW513.Am62_1_31_b0.S25.r4_rR, P55L.LW513.Am62_1_31_b0.S25.r4_rI, MF2M.G34p.K0000.r4.wd, MF2M.G34p.K0000.r4.cen⟩
theorem LW513_r4_rec : recOK K9 K6 ts6 P55L.LW513.Am62_1_31_b0.S25.r4_nw.1 LW513_r4_T = true := by decide +kernel
theorem LW513_r4_agr : EKPS.Link.agr LW513_r4_T MF2M.G34p.K0000.r4 = true := by decide +kernel
theorem LW513_r4_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW513.Am62_1_31_b0.S25.r4_pc P55L.LW513.Am62_1_31_b0.S25.r4_h P55L.LW513.Am62_1_31_b0.S25.r4_rR P55L.LW513.Am62_1_31_b0.S25.r4_rI P55L.LW513.Am62_1_31_b0.S25.r4_nw.1 :=
  MF2M.V3.tubeKillK_of3 (T := LW513_r4_T) LW513_r4_rec LW513_r4_agr MF2M.G34p.K0000.r4_ok

def LW513_r5_T : RecD := ⟨P55L.LW513.Am62_1_31_b0.S25.r5_pc, P55L.LW513.Am62_1_31_b0.S25.r5_h, P55L.LW513.Am62_1_31_b0.S25.r5_rR, P55L.LW513.Am62_1_31_b0.S25.r5_rI, MF2M.G34p.K0000.r5.wd, MF2M.G34p.K0000.r5.cen⟩
theorem LW513_r5_rec : recOK K9 K6 ts6 P55L.LW513.Am62_1_31_b0.S25.r5_nw.1 LW513_r5_T = true := by decide +kernel
theorem LW513_r5_agr : EKPS.Link.agr LW513_r5_T MF2M.G34p.K0000.r5 = true := by decide +kernel
theorem LW513_r5_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW513.Am62_1_31_b0.S25.r5_pc P55L.LW513.Am62_1_31_b0.S25.r5_h P55L.LW513.Am62_1_31_b0.S25.r5_rR P55L.LW513.Am62_1_31_b0.S25.r5_rI P55L.LW513.Am62_1_31_b0.S25.r5_nw.1 :=
  MF2M.V3.tubeKillK_of3 (T := LW513_r5_T) LW513_r5_rec LW513_r5_agr MF2M.G34p.K0000.r5_ok

def LW513_r6_T : RecD := ⟨P55L.LW513.Am62_1_31_b0.S25.r6_pc, P55L.LW513.Am62_1_31_b0.S25.r6_h, P55L.LW513.Am62_1_31_b0.S25.r6_rR, P55L.LW513.Am62_1_31_b0.S25.r6_rI, MF2M.G34p.K0000.r6.wd, MF2M.G34p.K0000.r6.cen⟩
theorem LW513_r6_rec : recOK K9 K6 ts6 P55L.LW513.Am62_1_31_b0.S25.r6_nw.1 LW513_r6_T = true := by decide +kernel
theorem LW513_r6_agr : EKPS.Link.agr LW513_r6_T MF2M.G34p.K0000.r6 = true := by decide +kernel
theorem LW513_r6_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW513.Am62_1_31_b0.S25.r6_pc P55L.LW513.Am62_1_31_b0.S25.r6_h P55L.LW513.Am62_1_31_b0.S25.r6_rR P55L.LW513.Am62_1_31_b0.S25.r6_rI P55L.LW513.Am62_1_31_b0.S25.r6_nw.1 :=
  MF2M.V3.tubeKillK_of3 (T := LW513_r6_T) LW513_r6_rec LW513_r6_agr MF2M.G34p.K0000.r6_ok

def LW513_r7_T : RecD := ⟨P55L.LW513.Am62_1_31_b0.S25.r7_pc, P55L.LW513.Am62_1_31_b0.S25.r7_h, P55L.LW513.Am62_1_31_b0.S25.r7_rR, P55L.LW513.Am62_1_31_b0.S25.r7_rI, MF2M.G34p.K0000.r7.wd, MF2M.G34p.K0000.r7.cen⟩
theorem LW513_r7_rec : recOK K9 K6 ts6 P55L.LW513.Am62_1_31_b0.S25.r7_nw.1 LW513_r7_T = true := by decide +kernel
theorem LW513_r7_agr : EKPS.Link.agr LW513_r7_T MF2M.G34p.K0000.r7 = true := by decide +kernel
theorem LW513_r7_killK : Q12F.TubeKillK K9 K6 (.D1 false) progD1m outD1m P55L.LW513.Am62_1_31_b0.S25.r7_pc P55L.LW513.Am62_1_31_b0.S25.r7_h P55L.LW513.Am62_1_31_b0.S25.r7_rR P55L.LW513.Am62_1_31_b0.S25.r7_rI P55L.LW513.Am62_1_31_b0.S25.r7_nw.1 :=
  MF2M.V3.tubeKillK_of3 (T := LW513_r7_T) LW513_r7_rec LW513_r7_agr MF2M.G34p.K0000.r7_ok

end

end MF2M.G34q.L0000

#print axioms MF2M.G34q.L0000.LW513_r0_killK
#print axioms MF2M.G34q.L0000.LW513_r1_killK
#print axioms MF2M.G34q.L0000.LW513_r2_killK
#print axioms MF2M.G34q.L0000.LW513_r3_killK
#print axioms MF2M.G34q.L0000.LW513_r4_killK
#print axioms MF2M.G34q.L0000.LW513_r5_killK
#print axioms MF2M.G34q.L0000.LW513_r6_killK
#print axioms MF2M.G34q.L0000.LW513_r7_killK
