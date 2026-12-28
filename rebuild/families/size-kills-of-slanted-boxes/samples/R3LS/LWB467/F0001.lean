import P55E.ProgsV2
import R3SL.LinkB2
import R3KS.LWB467.K0001
import P55L.LWB467.Am23_m1_15_b3.S82_1

set_option autoImplicit false
set_option linter.all false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! written by r3a3Lean2's sltask_v2.py: input 3, core, curve I, set LWB467: big slanted or bent tubes of t11b2b are dead for masses in the windows of the cell (meaning: R3SL.tubeKillBdKW_of) -/

namespace R3LS.LWB467.F0001

noncomputable section

open MixTM5 MixTMC6 MixTMS MixTMKitsW192 P55E P55S Q12R

noncomputable def r41_S : RecD := ⟨R3KS.LWB467.K0001.r41.pc, R3KS.LWB467.K0001.r41.h, [40135, 13101, 17228, 1614117573911206, 41399766339930, 181913074679398, 1124867104436283, 178433732174175], [39216, 13479, 17981, 1614116120258917, 41400275407863, 181913083740860, 1124867242286570, 178433745075403], 72, R3KS.LWB467.K0001.r41.cen⟩
theorem r41_rec : recOK K9 K6 ts6 P55L.LWB467.Am23_m1_15_b3.S82_1.r12_nw.1 r41_S = true := by decide +kernel
theorem r41_killBdK : R3SL.TubeKillBdK K9 K6 (.C false) progCm outCm R3KS.LWB467.K0001.d41 P55L.LWB467.Am23_m1_15_b3.S82_1.r12_pc P55L.LWB467.Am23_m1_15_b3.S82_1.r12_h P55L.LWB467.Am23_m1_15_b3.S82_1.r12_rR P55L.LWB467.Am23_m1_15_b3.S82_1.r12_rI P55L.LWB467.Am23_m1_15_b3.S82_1.r12_nw.1 :=
  R3SL.tubeKillBdK_of (T := r41_S) r41_rec rfl (by decide +kernel) R3KS.LWB467.K0001.c41 R3KS.LWB467.K0001.h41 (by decide +kernel)
theorem r41_killBdKW : R3SL.TubeKillBdKW R3KS.LWB467.K0001.w41 K9 K6 (.C false) progCm outCm R3KS.LWB467.K0001.d41 P55L.LWB467.Am23_m1_15_b3.S82_1.r12_pc P55L.LWB467.Am23_m1_15_b3.S82_1.r12_h P55L.LWB467.Am23_m1_15_b3.S82_1.r12_rR P55L.LWB467.Am23_m1_15_b3.S82_1.r12_rI P55L.LWB467.Am23_m1_15_b3.S82_1.r12_nw.1 :=
  R3SL.tubeKillBdKW_of_K r41_killBdK

end

end R3LS.LWB467.F0001

#print axioms R3LS.LWB467.F0001.r41_killBdK
