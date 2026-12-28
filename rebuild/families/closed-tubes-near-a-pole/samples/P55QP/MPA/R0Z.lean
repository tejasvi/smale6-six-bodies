import P55QP.MPA.R0L0
import P55QP.MPA.R0L1
import P55QP.MPA.R0L2
import P55QP.MPA.R0L3

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! written by emit_pole_v1.py (q012Seam1): the tree of P55QP.MPA.R0.r0 -/

namespace P55QP.MPA.R0Z

noncomputable section

open MixTM5 MixTMC6 MixTMS MixTMKitsW192 P55E
open Q12R
open Q12MP

open P55QP.MPA.R0

theorem r0_tx : TubeX r0_T (.D2 true) r0_ls r0_c := tubeX_of r0_bs r0_sh (And.intro P55QP.MPA.R0L0.r0_p0 (And.intro P55QP.MPA.R0L0.r0_p1 (And.intro P55QP.MPA.R0L0.r0_p2 (And.intro P55QP.MPA.R0L0.r0_p3 (And.intro P55QP.MPA.R0L0.r0_p4 (And.intro P55QP.MPA.R0L0.r0_p5 (And.intro P55QP.MPA.R0L0.r0_p6 (And.intro P55QP.MPA.R0L0.r0_p7 (And.intro P55QP.MPA.R0L1.r0_p8 (And.intro P55QP.MPA.R0L1.r0_p9 (And.intro P55QP.MPA.R0L1.r0_p10 (And.intro P55QP.MPA.R0L1.r0_p11 (And.intro P55QP.MPA.R0L1.r0_p12 (And.intro P55QP.MPA.R0L1.r0_p13 (And.intro P55QP.MPA.R0L1.r0_p14 (And.intro P55QP.MPA.R0L1.r0_p15 (And.intro P55QP.MPA.R0L2.r0_p16 (And.intro P55QP.MPA.R0L2.r0_p17 (And.intro P55QP.MPA.R0L2.r0_p18 (And.intro P55QP.MPA.R0L2.r0_p19 (And.intro P55QP.MPA.R0L2.r0_p20 (And.intro P55QP.MPA.R0L2.r0_p21 (And.intro P55QP.MPA.R0L2.r0_p22 (And.intro P55QP.MPA.R0L2.r0_p23 (And.intro P55QP.MPA.R0L3.r0_p24 (And.intro P55QP.MPA.R0L3.r0_p25 (And.intro P55QP.MPA.R0L3.r0_p26 (And.intro P55QP.MPA.R0L3.r0_p27 (trivial)))))))))))))))))))))))))))))

end

end P55QP.MPA.R0Z

#print axioms P55QP.MPA.R0Z.r0_tx
