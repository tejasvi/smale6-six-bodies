import A2FL2.T0B.XT800093P

set_option autoImplicit false
set_option linter.all false
set_option maxRecDepth 100000

/-! # A2FL2.T0B.XT800093_0 (c143rc3L2, xt_v2.py): 5 tiles, 209450 pairs of certificates. Standard axioms only. -/

namespace A2FL2.T0B.XT800093_0

set_option maxHeartbeats 0 in
theorem t_1_5 : FPT0.tileOKb 16 A2FL2.T0B.XS800093.SL (A2FL2.T0B.XT800093.P 1) (A2FL2.T0B.XT800093.P 5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem t_3_3 : FPT0.tileOKb 16 A2FL2.T0B.XS800093.SL (A2FL2.T0B.XT800093.P 3) (A2FL2.T0B.XT800093.P 3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem t_5_5 : FPT0.tileOKb 16 A2FL2.T0B.XS800093.SL (A2FL2.T0B.XT800093.P 5) (A2FL2.T0B.XT800093.P 5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem t_5_6 : FPT0.tileOKb 16 A2FL2.T0B.XS800093.SL (A2FL2.T0B.XT800093.P 5) (A2FL2.T0B.XT800093.P 6) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem t_6_6 : FPT0.tileOKb 16 A2FL2.T0B.XS800093.SL (A2FL2.T0B.XT800093.P 6) (A2FL2.T0B.XT800093.P 6) = true := by decide +kernel

end A2FL2.T0B.XT800093_0

#print axioms A2FL2.T0B.XT800093_0.t_1_5
#print axioms A2FL2.T0B.XT800093_0.t_3_3
#print axioms A2FL2.T0B.XT800093_0.t_5_5
#print axioms A2FL2.T0B.XT800093_0.t_5_6
#print axioms A2FL2.T0B.XT800093_0.t_6_6
