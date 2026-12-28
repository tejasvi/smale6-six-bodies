import PKBR.SameL
import PKBR.ShiftL
import PKW.F_w1.P
import NPC5.Kinds9E6

set_option autoImplicit false
set_option linter.all false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! # PKW.F_w1.SV6 (pkBridge2, py/chart_gen_v4.py): the short rows compute the rows of the kinds of NPC5.Kinds9E6 -/

namespace PKW.F_w1.SV6
open PKBR PKBR.SM NPC5.Kinds9E6

noncomputable def su1 : List Nat := [4, 11, 20, 39, 40, 49, 52, 59, 68, 74, 83, 86, 107]
noncomputable def su2 : List (Nat × Nat) := [(4, 0), (11, 1), (20, 2), (39, 3), (40, 4), (52, 5), (55, 6), (62, 7), (71, 8), (82, 9), (86, 10), (89, 11), (110, 12)]
theorem su : sameB 96 7 PKW.F_w1.FP 0 7 su1 (PKW.F_w1.FO.take 2) K_U.FP 0 2 su2 K_U.FO = true := by decide +kernel
noncomputable def sf1 : List Nat := [4, 11, 39, 40]
noncomputable def sf2 : List (Nat × Nat) := [(4, 0), (11, 1), (31, 2), (32, 3)]
theorem sf_W1K : sameB 96 7 PKW.F_w1.FP 0 7 sf1 (PKW.F_w1.FO.drop 2) K_FW1K.FP 2 5 sf2 K_FW1K.FO = true := by decide +kernel
theorem pv_W1K : pvB (3 + 2) K_FW1K.KP = true := by decide +kernel
theorem sf_W1R : sameB 96 7 PKW.F_w1.FP 0 7 sf1 (PKW.F_w1.FO.drop 2) K_FW1R.FP 2 5 sf2 K_FW1R.FO = true := sf_W1K
theorem pv_W1R : pvB (3 + 2) K_FW1R.KP = true := by decide +kernel

end PKW.F_w1.SV6
