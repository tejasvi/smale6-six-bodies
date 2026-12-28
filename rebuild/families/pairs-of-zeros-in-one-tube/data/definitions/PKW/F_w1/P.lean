import PTMCore1.RBCoreV2

set_option autoImplicit false
set_option linter.all false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! # PKW.F_w1.P (pkBridge2, py/chart_gen_v4.py): short joined rows of the chart (root rows, then fibre rows; fv0 .. = root unknowns, then fibre unknowns; pins 0 .. 2) -/

namespace PKW.F_w1
open PTM

noncomputable def FP : List Node := [.pv 0, .pv 1, .pv 2, .cst (Int.ofNat (nat_lit 0x3000000000000000000000000)) (Int.ofNat (nat_lit 0)), .rcp 1 0, .mul 3 3, .mul 1 1, .smul (Int.ofNat (nat_lit 165)) 2, .cst (Int.ofNat (nat_lit 0x192000000000000000000000000)) (Int.ofNat (nat_lit 0)), .sub 1 2, .smul (Int.ofNat (nat_lit 19)) 4, .add 2 1, .mul 10 1, .cst (Int.ofNat (nat_lit 0x10000000000000000000000)) (Int.ofNat (nat_lit 0)), .mul 2 1, .cst (Int.ofNat (nat_lit 0x1000000000000000000000000)) (Int.ofNat (nat_lit 0)), .sub 1 11, .smul (Int.ofNat (nat_lit 55)) 12, .cst (Int.ofNat (nat_lit 0x100000000000000000000000000)) (Int.ofNat (nat_lit 0)), .sub 1 2, .mul 4 1, .mul 1 8, .smul (Int.ofNat (nat_lit 4)) 8, .mul 1 19, .neg 1, .smul (Int.ofNat (nat_lit 4)) 4, .mul 1 22, .mul 27 27, .mul 1 28, .mul 28 28, .mul 1 29, .mul 3 1, .mul 32 1, .mul 2 9, .neg 1, .sub 20 3, .cst (Int.ofNat (nat_lit 0x800000000000000000000000)) (Int.ofNat (nat_lit 0)), .mul 2 1, .mul 4 2, .add 2 1, .sub 3 2, .mul 10 10, .mul 16 16, .mul 12 1, .smul (Int.ofNat (nat_lit 3)) 1, .smul (Int.ofNat (nat_lit 3)) 19, .sub 2 1, .mul 5 21, .mul 7 1, .sub 3 1, .mul 19 1, .add 1 36, .mul 15 15, .mul 19 19, .mul 2 17, .smul (Int.ofNat (nat_lit 2)) 1, .mul 19 3, .smul (Int.ofNat (nat_lit 3)) 1, .mul 1 22, .add 4 1, .add 9 45, .mul 12 1, .mul 3 1, .smul (Int.ofNat (nat_lit 3)) 11, .cst (Int.ofNat (nat_lit 0x400000000000000000000000)) (Int.ofNat (nat_lit 0)), .mul 12 1, .add 3 1, .mul 43 1, .mul 17 1, .smul (Int.ofNat (nat_lit 2)) 1, .cst (Int.ofNat (nat_lit 0)) (Int.ofNat (nat_lit 0x1000000000000000000000000)), .add 20 1, .sub 21 2, .mul 4 3, .add 12 1, .fv 0, .fv 1, .fv 2, .fv 3, .fv 4, .fv 5, .fv 6, .mul 43 51, .mul 12 12, .mul 2 1, .mul 46 46, .mul 14 15, .mul 2 1, .smul (Int.ofNat (nat_lit 2)) 1, .mul 50 17, .mul 59 19, .mul 16 16, .mul 17 3, .add 1 3, .mul 3 20, .mul 20 7, .add 2 1, .add 1 13, .mul 5 5, .mul 8 1, .mul 1 72, .add 4 1, .mul 32 62, .add 64 1, .mul 55 1, .sub 90 35, .mul 1 82, .sub 3 1, .mul 68 37, .mul 1 33, .add 1 39, .mul 36 4, .add 2 1, .mul 43 38, .mul 83 38, .add 2 1, .mul 1 1, .mul 40 40, .mul 40 40, .mul 40 40, .mul 40 40, .mul 40 40, .mul 95 31, .mul 96 7, .sub 109 2, .mul 6 1, .sub 111 9, .mul 2 1, .sub 1 113, .sub 114 6, .mul 10 1, .sub 116 13, .mul 2 1, .sub 1 118, .sub 43 18, .mul 14 1, .sub 19 18, .mul 2 1, .sub 1 123, .mul 100 64, .mul 100 25, .mul 24 64, .mul 3 1, .mul 25 65, .mul 4 1, .add 3 1, .add 1 115, .mul 119 116, .sub 26 31, .sub 26 31, .mul 59 75, .mul 11 1, .mul 75 74, .mul 32 72, .mul 2 1, .mul 64 37, .mul 40 39, .sub 2 1, .mul 4 1, .mul 8 1, .mul 13 69, .add 122 1, .mul 87 1, .mul 44 84, .mul 87 1, .mul 1 17, .mul 4 1, .mul 47 87, .mul 90 1, .mul 1 20, .mul 30 1, .add 5 1, .mul 145 13, .add 2 1]
noncomputable def FO : List Nat := [101, 112, 128, 133, 138, 146, 173]

end PKW.F_w1
