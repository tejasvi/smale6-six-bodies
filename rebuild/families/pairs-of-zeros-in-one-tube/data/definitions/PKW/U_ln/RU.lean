import MixHoTM.V0Core

set_option autoImplicit false
set_option linter.all false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! # PKW.U_ln.RU (pkBridge2, py/chart_gen_v4.py): PK2 chart body of a PTM program (root rows), N = 3 -/

namespace PKW.U_ln.RU
open MixHoTM.V0

noncomputable def body : List Ins := [.kmul 3 (1) (0), .kmul 4 (1) (0), .kmul 5 (1) (0), .cst (3) (0), .kmul 2 (1) (0), .mul 8 8, .mul 11 11, .kmul 11 (165) (0), .cst (402) (0), .sub 14 13, .kmul 12 (19) (0), .add 15 16, .mul 8 17, .cstD (1) (0) 8, .mul 18 19, .cst (1) (0), .sub 21 11, .kmul 11 (55) (0), .cst (256) (0), .sub 24 23, .mul 22 25, .mul 26 19, .kmul 20 (4) (0), .mul 28 10, .neg 29, .kmul 27 (4) (0), .mul 31 10, .mul 6 6, .mul 33 6, .mul 7 7, .mul 35 7, .mul 34 36, .mul 6 37, .mul 37 30, .neg 39, .sub 21 38, .cstD (1) (0) 1, .mul 41 42, .mul 40 42, .add 43 44, .sub 43 44, .mul 37 32, .neg 47, .add 48 21, .mul 37 37, .mul 32 32, .mul 37 51, .kmul 52 (3) (0), .kmul 32 (3) (0), .sub 53 54, .mul 51 32, .mul 50 56, .sub 55 57, .mul 37 58, .add 59 21, .mul 43 43, .mul 40 40, .mul 61 43, .kmul 63 (2) (0), .mul 43 62, .kmul 65 (3) (0), .mul 66 42, .add 64 67, .add 60 21, .mul 58 69, .mul 68 70, .kmul 61 (3) (0), .cstD (1) (0) 2, .mul 62 73, .add 72 74, .mul 30 75, .mul 60 76, .kmul 77 (2) (0), .mul 49 49, .add 79 21, .mul 80 80, .mul 81 80, .add 60 82, .cst (0) (1), .add 60 84, .sub 60 84, .mul 78 84, .add 71 87, .kmul 0 (1) (0), .kmul 1 (1) (0), .mul 45 37, .mul 85 85, .mul 91 92, .mul 45 45, .mul 86 85, .mul 94 95, .kmul 96 (2) (0), .mul 45 86, .mul 37 85, .mul 89 89, .mul 89 98, .add 101 99, .mul 100 88, .mul 89 97, .add 103 104, .add 105 93, .mul 102 102, .mul 100 107, .mul 108 34, .add 106 109, .mul 84 46, .add 45 111, .mul 58 112, .sub 21 84, .mul 114 30, .sub 113 115, .mul 46 85, .mul 117 90, .add 118 85, .mul 89 116, .add 119 120, .mul 9 2, .cst (1) (0), .sub 122 123]

noncomputable def outB : List Nat := [110, 121, 124]

end PKW.U_ln.RU
