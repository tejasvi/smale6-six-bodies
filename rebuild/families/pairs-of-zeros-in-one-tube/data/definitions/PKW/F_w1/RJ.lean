import MixHoTM.V0Core

set_option autoImplicit false
set_option linter.all false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! # PKW.F_w1.RJ (pkBridge2, py/chart_gen_v4.py): PK2 chart body of a PTM program (short joined rows PKW.F_w1.P), N = 8 -/

namespace PKW.F_w1.RJ
open MixHoTM.V0

noncomputable def body : List Ins := [.kmul 8 (1) (0), .kmul 9 (1) (0), .kmul 10 (1) (0), .cst (3) (0), .kmul 7 (1) (0), .mul 13 13, .mul 16 16, .kmul 16 (165) (0), .cst (402) (0), .sub 19 18, .kmul 17 (19) (0), .add 20 21, .mul 13 22, .cstD (1) (0) 8, .mul 23 24, .cst (1) (0), .sub 26 16, .kmul 16 (55) (0), .cst (256) (0), .sub 29 28, .mul 27 30, .mul 31 24, .kmul 25 (4) (0), .mul 33 15, .neg 34, .kmul 32 (4) (0), .mul 36 15, .mul 11 11, .mul 38 11, .mul 12 12, .mul 40 12, .mul 39 41, .mul 11 42, .mul 42 35, .neg 44, .sub 26 43, .cstD (1) (0) 1, .mul 46 47, .mul 45 47, .add 48 49, .sub 48 49, .mul 42 42, .mul 37 37, .mul 42 53, .kmul 54 (3) (0), .kmul 37 (3) (0), .sub 55 56, .mul 53 37, .mul 52 58, .sub 57 59, .mul 42 60, .add 61 26, .mul 48 48, .mul 45 45, .mul 63 48, .kmul 65 (2) (0), .mul 48 64, .kmul 67 (3) (0), .mul 68 47, .add 66 69, .add 62 26, .mul 60 71, .mul 70 72, .kmul 63 (3) (0), .cstD (1) (0) 2, .mul 64 75, .add 74 76, .mul 35 77, .mul 62 78, .kmul 79 (2) (0), .cst (0) (1), .add 62 81, .sub 62 81, .mul 80 81, .add 73 84, .kmul 0 (1) (0), .kmul 1 (1) (0), .kmul 2 (1) (0), .kmul 3 (1) (0), .kmul 4 (1) (0), .kmul 5 (1) (0), .kmul 6 (1) (0), .mul 50 42, .mul 82 82, .mul 93 94, .mul 50 50, .mul 83 82, .mul 96 97, .kmul 98 (2) (0), .mul 50 83, .mul 42 82, .mul 86 86, .mul 86 100, .add 103 101, .mul 102 85, .mul 86 99, .add 105 106, .add 107 95, .mul 104 104, .mul 102 109, .mul 110 39, .add 108 111, .mul 81 51, .add 50 113, .mul 60 114, .sub 26 81, .mul 116 35, .sub 115 117, .mul 51 82, .mul 119 87, .add 120 82, .mul 86 118, .add 121 122, .mul 81 86, .mul 42 87, .add 124 125, .mul 126 126, .mul 88 88, .mul 89 89, .mul 90 90, .mul 91 91, .mul 92 92, .mul 38 102, .mul 38 127, .sub 26 133, .mul 130 135, .sub 26 128, .mul 136 137, .sub 138 26, .sub 26 134, .mul 131 140, .sub 26 129, .mul 141 142, .sub 143 26, .sub 102 127, .mul 132 145, .sub 128 129, .mul 146 147, .sub 148 26, .mul 50 86, .mul 51 126, .mul 128 88, .mul 150 152, .mul 129 89, .mul 151 154, .add 153 155, .add 156 42, .mul 39 42, .sub 133 128, .sub 134 129, .mul 102 86, .mul 151 161, .mul 88 89, .mul 132 92, .mul 163 164, .mul 102 129, .mul 127 128, .sub 166 167, .mul 165 168, .mul 162 169, .mul 158 102, .add 50 171, .mul 86 172, .mul 130 90, .mul 88 174, .mul 175 159, .mul 173 176, .mul 131 91, .mul 89 178, .mul 179 160, .mul 151 180, .add 177 181, .mul 38 170, .add 182 183, .mul 14 7, .cst (1) (0), .sub 185 186]

noncomputable def outB : List Nat := [112, 123, 139, 144, 149, 157, 184, 187]

end PKW.F_w1.RJ
