import MixHoTM.V0Core

set_option autoImplicit false
set_option maxRecDepth 1000000

/-! # BA2RL.ChWHH: body and outB of PK2.ChartWHHV1, light copy (light_chart_v1.py); NX = 11 -/

namespace BA2RL.ChWHH
open MixHoTM.V0

noncomputable def body : List Ins := [.mul 11 11, .mul 14 11, .mul 14 14, .mul 15 15, .add 12 15, .cst (1) (0), .sub 19 18, .mul 20 20, .mul 21 20, .mul 22 22, .cst (3) (0), .add 24 0, .mul 0 25, .add 24 26, .mul 0 27, .cst (2) (0), .add 29 0, .mul 0 30, .add 19 28, .add 19 31, .mul 1 1, .mul 34 1, .mul 2 2, .mul 36 2, .mul 22 37, .mul 3 5, .mul 13 3, .mul 17 6, .sub 19 41, .sub 42 4, .add 19 20, .add 44 28, .mul 22 7, .mul 17 38, .mul 16 34, .mul 35 3, .mul 18 28, .mul 12 45, .sub 50 51, .add 19 20, .mul 18 53, .add 52 54, .mul 45 9, .mul 15 56, .add 55 57, .mul 11 58, .add 19 20, .mul 18 60, .add 61 31, .mul 21 10, .sub 62 63, .mul 1 64, .sub 59 65, .mul 20 28, .sub 31 67, .sub 68 48, .add 69 17, .sub 35 15, .mul 20 71, .sub 70 72, .kmul 18 (2) (0), .sub 74 12, .add 75 20, .mul 12 76, .add 73 77, .mul 10 32, .mul 20 79, .mul 48 9, .add 80 81, .mul 10 35, .mul 20 83, .add 82 84, .sub 78 85, .sub 35 15, .sub 87 28, .sub 88 12, .mul 38 40, .add 89 90, .mul 8 66, .mul 40 39, .mul 33 93, .mul 2 94, .mul 20 95, .sub 92 96, .mul 8 86, .mul 2 34, .mul 40 43, .mul 33 100, .mul 99 101, .add 98 102, .mul 35 43, .mul 20 39, .add 104 105, .mul 40 4, .mul 38 107, .kmul 108 (2) (0), .sub 106 109, .mul 33 110, .mul 22 36, .add 19 9, .mul 16 113, .mul 20 1, .add 19 10, .mul 115 116, .add 114 117, .mul 8 118, .mul 112 119, .sub 111 120, .mul 7 35, .sub 122 38, .add 19 7, .mul 8 124, .add 19 7, .mul 8 126, .mul 125 127, .mul 8 128, .sub 129 19, .add 24 9, .mul 9 131, .add 24 132, .mul 9 133, .sub 32 47, .sub 32 47, .mul 135 136, .mul 134 137, .mul 32 47, .kmul 139 (2) (0), .sub 138 140, .mul 47 47, .add 141 142, .mul 32 32, .add 29 7, .mul 7 145, .mul 144 146, .sub 143 147, .add 24 10, .mul 10 149, .add 24 150, .mul 10 151, .sub 32 46, .sub 32 46, .mul 153 154, .mul 152 155, .mul 32 46, .kmul 157 (2) (0), .sub 156 158, .mul 46 46, .add 159 160, .mul 32 32, .add 29 7, .mul 7 163, .mul 162 164, .sub 161 165, .mul 32 3, .sub 22 167, .mul 4 168, .mul 32 3, .sub 22 170, .mul 4 171, .mul 169 172, .mul 4 173, .sub 174 23, .mul 4 4, .kmul 176 (3) (0), .kmul 4 (3) (0), .add 178 39, .mul 39 179, .add 177 180, .mul 5 181, .add 19 3, .add 19 3, .mul 183 184, .mul 182 185, .mul 23 186, .mul 4 4, .mul 188 4, .add 22 32, .kmul 22 (2) (0), .sub 22 32, .mul 3 192, .add 191 193, .mul 190 194, .mul 189 195, .add 187 196, .mul 42 42, .mul 198 42, .kmul 22 (2) (0), .mul 17 49, .add 200 201, .mul 49 202, .mul 199 203, .mul 17 6, .mul 17 6, .sub 24 206, .mul 205 207, .sub 24 208, .mul 6 209, .mul 23 210, .sub 204 211]

noncomputable def outB : List Nat := [91, 97, 103, 121, 123, 130, 148, 166, 175, 197, 212]

end BA2RL.ChWHH
