import MixHoTM.V0Core

set_option autoImplicit false
set_option maxRecDepth 1000000

/-! # BA2RL.ChE3W: body and outB of PK2.ChartE3WV1, light copy (light_chart_v1.py); NX = 11 -/

namespace BA2RL.ChE3W
open MixHoTM.V0

noncomputable def body : List Ins := [.mul 11 11, .mul 14 11, .mul 15 15, .add 12 15, .cst (1) (0), .sub 18 17, .mul 19 19, .mul 20 19, .mul 21 21, .cst (3) (0), .add 23 0, .mul 0 24, .add 23 25, .mul 0 26, .cst (2) (0), .add 28 0, .mul 0 29, .kmul 14 (3) (0), .kmul 11 (3) (0), .add 32 1, .mul 1 33, .add 31 34, .mul 1 35, .kmul 11 (2) (0), .add 37 1, .mul 1 38, .mul 14 14, .add 18 27, .add 18 30, .add 15 36, .add 11 1, .mul 2 2, .mul 45 2, .mul 21 46, .mul 47 16, .mul 16 43, .mul 3 5, .sub 6 4, .add 18 19, .add 52 27, .mul 13 3, .mul 21 7, .mul 17 27, .mul 12 53, .sub 56 57, .sub 58 30, .mul 53 9, .mul 15 60, .add 59 61, .mul 11 62, .add 18 19, .mul 17 64, .add 65 30, .mul 66 1, .sub 63 67, .mul 44 10, .mul 20 69, .add 68 70, .mul 19 27, .sub 30 72, .mul 40 39, .sub 73 74, .mul 19 36, .sub 75 76, .kmul 17 (2) (0), .sub 78 12, .add 79 19, .mul 12 80, .add 77 81, .mul 10 41, .mul 19 83, .mul 40 39, .add 16 85, .mul 9 86, .add 84 87, .mul 10 43, .mul 19 89, .add 88 90, .sub 82 91, .sub 36 27, .sub 93 12, .mul 47 54, .add 94 95, .mul 8 71, .mul 54 50, .mul 42 98, .mul 2 99, .mul 19 100, .sub 97 101, .mul 8 92, .add 14 39, .mul 2 104, .mul 54 51, .mul 42 106, .mul 105 107, .add 103 108, .mul 43 51, .mul 19 50, .add 110 111, .mul 54 4, .mul 47 113, .kmul 114 (2) (0), .sub 112 115, .mul 42 116, .add 18 9, .mul 15 118, .mul 11 119, .add 18 10, .mul 44 121, .mul 19 122, .add 120 123, .mul 8 124, .mul 45 125, .mul 21 126, .sub 117 127, .mul 7 43, .sub 129 47, .add 18 7, .mul 8 131, .add 18 7, .mul 8 133, .mul 132 134, .mul 8 135, .sub 136 18, .add 23 9, .mul 9 138, .add 23 139, .mul 9 140, .sub 41 48, .sub 41 48, .mul 142 143, .mul 141 144, .mul 41 48, .kmul 146 (2) (0), .sub 145 147, .mul 48 48, .add 148 149, .mul 41 41, .add 28 7, .mul 7 152, .mul 151 153, .sub 150 154, .add 23 10, .mul 10 156, .add 23 157, .mul 10 158, .sub 41 55, .sub 41 55, .mul 160 161, .mul 159 162, .mul 41 55, .kmul 164 (2) (0), .sub 163 165, .mul 55 55, .add 166 167, .mul 41 41, .add 28 7, .mul 7 170, .mul 169 171, .sub 168 172, .mul 41 3, .sub 21 174, .mul 4 175, .mul 41 3, .sub 21 177, .mul 4 178, .mul 176 179, .mul 4 180, .sub 181 22, .mul 4 4, .kmul 183 (3) (0), .kmul 4 (3) (0), .add 185 50, .mul 50 186, .add 184 187, .mul 5 188, .add 18 3, .add 18 3, .mul 190 191, .mul 189 192, .mul 22 193, .mul 4 4, .mul 195 4, .add 21 41, .kmul 21 (2) (0), .sub 21 41, .mul 3 199, .add 198 200, .mul 197 201, .mul 196 202, .add 194 203, .mul 49 3, .add 21 205, .mul 6 206, .mul 49 3, .add 21 208, .mul 6 209, .mul 207 210, .mul 6 211, .sub 212 22]

noncomputable def outB : List Nat := [96, 102, 109, 128, 130, 137, 155, 173, 182, 204, 213]

end BA2RL.ChE3W
