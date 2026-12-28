import MixHoTM.V0Core

set_option autoImplicit false
set_option maxRecDepth 1000000

/-! # C7L.ChCO2T: body and outB of PK2.ChCO2TV1, light copy -/

namespace C7L.ChCO2T
open MixHoTM.V0

noncomputable def body : List Ins := [.mul 7 7, .mul 10 8, .mul 10 9, .cst (1) (0), .add 13 11, .add 13 12, .kmul 10 (0) (1), .sub 13 16, .sub 13 16, .mul 14 0, .add 13 16, .mul 19 20, .add 18 21, .mul 0 0, .add 23 0, .add 24 13, .mul 7 1, .sub 25 26, .mul 1 1, .neg 10, .mul 8 8, .mul 29 30, .kmul 8 (0) (2), .cst (2) (0), .sub 32 33, .mul 8 34, .add 31 35, .mul 10 36, .cst (0) (4), .add 8 38, .mul 8 39, .add 37 40, .sub 41 13, .mul 10 42, .kmul 8 (2) (0), .add 43 44, .cst (0) (2), .add 45 46, .mul 47 0, .kmul 10 (2) (0), .mul 49 8, .add 50 33, .mul 10 51, .kmul 8 (2) (0), .add 52 53, .add 48 54, .mul 55 0, .mul 8 8, .mul 57 8, .neg 58, .mul 9 9, .mul 60 9, .sub 59 61, .mul 10 62, .mul 8 8, .kmul 8 (0) (2), .cst (3) (0), .sub 65 66, .mul 64 67, .add 63 68, .mul 9 9, .kmul 9 (0) (-2), .sub 71 66, .mul 70 72, .add 69 73, .mul 10 74, .cst (0) (6), .add 8 76, .mul 8 77, .sub 78 66, .mul 8 79, .add 75 80, .sub 9 76, .mul 9 82, .sub 83 66, .mul 9 84, .add 81 85, .mul 10 86, .kmul 8 (3) (0), .add 88 76, .mul 8 89, .add 87 90, .kmul 9 (3) (0), .sub 92 76, .mul 9 93, .add 91 94, .sub 95 66, .mul 10 96, .kmul 8 (3) (0), .add 97 98, .kmul 9 (3) (0), .add 99 100, .sub 101 46, .add 56 102, .mul 103 0, .kmul 10 (2) (0), .mul 8 8, .mul 105 106, .kmul 8 (4) (0), .add 107 108, .mul 10 109, .mul 8 8, .kmul 111 (2) (0), .add 110 112, .add 113 33, .mul 10 114, .kmul 8 (4) (0), .add 115 116, .add 104 117, .mul 118 0, .add 28 119, .neg 10, .mul 121 8, .kmul 8 (0) (2), .sub 122 123, .sub 124 13, .mul 10 125, .add 126 8, .sub 127 46, .add 120 128, .mul 22 22, .mul 130 130, .mul 15 17, .mul 132 132, .mul 133 133, .mul 23 23, .mul 10 2, .add 13 136, .mul 10 3, .add 13 138, .mul 137 137, .mul 139 139, .mul 4 4, .mul 5 5, .mul 6 6, .mul 17 14, .mul 145 0, .mul 2 2, .mul 3 3, .kmul 14 (0) (2), .mul 149 0, .mul 22 3, .mul 146 2, .sub 151 152, .kmul 153 (3) (0), .add 150 154, .kmul 10 (3) (0), .mul 22 148, .mul 146 147, .sub 157 158, .mul 156 159, .add 155 160, .mul 10 10, .mul 22 148, .mul 163 3, .mul 146 147, .mul 165 2, .sub 164 166, .mul 162 167, .add 161 168, .sub 23 13, .mul 142 170, .mul 171 2, .mul 10 2, .add 33 173, .mul 172 174, .mul 23 140, .sub 175 176, .sub 130 133, .mul 143 178, .mul 179 3, .mul 10 3, .add 33 181, .mul 180 182, .mul 130 141, .sub 183 184, .mul 23 133, .sub 130 186, .mul 144 187, .sub 3 2, .mul 188 189, .add 3 2, .mul 10 191, .add 33 192, .mul 190 193, .mul 23 130, .mul 195 140, .mul 196 141, .sub 194 197, .mul 133 141, .mul 142 4, .mul 199 200, .sub 140 23, .mul 201 202, .mul 143 5, .mul 133 141, .sub 205 130, .mul 204 206, .mul 207 140, .sub 203 208, .mul 144 6, .mul 130 140, .mul 23 133, .mul 212 141, .sub 211 213, .mul 210 214, .sub 209 215]

noncomputable def outB : List Nat := [27, 129, 169, 177, 185, 198, 216]

end C7L.ChCO2T
