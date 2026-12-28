import MixHoTM.V0Core

set_option autoImplicit false
set_option maxRecDepth 1000000

/-! # C7L.ChCO1T: body and outB of PK2.ChCO1TV1, light copy -/

namespace C7L.ChCO1T
open MixHoTM.V0

noncomputable def body : List Ins := [.mul 7 7, .mul 10 8, .mul 10 9, .cst (1) (0), .add 13 11, .add 13 12, .kmul 10 (0) (1), .sub 13 16, .add 13 16, .mul 14 0, .sub 13 16, .mul 19 20, .add 18 21, .mul 0 0, .add 23 0, .add 24 13, .mul 7 1, .sub 25 26, .mul 1 1, .neg 10, .mul 8 8, .mul 29 30, .kmul 8 (0) (-2), .cst (2) (0), .sub 32 33, .mul 8 34, .add 31 35, .mul 10 36, .cst (0) (4), .sub 8 38, .mul 8 39, .add 37 40, .sub 41 13, .mul 10 42, .kmul 8 (2) (0), .add 43 44, .cst (0) (2), .sub 45 46, .mul 47 0, .kmul 10 (2) (0), .mul 49 8, .add 50 33, .mul 10 51, .kmul 8 (2) (0), .add 52 53, .add 48 54, .mul 55 0, .mul 8 8, .mul 57 8, .neg 58, .mul 9 9, .mul 60 9, .sub 59 61, .mul 10 62, .mul 8 8, .kmul 8 (0) (-2), .cst (3) (0), .sub 65 66, .mul 64 67, .add 63 68, .mul 9 9, .kmul 9 (0) (-2), .sub 71 66, .mul 70 72, .add 69 73, .mul 10 74, .cst (0) (6), .sub 8 76, .mul 8 77, .sub 78 66, .mul 8 79, .add 75 80, .sub 9 76, .mul 9 82, .sub 83 66, .mul 9 84, .add 81 85, .mul 10 86, .kmul 8 (3) (0), .sub 88 76, .mul 8 89, .add 87 90, .kmul 9 (3) (0), .sub 92 76, .mul 9 93, .add 91 94, .sub 95 66, .mul 10 96, .kmul 8 (3) (0), .add 97 98, .kmul 9 (3) (0), .add 99 100, .sub 101 46, .add 56 102, .mul 103 0, .kmul 10 (2) (0), .mul 8 8, .mul 105 106, .kmul 8 (4) (0), .add 107 108, .mul 10 109, .mul 8 8, .kmul 111 (2) (0), .add 110 112, .add 113 33, .mul 10 114, .kmul 8 (4) (0), .add 115 116, .add 104 117, .mul 118 0, .add 28 119, .neg 10, .mul 121 8, .kmul 8 (0) (2), .add 122 123, .sub 124 13, .mul 10 125, .add 126 8, .add 127 46, .add 120 128, .mul 22 22, .mul 130 130, .mul 15 17, .mul 132 132, .mul 133 133, .mul 23 23, .mul 10 2, .add 13 136, .mul 10 3, .add 13 138, .mul 137 137, .mul 139 139, .mul 4 4, .mul 5 5, .mul 6 6, .mul 17 14, .mul 145 0, .mul 2 2, .mul 3 3, .mul 22 3, .mul 146 2, .sub 149 150, .kmul 151 (3) (0), .add 46 152, .kmul 10 (3) (0), .mul 22 148, .mul 146 147, .sub 155 156, .mul 154 157, .add 153 158, .mul 10 10, .mul 22 148, .mul 161 3, .mul 146 147, .mul 163 2, .sub 162 164, .mul 160 165, .add 159 166, .sub 23 13, .mul 142 168, .mul 169 2, .mul 10 2, .add 33 171, .mul 170 172, .mul 23 140, .sub 173 174, .sub 130 133, .mul 143 176, .mul 177 3, .mul 10 3, .add 33 179, .mul 178 180, .mul 130 141, .sub 181 182, .mul 23 133, .sub 130 184, .mul 144 185, .sub 3 2, .mul 186 187, .add 3 2, .mul 10 189, .add 33 190, .mul 188 191, .mul 23 130, .mul 193 140, .mul 194 141, .sub 192 195, .mul 133 141, .mul 142 4, .mul 197 198, .sub 140 23, .mul 199 200, .mul 143 5, .mul 133 141, .sub 203 130, .mul 202 204, .mul 205 140, .sub 201 206, .mul 144 6, .mul 130 140, .mul 23 133, .mul 210 141, .sub 209 211, .mul 208 212, .sub 207 213]

noncomputable def outB : List Nat := [27, 129, 167, 175, 183, 196, 214]

end C7L.ChCO1T
