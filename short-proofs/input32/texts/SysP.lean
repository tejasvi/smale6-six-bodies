import GKit
noncomputable section

set_option autoImplicit false
set_option maxRecDepth 100000

/-! programs of the system Pos of the strip of INPUT 32, written by a program -/

namespace P32T

open PTM PT GK F7W

/-- the equations of the system Pos -/
def PosP (one : Int) : List Node :=
  [.fv 0, .fv 1, .fv 2, .fv 3, .fv 4, .fv 5, .fv 6, .fv 7, .fv 8, .fv 9, .fv 10, .fv 11, .fv 12, .fv 13, .fv 14, .pv 0, .pv 1, .pv 2, .pv 3, .pv 4, .pv 5, .pv 6, .pv 7,
  .pv 8, .pv 9, .pv 10, .pv 11, .pv 12, .pv 13, .pv 14, .cst one 0, .mul 16 16, .add 30 2, .sub 31 30, .add 32 18, .add 5 2, .add 6 2, .mul 37 34, .mul 38 22, .mul 2 2,
  .mul 2 2, .mul 8 8, .sub 1 3, .mul 8 8, .sub 1 5, .mul 11 11, .sub 1 6, .mul 11 11, .sub 1 8, .mul 45 45, .mul 46 1, .mul 46 46, .mul 47 1, .mul 47 47, .mul 48 1,
  .mul 48 48, .mul 49 1, .mul 49 49, .mul 49 49, .sub 9 42, .sub 8 43, .add 44 7, .sub 45 6, .sub 30 26, .add 30 26, .mul 49 5, .mul 56 1, .mul 64 8, .mul 58 1,
  .mul 49 49, .mul 49 49, .mul 53 39, .add 42 41, .mul 73 1, .smul 2 59, .sub 2 1, .mul 75 4, .sub 47 46, .sub 2 1, .mul 77 20, .mul 19 9, .sub 2 1, .mul 80 22,
  .mul 21 12, .sub 2 1, .mul 43 36, .sub 1 56, .mul 41 36, .sub 1 58, .mul 45 36, .sub 1 60, .mul 43 36, .sub 1 62, .mul 69 30, .add 71 1, .mul 38 1, .sub 1 66,
  .mul 73 33, .add 75 1, .mul 41 1, .sub 1 70, .mul 91 69, .mul 80 1, .sub 1 73, .add 84 74, .mul 94 1, .add 76 43, .mul 41 1, .add 78 44, .mul 41 1, .add 3 1,
  .mul 42 1, .add 7 1, .add 92 83, .mul 102 1, .mul 52 49, .mul 52 48, .add 2 1, .sub 105 1, .mul 49 1, .add 6 1, .mul 113 55, .mul 113 54, .mul 97 2, .mul 97 2,
  .add 2 1, .mul 98 5, .mul 98 5, .add 2 1, .mul 116 110, .mul 110 1, .mul 117 111, .add 2 1, .add 122 1, .add 122 9, .sub 2 1, .mul 123 116, .add 126 1, .mul 124 113,
  .add 127 1, .add 12 1, .sub 4 1]
def PosO : List Nat := [75, 78, 81, 84, 86, 88, 90, 92, 96, 100, 103, 112, 120, 135, 141]

/-- the Jacobian: `diffP one 15 (PosP one)` -/
def PosJP (one : Int) : List Node :=
  [.cst one 0, .cst 0 0, .fv 0, .fv 1, .fv 2, .fv 3, .fv 4, .fv 5, .fv 6, .fv 7, .fv 8, .fv 9, .fv 10, .fv 11, .fv 12, .fv 13, .fv 14, .pv 0, .pv 1, .pv 2, .pv 3, .pv 4,
  .pv 5, .pv 6, .pv 7, .pv 8, .pv 9, .pv 10, .pv 11, .pv 12, .pv 13, .pv 14, .cst one 0, .mul 16 16, .add 30 2, .sub 31 30, .neg 36, .add 33 19, .add 6 3, .add 7 2,
  .mul 38 35, .mul 41 36, .mul 40 42, .mul 41 25, .mul 44 26, .mul 5 5, .mul 5 6, .mul 7 6, .add 2 1, .mul 7 9, .mul 10 8, .add 2 1, .mul 9 9, .mul 9 10, .mul 11 10,
  .add 2 1, .mul 21 21, .mul 57 22, .mul 23 58, .add 2 1, .mul 24 25, .mul 26 25, .add 2 1, .sub 7 18, .neg 16, .sub 3 14, .mul 28 28, .mul 67 29, .mul 30 68, .add 2 1,
  .mul 34 32, .mul 33 35, .add 2 1, .sub 7 28, .neg 26, .sub 3 24, .mul 39 39, .mul 77 40, .mul 41 78, .add 2 1, .sub 4 28, .neg 26, .mul 43 43, .mul 83 44, .mul 45 84,
  .add 2 1, .sub 4 34, .neg 32, .mul 82 82, .mul 89 83, .mul 84 90, .add 2 1, .mul 86 4, .mul 93 5, .mul 88 3, .add 2 1, .mul 89 89, .mul 97 90, .mul 91 98, .add 2 1,
  .mul 93 4, .mul 101 5, .mul 95 3, .add 2 1, .mul 96 96, .mul 105 97, .mul 98 106, .add 2 1, .mul 100 4, .mul 109 5, .mul 102 3, .add 2 1, .mul 103 103, .mul 113 104,
  .mul 105 114, .add 2 1, .mul 107 4, .mul 117 5, .mul 109 3, .add 2 1, .mul 110 110, .mul 121 111, .mul 112 122, .add 2 1, .mul 113 113, .mul 125 114, .mul 115 126,
  .add 2 1, .sub 36 109, .sub 29 110, .add 111 22, .sub 112 15, .neg 13, .sub 98 93, .neg 93, .sub 99 93, .add 99 93, .mul 119 8, .mul 120 35, .mul 127 2, .mul 128 2,
  .mul 141 4, .mul 137 14, .mul 143 15, .mul 139 49, .mul 133 3, .mul 134 3, .mul 135 3, .mul 148 6, .mul 127 127, .mul 127 127, .mul 131 117, .mul 132 152,
  .add 121 120, .mul 152 1, .mul 155 2, .smul 2 139, .sub 3 1, .mul 155 5, .mul 159 6, .sub 128 127, .sub 3 1, .mul 158 34, .mul 163 35, .mul 160 69, .mul 35 14,
  .mul 36 14, .mul 56 16, .sub 6 3, .sub 6 3, .neg 3, .mul 167 42, .mul 172 43, .mul 169 70, .mul 43 23, .mul 44 23, .mul 44 25, .sub 6 3, .sub 6 3, .neg 3, .mul 117 92,
  .mul 117 93, .mul 123 94, .mul 118 95, .mul 121 93, .sub 5 153, .mul 106 90, .mul 106 91, .mul 109 92, .mul 109 90, .sub 4 158, .mul 118 87, .mul 118 88, .mul 124 89,
  .mul 119 90, .mul 122 88, .sub 5 164, .mul 111 85, .mul 111 86, .mul 114 87, .mul 114 85, .sub 4 169, .mul 176 69, .mul 177 69, .mul 178 204, .mul 179 70, .add 181 4,
  .mul 87 1, .mul 88 5, .mul 89 5, .mul 90 5, .mul 88 5, .sub 5 180, .mul 187 77, .mul 188 170, .mul 189 215, .add 191 3, .mul 93 1, .mul 94 4, .mul 95 4, .mul 93 4,
  .sub 4 189, .mul 210 188, .mul 211 223, .mul 224 190, .mul 201 3, .mul 202 3, .mul 203 3, .sub 3 196, .add 207 197, .mul 217 1, .mul 231 2, .add 200 99, .mul 94 1,
  .mul 95 100, .mul 96 235, .mul 97 101, .mul 97 5, .mul 97 6, .add 207 103, .mul 95 1, .mul 96 197, .mul 97 242, .mul 97 4, .mul 97 5, .mul 97 6, .add 13 6, .add 13 6,
  .add 13 6, .add 13 6, .add 12 5, .mul 102 5, .mul 103 5, .mul 104 5, .mul 105 5, .mul 106 11, .mul 107 19, .mul 108 7, .add 28 7, .add 236 227, .mul 246 1, .mul 261 2,
  .mul 129 123, .mul 129 124, .mul 264 125, .mul 130 126, .mul 133 126, .mul 134 126, .mul 132 123, .mul 225 124, .mul 270 125, .mul 135 125, .mul 136 125, .mul 137 125,
  .add 12 6, .add 12 6, .add 12 6, .add 12 6, .add 11 5, .sub 264 5, .neg 5, .neg 5, .neg 5, .neg 11, .neg 18, .neg 7, .mul 136 7, .mul 137 7, .mul 138 7, .mul 139 7,
  .mul 140 7, .mul 141 7, .mul 142 7, .mul 143 293, .add 34 8, .mul 285 156, .mul 286 156, .mul 297 158, .mul 288 157, .mul 288 154, .mul 289 154, .mul 290 154,
  .mul 302 157, .mul 292 155, .mul 276 9, .mul 277 9, .mul 278 9, .mul 279 9, .mul 279 9, .mul 280 9, .mul 281 9, .mul 282 9, .mul 283 9, .add 9 5, .add 7 2,
  .mul 285 20, .mul 286 20, .mul 287 20, .mul 288 20, .mul 288 20, .mul 289 20, .mul 290 20, .mul 291 20, .mul 292 20, .add 9 5, .add 7 2, .mul 311 305, .mul 327 306,
  .mul 306 2, .mul 307 2, .mul 314 308, .mul 331 309, .add 4 2, .add 320 1, .add 320 21, .sub 2 1, .neg 27, .neg 27, .neg 33, .neg 33, .neg 29, .neg 27, .neg 342,
  .mul 328 321, .mul 344 322, .add 332 2, .mul 330 319, .mul 347 320, .add 334 2, .add 25 1, .sub 5 1, .neg 31, .neg 31, .neg 37, .neg 37, .neg 33, .neg 31, .neg 357,
  .neg 11]
def PosJO : List (List Nat) := [[155, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 159, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 169, 1, 164, 1, 170, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 178, 1, 1, 173, 1, 179, 1, 1, 1, 1, 1, 1, 1], [181, 1, 182, 183, 184, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [187, 1, 188, 1, 1, 189, 1, 1, 1, 1, 1, 1, 1, 1, 1], [192, 1, 193, 194, 1, 1, 195, 1, 1, 1, 1, 1, 1, 1, 1], [198, 1, 199, 1, 1, 1, 1, 200, 1, 1, 1, 1, 1, 1, 1], [208, 1, 209, 210, 1, 1, 1, 1, 211, 1, 1, 1, 1, 1, 1], [218, 1, 219, 1, 1, 1, 1, 1, 1, 220, 1, 1, 1, 1, 1], [1, 1, 226, 1, 1, 1, 1, 1, 1, 1, 227, 1, 1, 1, 1], [252, 1, 253, 254, 255, 256, 1, 1, 1, 1, 257, 231, 1, 1, 1], [287, 1, 288, 289, 290, 291, 1, 1, 1, 1, 292, 1, 261, 293, 1], [1, 1, 1, 336, 337, 338, 1, 1, 339, 340, 341, 0, 342, 329, 331], [1, 1, 1, 351, 352, 353, 1, 1, 354, 355, 356, 0, 357, 344, 358]]

theorem PosJP_eq (one : Int) : (diffP one 15 (PosP one)).1 = PosJP one := by krefl
theorem PosJO_eq (one : Int) : jacOut (diffP one 15 (PosP one)).2 PosO 15 = PosJO := by krefl

def PosS : Sys := ⟨15, PosP, PosO, PosJP, PosJO⟩
theorem PosS_ok : PosS.Ok 2 := ⟨PosJP_eq, PosJO_eq, fun _ => rfl, fun _ => rfl⟩

/-- output program `out` -/
def PosOutP (one : Int) : List Node :=
  [.fv 0, .fv 2, .fv 3, .fv 4, .fv 5, .fv 6, .fv 8, .fv 9, .fv 10, .fv 11, .fv 12, .fv 13, .fv 14, .pv 1, .pv 2, .pv 13, .pv 14, .cst one 0, .add 17 1, .sub 18 17,
  .add 19 7, .mul 21 19, .mul 22 9, .add 21 10, .mul 21 21, .mul 22 1, .mul 22 22, .mul 23 1, .mul 23 23, .mul 24 1, .sub 5 16, .sub 4 17, .add 18 3, .sub 14 12,
  .add 14 12, .mul 22 4, .mul 28 1, .mul 35 7, .mul 30 1, .mul 6 3, .mul 6 2, .add 2 1, .sub 31 1, .mul 37 7, .mul 37 6, .mul 30 2, .mul 30 2, .add 2 1, .mul 25 25,
  .mul 26 1, .mul 18 1, .mul 20 1, .mul 44 1, .mul 35 1, .neg 1, .mul 44 7, .mul 44 8, .mul 48 9, .mul 48 10, .mul 45 10, .mul 18 12, .add 50 25, .add 24 1, .mul 15 1,
  .add 54 17, .mul 17 1, .mul 30 18, .mul 29 19]
def PosOutO : List Nat := [54, 55, 56, 57, 58, 59, 60, 63, 65, 66, 67]

end P32T
