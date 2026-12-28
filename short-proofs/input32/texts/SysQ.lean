import GKit
noncomputable section

set_option autoImplicit false
set_option maxRecDepth 100000

/-! programs of the system PosY of the strip of INPUT 32, written by a program -/

namespace P32T

open PTM PT GK F7W

/-- the equations of the system PosY -/
def PsyP (one : Int) : List Node :=
  [.fv 0, .fv 1, .fv 2, .fv 3, .fv 4, .fv 5, .fv 6, .fv 7, .fv 8, .fv 9, .fv 10, .fv 11, .fv 12, .fv 13, .fv 14, .pv 0, .pv 1, .pv 2, .pv 3, .pv 4, .pv 5, .pv 6, .pv 7,
  .pv 8, .pv 9, .pv 10, .pv 13, .pv 14, .pv 15, .pv 16, .mul 15 14, .mul 16 16, .cst one 0, .mul 32 32, .mul 33 1, .mul 18 1, .add 4 1, .mul 19 3, .add 6 1, .mul 20 5,
  .add 8 1, .mul 21 7, .add 10 1, .mul 22 9, .add 12 1, .mul 23 11, .add 14 1, .mul 24 13, .add 16 1, .cst (PT.imul 2 one) 0, .mul 26 16, .add 2 1, .mul 27 18,
  .add 21 1, .mul 54 54, .add 53 23, .sub 54 53, .add 55 26, .add 26 2, .add 27 2, .mul 57 30, .mul 31 30, .mul 2 2, .mul 2 2, .mul 8 8, .sub 1 3, .mul 8 8, .sub 1 5,
  .mul 11 11, .sub 1 6, .mul 11 11, .sub 1 8, .mul 68 68, .mul 69 1, .mul 69 69, .mul 70 1, .mul 70 70, .mul 71 1, .mul 71 71, .mul 72 1, .mul 72 72, .mul 72 72,
  .sub 9 46, .sub 8 47, .add 48 7, .sub 49 6, .sub 30 26, .add 30 26, .mul 57 5, .mul 79 1, .mul 87 8, .mul 81 1, .mul 50 50, .mul 49 49, .mul 56 39, .add 63 41,
  .mul 66 1, .smul 2 97, .sub 2 1, .mul 98 4, .sub 68 46, .sub 2 1, .mul 100 20, .mul 19 9, .sub 2 1, .mul 103 22, .mul 21 12, .sub 2 1, .mul 43 36, .sub 1 77,
  .mul 41 36, .sub 1 79, .mul 45 36, .sub 1 81, .mul 43 36, .sub 1 83, .mul 65 30, .add 69 1, .mul 38 1, .sub 1 87, .mul 69 33, .add 73 1, .mul 41 1, .sub 1 91,
  .mul 114 69, .mul 79 1, .sub 1 94, .add 95 85, .mul 117 1, .add 97 43, .mul 41 1, .add 99 44, .mul 41 1, .add 3 1, .mul 42 1, .add 7 1, .add 104 92, .mul 125 1,
  .mul 52 49, .mul 52 48, .add 2 1, .sub 128 1, .mul 49 1, .add 6 1, .mul 136 55, .mul 136 54, .mul 120 2, .mul 120 2, .add 2 1, .mul 121 5, .mul 121 5, .add 2 1,
  .mul 139 112, .mul 111 1, .mul 140 112, .add 2 1, .add 145 1, .add 145 9, .sub 2 1, .mul 146 117, .add 149 1, .mul 147 108, .add 150 1, .add 12 1, .sub 4 1]
def PsyO : List Nat := [98, 101, 104, 107, 109, 111, 113, 115, 119, 123, 126, 135, 143, 158, 164]

/-- the Jacobian: `diffP one 15 (PsyP one)` -/
def PsyJP (one : Int) : List Node :=
  [.cst one 0, .cst 0 0, .fv 0, .fv 1, .fv 2, .fv 3, .fv 4, .fv 5, .fv 6, .fv 7, .fv 8, .fv 9, .fv 10, .fv 11, .fv 12, .fv 13, .fv 14, .pv 0, .pv 1, .pv 2, .pv 3, .pv 4,
  .pv 5, .pv 6, .pv 7, .pv 8, .pv 9, .pv 10, .pv 13, .pv 14, .pv 15, .pv 16, .mul 15 14, .mul 16 16, .cst one 0, .mul 32 32, .mul 36 33, .mul 34 37, .add 2 1, .mul 36 4,
  .mul 40 5, .mul 38 3, .add 2 1, .mul 24 4, .mul 25 2, .add 11 2, .mul 26 7, .mul 27 5, .add 14 2, .mul 28 10, .mul 29 8, .add 17 2, .mul 30 13, .mul 31 11, .add 20 2,
  .mul 32 16, .mul 33 14, .add 23 2, .mul 34 19, .mul 35 17, .add 26 2, .mul 36 22, .mul 37 20, .add 29 2, .cst (PT.imul 2 one) 0, .mul 39 26, .mul 40 24, .add 3 2,
  .mul 41 29, .mul 42 27, .add 36 2, .mul 69 69, .mul 72 70, .mul 71 73, .add 2 1, .add 71 41, .sub 72 71, .neg 77, .add 74 45, .add 45 3, .add 46 2, .mul 76 49,
  .mul 82 50, .mul 51 50, .mul 3 3, .mul 3 4, .mul 5 4, .add 2 1, .mul 5 5, .mul 13 13, .mul 90 14, .mul 15 91, .add 2 1, .mul 16 17, .mul 18 17, .add 2 1, .sub 7 12,
  .sub 2 10, .mul 19 19, .mul 99 20, .mul 21 100, .add 2 1, .mul 25 23, .mul 24 26, .add 2 1, .sub 7 21, .sub 2 19, .mul 29 29, .mul 108 30, .mul 31 109, .add 2 1,
  .sub 4 23, .mul 32 32, .mul 113 33, .mul 34 114, .add 2 1, .sub 4 28, .mul 111 111, .mul 118 112, .mul 113 119, .add 2 1, .mul 115 4, .mul 122 5, .mul 117 3, .add 2 1,
  .mul 118 118, .mul 126 119, .mul 120 127, .add 2 1, .mul 122 4, .mul 130 5, .mul 124 3, .add 2 1, .mul 125 125, .mul 134 126, .mul 127 135, .add 2 1, .mul 129 4,
  .mul 138 5, .mul 131 3, .add 2 1, .mul 132 132, .mul 142 133, .mul 134 143, .add 2 1, .mul 136 4, .mul 146 5, .mul 138 3, .add 2 1, .mul 139 139, .mul 150 140,
  .mul 141 151, .add 2 1, .mul 142 142, .mul 154 143, .mul 144 155, .add 2 1, .sub 36 112, .neg 114, .sub 30 114, .neg 116, .add 116 24, .sub 117 17, .neg 15,
  .sub 88 83, .sub 88 83, .add 88 83, .mul 134 8, .mul 135 8, .mul 136 37, .mul 158 3, .mul 159 3, .mul 160 3, .mul 173 6, .mul 169 17, .mul 170 17, .mul 176 19,
  .mul 172 53, .mul 166 4, .mul 167 4, .mul 168 4, .mul 169 4, .mul 182 8, .mul 129 129, .mul 131 130, .mul 131 132, .add 2 1, .mul 130 130, .mul 132 131, .mul 132 133,
  .add 2 1, .mul 143 116, .mul 145 117, .mul 145 193, .add 160 123, .mul 163 1, .mul 164 122, .smul 2 195, .smul 2 198, .sub 4 2, .sub 4 2, .mul 198 7, .mul 199 128,
  .mul 203 9, .sub 170 133, .neg 131, .sub 5 2, .sub 5 2, .mul 204 51, .mul 205 51, .mul 210 53, .mul 207 87, .mul 51 21, .mul 169 22, .mul 53 22, .add 2 1, .mul 55 23,
  .mul 77 26, .sub 10 6, .sub 10 4, .sub 10 4, .neg 4, .mul 218 63, .mul 219 63, .mul 224 65, .mul 221 93, .mul 64 35, .mul 183 36, .mul 66 36, .add 2 1, .mul 68 37,
  .mul 68 40, .sub 10 6, .sub 10 4, .sub 10 4, .neg 4, .mul 140 119, .mul 145 120, .mul 141 121, .mul 143 119, .sub 4 206, .mul 130 116, .mul 132 117, .mul 132 115,
  .sub 3 210, .mul 140 112, .mul 145 113, .mul 141 114, .mul 143 112, .sub 4 215, .mul 134 109, .mul 136 110, .mul 136 108, .sub 3 219, .mul 187 90, .mul 189 91,
  .mul 189 256, .mul 190 92, .add 195 4, .add 197 4, .mul 111 2, .mul 112 2, .mul 113 6, .mul 114 6, .mul 112 6, .sub 5 231, .mul 199 100, .mul 201 101, .mul 201 268,
  .add 206 3, .add 208 3, .mul 118 2, .mul 119 2, .mul 120 5, .mul 118 5, .sub 4 241, .mul 264 201, .mul 265 277, .mul 278 203, .mul 219 3, .mul 221 4, .mul 221 4,
  .mul 222 4, .sub 4 249, .add 250 230, .mul 272 1, .mul 273 233, .mul 287 3, .add 254 124, .mul 119 1, .mul 119 2, .mul 121 291, .mul 122 127, .mul 121 5, .mul 121 6,
  .add 261 129, .mul 118 1, .mul 118 2, .mul 120 298, .mul 119 4, .mul 119 5, .mul 119 6, .add 13 6, .add 13 6, .add 13 6, .add 13 6, .add 12 5, .mul 124 5, .mul 122 6,
  .mul 126 6, .add 2 1, .mul 128 7, .mul 129 7, .mul 130 13, .mul 131 21, .mul 132 9, .add 31 9, .add 31 7, .add 284 261, .mul 305 1, .mul 306 264, .mul 321 3,
  .mul 158 152, .mul 159 152, .mul 324 154, .mul 160 155, .mul 162 154, .mul 163 154, .mul 162 150, .mul 163 150, .mul 330 152, .mul 165 151, .mul 166 151, .mul 167 151,
  .add 12 6, .add 12 6, .add 12 6, .add 12 6, .add 11 5, .sub 324 5, .neg 5, .neg 5, .neg 5, .neg 11, .neg 18, .neg 7, .mul 159 7, .mul 157 8, .mul 161 8, .add 2 1,
  .mul 163 9, .mul 164 9, .mul 165 9, .mul 166 9, .mul 167 9, .mul 168 355, .add 37 10, .add 37 8, .mul 348 188, .mul 349 188, .mul 350 188, .mul 361 191, .mul 352 189,
  .mul 352 185, .mul 353 185, .mul 354 185, .mul 355 185, .mul 367 189, .mul 357 186, .mul 341 11, .mul 342 11, .mul 343 11, .mul 344 11, .mul 345 11, .mul 345 11,
  .mul 346 11, .mul 347 11, .mul 348 11, .mul 349 11, .mul 350 11, .add 11 6, .add 11 6, .add 9 3, .mul 353 25, .mul 354 25, .mul 355 25, .mul 356 25, .mul 357 25,
  .mul 357 25, .mul 358 25, .mul 359 25, .mul 360 25, .mul 361 25, .mul 362 25, .add 11 6, .add 11 6, .add 9 3, .mul 382 346, .mul 383 348, .mul 399 348, .mul 346 3,
  .mul 348 4, .mul 348 4, .add 2 1, .mul 350 5, .mul 389 351, .mul 390 353, .mul 407 353, .add 8 3, .add 6 3, .add 397 2, .add 397 31, .sub 2 1, .sub 4 32, .neg 38,
  .neg 38, .neg 45, .neg 45, .neg 40, .neg 37, .neg 420, .mul 406 367, .mul 407 369, .mul 423 369, .add 411 3, .mul 409 355, .mul 410 357, .mul 427 357, .add 414 3,
  .add 35 1, .add 35 4, .sub 7 2, .sub 10 2, .neg 43, .neg 43, .neg 50, .neg 50, .neg 45, .neg 42, .neg 439, .neg 13]
def PsyJO : List (List Nat) := [[200, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [207, 203, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 219, 220, 1, 211, 1, 221, 1, 1, 1, 1, 1, 1, 1, 1], [1, 233, 234, 1, 1, 225, 1, 235, 1, 1, 1, 1, 1, 1, 1], [1, 1, 237, 238, 239, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 242, 1, 1, 243, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 246, 247, 1, 1, 248, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 251, 1, 1, 1, 1, 252, 1, 1, 1, 1, 1, 1, 1], [1, 261, 262, 263, 1, 1, 1, 1, 264, 1, 1, 1, 1, 1, 1], [1, 272, 273, 1, 1, 1, 1, 1, 1, 274, 1, 1, 1, 1, 1], [1, 280, 281, 1, 1, 1, 1, 1, 1, 1, 282, 1, 1, 1, 1], [1, 317, 311, 312, 313, 314, 1, 1, 1, 1, 315, 287, 1, 1, 1], [1, 357, 350, 351, 352, 353, 1, 1, 1, 1, 354, 1, 321, 355, 1], [1, 413, 1, 414, 415, 416, 1, 1, 417, 418, 419, 0, 420, 404, 407], [1, 432, 1, 433, 434, 435, 1, 1, 436, 437, 438, 0, 439, 423, 440]]

theorem PsyJP_eq (one : Int) : (diffP one 15 (PsyP one)).1 = PsyJP one := by krefl
theorem PsyJO_eq (one : Int) : jacOut (diffP one 15 (PsyP one)).2 PsyO 15 = PsyJO := by krefl

def PsyS : Sys := ⟨15, PsyP, PsyO, PsyJP, PsyJO⟩
theorem PsyS_ok : PsyS.Ok 2 := ⟨PsyJP_eq, PsyJO_eq, fun _ => rfl, fun _ => rfl⟩

end P32T
