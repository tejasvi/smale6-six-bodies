import GKit
noncomputable section

set_option autoImplicit false
set_option maxRecDepth 100000

/-! programs of the system CutR of the strip of INPUT 32, written by a program -/

namespace P32T

open PTM PT GK F7W

/-- the equations of the system CutR -/
def CtrP (one : Int) : List Node :=
  [.fv 0, .fv 1, .fv 2, .fv 3, .fv 4, .fv 5, .fv 6, .fv 7, .fv 8, .fv 9, .fv 10, .fv 11, .fv 12, .fv 13, .fv 14, .fv 15, .pv 0, .pv 1, .pv 2, .pv 3, .pv 4, .pv 5, .pv 6,
  .pv 7, .pv 8, .pv 9, .pv 10, .pv 13, .pv 14, .pv 15, .pv 16, .cst one 0, .mul 31 31, .mul 32 1, .mul 16 1, .add 4 1, .mul 17 3, .add 6 1, .mul 18 5, .add 8 1,
  .mul 19 7, .add 10 1, .mul 20 9, .add 12 1, .mul 21 11, .add 14 1, .mul 22 13, .add 16 1, .cst (PT.imul 2 one) 0, .mul 24 16, .add 2 1, .mul 25 18, .add 21 1,
  .mul 37 37, .add 52 23, .sub 53 52, .add 54 39, .add 26 2, .add 27 2, .mul 59 56, .mul 60 43, .mul 2 2, .mul 2 2, .mul 8 8, .sub 1 3, .mul 8 8, .sub 1 5, .mul 11 11,
  .sub 1 6, .mul 11 11, .sub 1 8, .add 68 54, .mul 68 68, .mul 69 1, .mul 69 69, .mul 70 1, .mul 70 70, .mul 71 1, .mul 71 71, .mul 72 1, .mul 72 72, .mul 72 72,
  .sub 9 47, .sub 8 48, .add 49 7, .sub 50 6, .sub 31 27, .add 31 27, .mul 71 5, .mul 79 1, .mul 87 8, .mul 81 1, .mul 51 51, .mul 50 50, .mul 57 40, .add 64 42,
  .mul 96 1, .smul 2 81, .sub 2 1, .mul 98 4, .sub 69 47, .sub 2 1, .mul 100 20, .mul 19 9, .sub 2 1, .mul 103 22, .mul 21 12, .sub 2 1, .mul 44 36, .sub 1 78,
  .mul 42 36, .sub 1 80, .mul 46 36, .sub 1 82, .mul 44 36, .sub 1 84, .mul 66 30, .add 70 1, .mul 38 1, .sub 1 88, .mul 70 33, .add 74 1, .mul 41 1, .sub 1 92,
  .mul 114 70, .mul 80 1, .sub 1 95, .add 96 86, .mul 117 1, .add 98 43, .mul 41 1, .add 100 44, .mul 41 1, .add 3 1, .mul 42 1, .add 7 1, .add 105 93, .mul 125 1,
  .mul 52 49, .mul 52 48, .add 2 1, .sub 128 1, .mul 49 1, .add 6 1, .mul 136 55, .mul 136 54, .mul 119 2, .mul 119 2, .add 2 1, .mul 120 5, .mul 120 5, .add 2 1,
  .mul 139 113, .mul 112 1, .mul 140 113, .add 2 1, .add 145 1, .add 145 9, .sub 2 1, .mul 146 118, .add 149 1, .mul 147 109, .add 150 1, .add 12 1, .sub 4 1,
  .mul 94 94, .mul 133 1, .mul 78 76, .add 79 77, .add 138 132, .mul 2 1, .mul 5 4, .add 2 1, .mul 166 82, .mul 168 85, .sub 2 1, .mul 139 1, .mul 173 88, .mul 173 87,
  .add 2 1, .add 4 1, .mul 180 110, .mul 181 1, .mul 16 1, .sub 4 1, .mul 131 114, .mul 176 1, .mul 103 1, .mul 105 1, .sub 17 5, .mul 155 1, .smul 3 1, .mul 26 8,
  .add 156 1, .mul 6 1, .sub 4 1, .smul 250 1, .smul 1000 180, .sub 2 1, .cst (PT.imul 52 one) 0, .add 2 1, .sub 1 186]
def CtrO : List Nat := [98, 101, 104, 107, 109, 111, 113, 115, 119, 123, 126, 135, 143, 158, 164, 201]

/-- the Jacobian: `diffP one 16 (CtrP one)` -/
def CtrJP (one : Int) : List Node :=
  [.cst one 0, .cst 0 0, .fv 0, .fv 1, .fv 2, .fv 3, .fv 4, .fv 5, .fv 6, .fv 7, .fv 8, .fv 9, .fv 10, .fv 11, .fv 12, .fv 13, .fv 14, .fv 15, .pv 0, .pv 1, .pv 2,
  .pv 3, .pv 4, .pv 5, .pv 6, .pv 7, .pv 8, .pv 9, .pv 10, .pv 13, .pv 14, .pv 15, .pv 16, .cst one 0, .mul 31 31, .mul 35 32, .mul 33 36, .add 2 1, .mul 35 4,
  .mul 39 5, .mul 37 3, .add 2 1, .mul 22 4, .mul 23 2, .add 11 2, .mul 24 7, .mul 25 5, .add 14 2, .mul 26 10, .mul 27 8, .add 17 2, .mul 28 13, .mul 29 11, .add 20 2,
  .mul 30 16, .mul 31 14, .add 23 2, .mul 32 19, .mul 33 17, .add 26 2, .mul 34 22, .mul 35 20, .add 29 2, .cst (PT.imul 2 one) 0, .mul 37 26, .mul 38 24, .add 3 2,
  .mul 39 29, .mul 40 27, .add 36 2, .mul 52 52, .add 67 38, .sub 68 67, .neg 73, .add 70 55, .add 42 3, .add 43 2, .mul 75 72, .mul 78 73, .mul 77 79, .mul 78 61,
  .mul 81 62, .mul 5 5, .mul 5 6, .mul 7 6, .add 2 1, .mul 7 9, .mul 10 8, .add 2 1, .mul 9 9, .mul 9 10, .mul 11 10, .add 2 1, .mul 21 21, .mul 94 22, .mul 23 95,
  .add 2 1, .mul 24 25, .mul 26 25, .add 2 1, .sub 7 18, .neg 16, .sub 3 14, .mul 28 28, .mul 104 29, .mul 30 105, .add 2 1, .mul 34 32, .mul 33 35, .add 2 1, .sub 7 28,
  .neg 26, .sub 3 24, .mul 39 39, .mul 114 40, .mul 41 115, .add 2 1, .sub 4 28, .neg 26, .mul 43 43, .mul 120 44, .mul 45 121, .add 2 1, .sub 4 34, .neg 32,
  .add 120 106, .mul 120 120, .mul 127 121, .mul 122 128, .add 2 1, .mul 124 4, .mul 131 5, .mul 126 3, .add 2 1, .mul 127 127, .mul 135 128, .mul 129 136, .add 2 1,
  .mul 131 4, .mul 139 5, .mul 133 3, .add 2 1, .mul 134 134, .mul 143 135, .mul 136 144, .add 2 1, .mul 138 4, .mul 147 5, .mul 140 3, .add 2 1, .mul 141 141,
  .mul 151 142, .mul 143 152, .add 2 1, .mul 145 4, .mul 155 5, .mul 147 3, .add 2 1, .mul 148 148, .mul 159 149, .mul 150 160, .add 2 1, .mul 151 151, .mul 163 152,
  .mul 153 164, .add 2 1, .sub 36 122, .neg 124, .sub 30 124, .neg 126, .add 126 24, .sub 127 17, .neg 15, .sub 101 96, .neg 96, .sub 102 96, .add 102 96, .mul 158 9,
  .mul 159 9, .mul 160 38, .mul 168 3, .mul 169 3, .mul 170 3, .mul 183 6, .mul 179 18, .mul 180 18, .mul 186 20, .mul 182 54, .mul 176 4, .mul 177 4, .mul 178 4,
  .mul 179 4, .mul 192 8, .mul 140 140, .mul 142 141, .mul 142 143, .add 2 1, .mul 141 141, .mul 143 142, .mul 143 144, .add 2 1, .mul 154 130, .mul 156 131,
  .mul 156 203, .add 171 134, .mul 203 1, .mul 206 2, .smul 2 189, .sub 3 1, .mul 206 5, .mul 210 6, .sub 178 141, .sub 3 1, .mul 209 47, .mul 210 47, .mul 215 49,
  .mul 212 83, .mul 47 16, .mul 175 17, .mul 49 17, .add 2 1, .mul 51 18, .mul 73 21, .sub 10 6, .sub 10 4, .sub 10 4, .neg 4, .mul 223 59, .mul 224 59, .mul 229 61,
  .mul 226 89, .mul 60 30, .mul 189 31, .mul 62 31, .add 2 1, .mul 64 32, .mul 64 35, .sub 10 6, .sub 10 4, .sub 10 4, .neg 4, .mul 141 115, .mul 141 116, .mul 147 117,
  .mul 142 118, .mul 145 116, .sub 5 213, .mul 130 113, .mul 130 114, .mul 133 115, .mul 133 113, .sub 4 218, .mul 142 110, .mul 142 111, .mul 148 112, .mul 143 113,
  .mul 146 111, .sub 5 224, .mul 135 108, .mul 135 109, .mul 138 110, .mul 138 108, .sub 4 229, .mul 197 90, .mul 198 90, .mul 200 92, .mul 200 266, .mul 201 92,
  .add 206 5, .add 208 4, .mul 112 2, .mul 113 7, .mul 114 3, .mul 115 7, .mul 116 7, .mul 114 7, .sub 6 243, .mul 211 101, .mul 212 197, .mul 214 103, .mul 214 280,
  .add 219 4, .add 221 3, .mul 121 2, .mul 122 6, .mul 123 3, .mul 124 6, .mul 122 6, .sub 5 255, .mul 277 218, .mul 278 290, .mul 291 220, .mul 233 3, .mul 235 4,
  .mul 235 4, .mul 236 4, .sub 4 263, .add 264 244, .mul 285 1, .mul 286 247, .mul 300 3, .add 268 128, .mul 122 1, .mul 123 129, .mul 123 3, .mul 125 305, .mul 126 131,
  .mul 125 6, .mul 125 7, .add 276 133, .mul 122 1, .mul 123 230, .mul 123 3, .mul 125 313, .mul 124 5, .mul 124 6, .mul 124 7, .add 15 7, .add 15 7, .add 15 7,
  .add 15 7, .add 15 7, .add 14 6, .mul 130 6, .mul 131 6, .mul 129 8, .mul 133 7, .add 2 1, .mul 135 8, .mul 136 8, .mul 137 15, .mul 138 24, .mul 139 10, .add 35 10,
  .add 35 7, .add 302 279, .mul 322 1, .mul 323 282, .mul 338 3, .mul 166 159, .mul 166 160, .mul 168 160, .mul 342 162, .mul 168 163, .mul 171 162, .mul 172 162,
  .mul 170 158, .mul 266 159, .mul 172 159, .mul 349 161, .mul 174 160, .mul 175 160, .mul 176 160, .add 14 7, .add 14 7, .add 14 7, .add 14 7, .add 14 7, .add 13 6,
  .sub 344 6, .neg 6, .neg 6, .neg 6, .neg 6, .neg 13, .neg 21, .neg 8, .mul 170 8, .mul 171 8, .mul 169 10, .mul 173 9, .add 2 1, .mul 175 10, .mul 176 10, .mul 177 10,
  .mul 178 10, .mul 179 10, .mul 180 377, .add 42 11, .add 42 8, .mul 370 200, .mul 371 200, .mul 372 200, .mul 383 203, .mul 374 201, .mul 374 197, .mul 375 197,
  .mul 376 197, .mul 377 197, .mul 389 201, .mul 379 198, .mul 362 11, .mul 363 11, .mul 364 11, .mul 365 11, .mul 366 11, .mul 366 11, .mul 367 11, .mul 368 11,
  .mul 369 11, .mul 370 11, .mul 371 11, .add 11 6, .add 11 6, .add 9 3, .mul 374 25, .mul 375 25, .mul 376 25, .mul 377 25, .mul 378 25, .mul 378 25, .mul 379 25,
  .mul 380 25, .mul 381 25, .mul 382 25, .mul 383 25, .add 11 6, .add 11 6, .add 9 3, .mul 404 369, .mul 405 371, .mul 421 371, .mul 369 3, .mul 371 4, .mul 371 4,
  .add 2 1, .mul 373 5, .mul 411 374, .mul 412 376, .mul 429 376, .add 8 3, .add 6 3, .add 419 2, .add 419 31, .sub 2 1, .sub 4 32, .neg 38, .neg 38, .neg 45, .neg 45,
  .neg 40, .neg 37, .neg 442, .mul 428 390, .mul 429 392, .mul 445 392, .add 433 3, .mul 431 378, .mul 432 380, .mul 449 380, .add 436 3, .add 35 1, .add 35 4, .sub 7 2,
  .sub 10 2, .neg 43, .neg 43, .neg 50, .neg 50, .neg 45, .neg 42, .neg 461, .neg 13, .mul 338 338, .mul 464 339, .mul 340 465, .add 2 1, .mul 429 4, .mul 427 5,
  .mul 431 3, .mul 290 282, .mul 290 283, .mul 292 283, .add 2 1, .mul 294 284, .mul 295 284, .mul 294 288, .mul 294 289, .mul 298 286, .add 2 1, .add 300 292,
  .add 300 292, .add 299 290, .add 450 436, .mul 4 1, .mul 4 2, .mul 6 440, .add 2 1, .mul 298 5, .mul 298 6, .mul 308 7, .mul 9 8, .mul 25 22, .mul 25 23, .mul 27 21,
  .add 2 1, .mul 27 26, .mul 30 23, .add 2 1, .mul 32 24, .mul 33 24, .mul 34 22, .add 18 10, .add 16 8, .add 16 6, .add 16 6, .add 16 6, .add 16 6, .mul 499 320,
  .mul 500 320, .mul 501 320, .mul 502 320, .mul 512 324, .mul 504 321, .mul 506 334, .mul 507 334, .mul 508 334, .mul 517 337, .mul 510 335, .sub 11 5, .sub 11 5,
  .neg 5, .neg 5, .sub 10 5, .mul 477 5, .mul 479 6, .mul 479 6, .add 2 1, .mul 481 18, .mul 482 18, .mul 483 9, .mul 484 9, .mul 485 20, .mul 486 10, .mul 528 354,
  .mul 529 354, .mul 536 356, .mul 531 355, .mul 532 355, .mul 532 351, .mul 533 351, .mul 534 351, .mul 535 351, .mul 543 355, .mul 537 352, .add 11 6, .add 11 6,
  .add 11 5, .add 11 5, .add 11 5, .add 26 5, .add 24 5, .add 24 11, .add 24 6, .add 24 6, .add 22 6, .mul 553 431, .mul 557 432, .mul 555 558, .mul 556 3, .mul 560 4,
  .mul 558 4, .add 2 1, .mul 560 5, .mul 94 5, .mul 92 6, .mul 96 4, .add 2 1, .mul 94 9, .mul 99 6, .add 2 1, .mul 96 12, .mul 96 13, .mul 94 14, .sub 24 10, .sub 24 8,
  .sub 24 6, .sub 24 6, .sub 24 6, .sub 24 6, .mul 509 455, .mul 581 456, .mul 511 582, .mul 571 3, .mul 572 3, .mul 573 3, .mul 586 6, .mul 417 4, .mul 545 5,
  .mul 419 5, .mul 420 5, .mul 442 8, .mul 422 6, .mul 425 6, .mul 425 7, .mul 427 7, .add 2 1, .mul 429 8, .mul 430 8, .mul 458 12, .mul 432 9, .mul 433 9, .sub 100 28,
  .sub 100 28, .sub 100 28, .sub 100 28, .sub 100 28, .neg 76, .neg 76, .sub 102 30, .mul 566 8, .mul 568 9, .mul 568 9, .add 2 1, .mul 570 10, .mul 571 10, .mul 572 10,
  .mul 573 10, .mul 574 10, .mul 575 10, .smul 3 10, .smul 3 8, .smul 3 8, .smul 3 8, .smul 3 8, .smul 3 8, .smul 3 8, .smul 3 8, .mul 161 54, .mul 161 55, .mul 163 55,
  .add 2 1, .mul 163 58, .mul 166 57, .add 2 1, .mul 168 58, .mul 169 58, .mul 170 106, .mul 171 106, .mul 172 60, .add 593 12, .add 595 10, .mul 49 2, .mul 47 3,
  .mul 51 3, .add 2 1, .mul 49 6, .mul 49 7, .mul 55 14, .add 2 1, .mul 57 15, .mul 52 11, .mul 59 16, .add 2 1, .mul 54 14, .mul 62 18, .add 2 1, .mul 64 19,
  .mul 57 18, .mul 66 20, .add 2 1, .sub 41 19, .sub 41 17, .neg 17, .sub 42 15, .sub 42 15, .sub 42 13, .sub 42 11, .sub 42 11, .sub 42 9, .smul 250 9, .smul 250 9,
  .smul 250 9, .smul 250 9, .smul 250 9, .smul 250 9, .smul 250 9, .smul 250 9, .smul 250 9, .smul 1000 660, .sub 10 1, .cst (PT.imul 52 one) 0, .add 2 1, .sub 1 666,
  .neg 684]
def CtrJO : List (List Nat) := [[206, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 210, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 224, 225, 1, 216, 1, 226, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 238, 239, 1, 1, 230, 1, 240, 1, 1, 1, 1, 1, 1, 1, 1], [242, 1, 243, 244, 245, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [248, 1, 249, 1, 1, 250, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [253, 1, 254, 255, 1, 1, 256, 1, 1, 1, 1, 1, 1, 1, 1, 1], [259, 1, 260, 1, 1, 1, 1, 261, 1, 1, 1, 1, 1, 1, 1, 1], [271, 272, 273, 274, 1, 1, 1, 1, 275, 1, 1, 1, 1, 1, 1, 1], [284, 285, 286, 1, 1, 1, 1, 1, 1, 287, 1, 1, 1, 1, 1, 1], [1, 293, 294, 1, 1, 1, 1, 1, 1, 1, 295, 1, 1, 1, 1, 1], [324, 334, 328, 329, 330, 331, 1, 1, 1, 1, 332, 300, 1, 1, 1, 1], [368, 379, 372, 373, 374, 375, 1, 1, 1, 1, 376, 1, 338, 377, 1, 1], [1, 435, 1, 436, 437, 438, 1, 1, 439, 440, 441, 0, 442, 426, 429, 1], [1, 454, 1, 455, 456, 457, 1, 1, 458, 459, 460, 0, 461, 445, 462, 1], [1, 671, 672, 673, 674, 675, 676, 677, 1, 1, 678, 1, 1, 1, 1, 684]]

theorem CtrJP_eq (one : Int) : (diffP one 16 (CtrP one)).1 = CtrJP one := by krefl
theorem CtrJO_eq (one : Int) : jacOut (diffP one 16 (CtrP one)).2 CtrO 16 = CtrJO := by krefl

def CtrS : Sys := ⟨16, CtrP, CtrO, CtrJP, CtrJO⟩
theorem CtrS_ok : CtrS.Ok 2 := ⟨CtrJP_eq, CtrJO_eq, fun _ => rfl, fun _ => rfl⟩

/-- output program `out` -/
def CtrOutP (one : Int) : List Node :=
  [.fv 15, .cst one 0, .neg 1]
def CtrOutO : List Nat := [0, 1, 2]

end P32T
