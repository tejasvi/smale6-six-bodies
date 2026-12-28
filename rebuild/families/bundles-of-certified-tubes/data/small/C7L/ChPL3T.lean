import MixHoTM.V0Core

set_option autoImplicit false
set_option maxRecDepth 1000000

/-! # C7L.ChPL3T: body and outB of PK2.ChPL3TV1, light copy -/

namespace C7L.ChPL3T
open MixHoTM.V0

noncomputable def body : List Ins := [.mul 6 6, .mul 9 7, .mul 9 8, .cst (1) (0), .add 12 10, .add 12 11, .kmul 9 (0) (1), .add 12 15, .mul 13 0, .add 12 17, .sub 12 15, .mul 18 19, .mul 20 20, .mul 14 16, .mul 22 22, .mul 0 0, .mul 1 1, .mul 2 2, .mul 23 26, .mul 21 25, .mul 3 3, .mul 4 4, .mul 5 5, .add 24 13, .mul 21 32, .mul 14 23, .mul 34 24, .add 33 35, .mul 26 2, .add 24 13, .mul 37 38, .sub 39 24, .mul 25 1, .mul 13 41, .sub 40 42, .sub 24 12, .mul 29 44, .sub 25 24, .mul 45 46, .mul 24 25, .sub 47 48, .sub 21 23, .mul 30 50, .sub 27 21, .mul 51 52, .mul 27 21, .sub 53 54, .mul 23 24, .sub 21 56, .mul 31 57, .mul 24 27, .sub 59 28, .mul 58 60, .mul 24 28, .mul 62 27, .sub 61 63, .mul 23 27, .mul 24 24, .sub 25 66, .mul 65 67, .mul 29 3, .mul 68 69, .mul 23 27, .mul 21 21, .sub 71 72, .mul 25 73, .mul 30 4, .mul 74 75, .sub 70 76, .mul 21 28, .mul 24 24, .mul 79 23, .mul 80 27, .sub 78 81, .mul 31 5, .mul 82 83, .sub 77 84]

noncomputable def outB : List Nat := [36, 43, 49, 55, 64, 85]

end C7L.ChPL3T
