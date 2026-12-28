import MixHoTM.V0Core

set_option autoImplicit false
set_option maxRecDepth 1000000

/-! # C7L.ChPL1T: body and outB of PK2.ChPL1TV1, light copy -/

namespace C7L.ChPL1T
open MixHoTM.V0

noncomputable def body : List Ins := [.mul 6 6, .mul 9 7, .mul 9 8, .cst (1) (0), .add 12 10, .add 12 11, .kmul 9 (0) (1), .sub 12 15, .add 12 15, .mul 13 0, .sub 12 15, .mul 18 19, .add 17 20, .mul 21 21, .mul 14 16, .mul 23 23, .mul 0 0, .mul 1 1, .mul 2 2, .mul 24 27, .mul 22 26, .mul 3 3, .mul 4 4, .mul 5 5, .add 25 13, .mul 22 33, .mul 14 24, .mul 35 25, .add 34 36, .mul 27 2, .add 25 13, .mul 38 39, .sub 40 25, .mul 26 1, .mul 13 42, .sub 41 43, .sub 25 12, .mul 30 45, .sub 26 25, .mul 46 47, .mul 25 26, .sub 48 49, .sub 22 24, .mul 31 51, .sub 28 22, .mul 52 53, .mul 28 22, .sub 54 55, .mul 24 25, .sub 22 57, .mul 32 58, .mul 25 28, .sub 60 29, .mul 59 61, .mul 25 29, .mul 63 28, .sub 62 64, .mul 24 28, .mul 25 25, .sub 26 67, .mul 66 68, .mul 30 3, .mul 69 70, .mul 24 28, .mul 22 22, .sub 72 73, .mul 26 74, .mul 31 4, .mul 75 76, .sub 71 77, .mul 22 29, .mul 25 25, .mul 80 24, .mul 81 28, .sub 79 82, .mul 32 5, .mul 83 84, .sub 78 85]

noncomputable def outB : List Nat := [37, 44, 50, 56, 65, 86]

end C7L.ChPL1T
