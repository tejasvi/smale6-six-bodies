import MixHoTM.V0Core

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! # FWSW.CF (k2bFold1, 2026-12-24): rows of the flat chart as a program: unknowns of chart Z, parameters t, g, lam, masses t^2 (1-t)^2, g^2 t^2, g^2 (1-t)^2, lam g^2 t^2 at the places i, j, k, l -/

namespace FWSW.CF
open MixHoTM.V0

noncomputable def body : List Ins := [.cst (1) (0), .sub 13 10, .mul 10 10, .mul 14 14, .mul 11 11, .mul 15 16, .mul 17 15, .mul 17 16, .mul 12 19, .mul 18 0, .mul 19 1, .mul 20 2, .mul 21 3, .mul 3 3, .mul 26 3, .mul 23 4, .mul 24 5, .add 28 29, .mul 25 7, .add 30 31, .mul 22 4, .mul 24 6, .add 33 34, .mul 25 8, .add 35 36, .mul 22 5, .mul 23 6, .add 38 39, .mul 25 9, .add 40 41, .mul 0 1, .add 27 43, .mul 4 44, .mul 0 2, .add 27 46, .mul 5 47, .mul 1 2, .add 27 49, .mul 6 50, .add 13 0, .mul 7 52, .add 13 1, .mul 8 54, .add 13 2, .mul 9 56, .add 22 23, .add 58 24, .mul 25 26, .add 59 60, .sub 37 32, .sub 42 32, .mul 22 7, .mul 23 8, .add 64 65, .mul 24 9, .add 66 67, .mul 26 32, .sub 68 69, .mul 45 45, .mul 71 4, .sub 72 13, .mul 48 48, .mul 74 5, .sub 75 13, .mul 51 51, .mul 77 6, .sub 78 13, .mul 53 53, .mul 80 7, .sub 81 13, .mul 55 55, .mul 83 8, .sub 84 13, .mul 57 57, .mul 86 9, .sub 87 13]

noncomputable def outB : List Nat := [61, 62, 63, 70, 73, 76, 79, 82, 85, 88]

end FWSW.CF
