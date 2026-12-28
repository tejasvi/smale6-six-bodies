import MixHoTM.V0Core

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! # FWSE.CF (k2bFold1, 2026-12-24): rows of the flat chart as a program: unknowns of chart Z, parameters t, g, lam, masses t^3, t^2 g w^2, g w^2, lam t^2 g w^2 with w = 1 + t^2 at the places i, j, k, l (escape surface S(i;j,k): g = 1) -/

namespace FWSE.CF
open MixHoTM.V0

noncomputable def body : List Ins := [.mul 10 10, .cst (1) (0), .add 14 13, .mul 15 15, .mul 11 16, .mul 13 10, .mul 13 17, .mul 12 19, .mul 18 0, .mul 19 1, .mul 17 2, .mul 20 3, .mul 3 3, .mul 25 3, .mul 22 4, .mul 23 5, .add 27 28, .mul 24 7, .add 29 30, .mul 21 4, .mul 23 6, .add 32 33, .mul 24 8, .add 34 35, .mul 21 5, .mul 22 6, .add 37 38, .mul 24 9, .add 39 40, .mul 0 1, .add 26 42, .mul 4 43, .mul 0 2, .add 26 45, .mul 5 46, .mul 1 2, .add 26 48, .mul 6 49, .add 14 0, .mul 7 51, .add 14 1, .mul 8 53, .add 14 2, .mul 9 55, .add 21 22, .add 57 23, .mul 24 25, .add 58 59, .sub 36 31, .sub 41 31, .mul 21 7, .mul 22 8, .add 63 64, .mul 23 9, .add 65 66, .mul 25 31, .sub 67 68, .mul 44 44, .mul 70 4, .sub 71 14, .mul 47 47, .mul 73 5, .sub 74 14, .mul 50 50, .mul 76 6, .sub 77 14, .mul 52 52, .mul 79 7, .sub 80 14, .mul 54 54, .mul 82 8, .sub 83 14, .mul 56 56, .mul 85 9, .sub 86 14]

noncomputable def outB : List Nat := [60, 61, 62, 69, 72, 75, 78, 81, 84, 87]

end FWSE.CF
