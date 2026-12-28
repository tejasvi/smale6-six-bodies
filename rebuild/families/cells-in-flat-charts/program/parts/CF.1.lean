import MixHoTM.V0Core

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! # FWSU.CF (k2bFold1, 2026-12-24): rows of the flat chart as a program: unknowns of chart Z, parameters t, p, V, masses t^3 g, t^2 (g w)^2, (g w)^2, t^2 p V f with g = 1 + 4 p^3, w = 1 + t^2, f = 2 + 3 t^2 at the places i, j, k, l (in front of the escape surface S(i;j,k): p = 0) -/

namespace FWSU.CF
open MixHoTM.V0

noncomputable def body : List Ins := [.mul 10 10, .cst (1) (0), .add 14 13, .mul 11 11, .mul 16 11, .kmul 17 (4) (0), .add 14 18, .mul 19 15, .mul 20 20, .mul 13 10, .mul 22 19, .mul 13 21, .mul 11 12, .mul 13 25, .kmul 13 (3) (0), .cst (2) (0), .add 28 27, .mul 26 29, .mul 23 0, .mul 24 1, .mul 21 2, .mul 30 3, .mul 3 3, .mul 35 3, .mul 32 4, .mul 33 5, .add 37 38, .mul 34 7, .add 39 40, .mul 31 4, .mul 33 6, .add 42 43, .mul 34 8, .add 44 45, .mul 31 5, .mul 32 6, .add 47 48, .mul 34 9, .add 49 50, .mul 0 1, .add 36 52, .mul 4 53, .mul 0 2, .add 36 55, .mul 5 56, .mul 1 2, .add 36 58, .mul 6 59, .add 14 0, .mul 7 61, .add 14 1, .mul 8 63, .add 14 2, .mul 9 65, .add 31 32, .add 67 33, .mul 34 35, .add 68 69, .sub 46 41, .sub 51 41, .mul 31 7, .mul 32 8, .add 73 74, .mul 33 9, .add 75 76, .mul 35 41, .sub 77 78, .mul 54 54, .mul 80 4, .sub 81 14, .mul 57 57, .mul 83 5, .sub 84 14, .mul 60 60, .mul 86 6, .sub 87 14, .mul 62 62, .mul 89 7, .sub 90 14, .mul 64 64, .mul 92 8, .sub 93 14, .mul 66 66, .mul 95 9, .sub 96 14]

noncomputable def outB : List Nat := [70, 71, 72, 79, 82, 85, 88, 91, 94, 97]

end FWSU.CF
