-- copy of the library file KSL3/ProgLayKV1.lean without its comments: the program reads the statement of the theorem in it
import PK2.KPT0RowsV1
import PK2.XGLinkV1

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace EKL6.L323.ProgLayK

open MixHoTM.V0 MixHoTM.Sem PK2

noncomputable def nzBody : List Ins := [.mul 14 14, .mul 15 14, .mul 12 12, .mul 13 13, .mul 18 13, .mul 15 17, .mul 15 18, .add 20 21, .add 16 22, .cst (1) (0), .sub 24 23, .mul 20 0, .mul 21 1, .add 26 27, .mul 25 2, .add 28 29, .cst (0) (0), .sub 31 30, .mul 20 3, .mul 21 4, .add 33 34, .mul 25 5, .add 35 36, .mul 16 19, .mul 38 9, .mul 17 12, .add 39 10, .mul 40 41, .cst (2) (0), .sub 42 43, .mul 0 0, .mul 15 15, .mul 12 46, .add 4 3, .mul 21 48, .mul 39 49, .add 5 3, .mul 10 51, .mul 25 52, .add 50 53, .mul 20 54, .kmul 45 (2) (0), .add 24 56, .mul 3 57, .mul 47 58, .add 55 59, .mul 39 6, .mul 10 7, .mul 25 62, .add 61 63, .sub 60 64, .sub 44 45, .mul 66 65, .mul 45 3, .mul 47 68, .add 67 69, .sub 39 10, .mul 25 25, .mul 72 5, .mul 21 21, .mul 74 4, .sub 73 75, .mul 71 76, .add 70 77, .add 7 8, .sub 24 16, .mul 80 37, .sub 81 6, .mul 25 79, .sub 82 83, .sub 5 37, .mul 16 85, .sub 24 25, .mul 87 79, .add 86 88, .sub 89 6, .mul 21 90, .sub 24 21, .mul 25 8, .add 6 93, .mul 92 94, .sub 4 37, .mul 16 96, .mul 25 7, .sub 97 98, .mul 21 99, .add 95 100, .add 84 90, .sub 102 5, .mul 44 103, .mul 44 90, .add 101 91, .sub 106 8, .add 3 5, .mul 20 108, .sub 7 109, .mul 32 0, .add 16 111, .mul 32 1, .add 16 113, .mul 32 2, .add 16 115, .mul 14 13, .mul 17 13, .mul 0 1, .mul 118 119, .sub 117 120, .mul 1 1, .mul 19 122, .sub 121 123, .kmul 14 (0) (0), .add 3 125, .kmul 14 (0) (0), .add 4 127, .kmul 14 (0) (0), .add 5 129, .kmul 14 (0) (0), .add 6 131, .kmul 14 (0) (0), .add 7 133, .kmul 14 (0) (0), .add 8 135, .kmul 14 (0) (0), .add 9 137, .kmul 14 (0) (0), .add 10 139, .mul 19 11]

def nzOut : List ℕ := [78, 104, 105, 101, 107, 91, 110, 112, 114, 116, 124, 126, 128, 130, 132, 134, 136, 138, 140, 141]

theorem hwf : wfB (12 + 3) nzBody = true := by decide +kernel

theorem hout : ∀ i < 20, nzOut.getD i 0 < 12 + 3 + nzBody.length := by decide +kernel

end EKL6.L323.ProgLayK
