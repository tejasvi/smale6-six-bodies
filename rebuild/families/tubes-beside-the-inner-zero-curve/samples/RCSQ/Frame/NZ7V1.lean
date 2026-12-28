import FCPR.OneV1

set_option autoImplicit false
set_option maxRecDepth 100000

/-! b3Asm2 pole2/py/zero_emit_v1.py: one frame of the chart next to d35 = d13 = d23 = 0: rho3 = rc(rho2) + x ra(rho2), s = 1 - y rb(rho2); the scaled program written out (108 instructions) -/

namespace RCSQ.Frame.NZ7

open FCF FCPL FCPO FCPR MixHoTM.V0

def rc : List DC := [(1073741824, 0, 30), ((-1234803098), 0, 30)]
def ra : List DC := [(107374182, 0, 30)]
def rb : List DC := [(0, 0, 34), (858993459, 0, 34)]
noncomputable def prog1 : List Ins := [.var 0, .var 1, .var 2, .cst 0 0, .cstD (-1234803098) 0 30, .mul 3 0, .add 5 4, .cstD 1073741824 0 30, .mul 6 0, .add 8 7, .cst 0 0, .cstD 107374182 0 30, .mul 10 0, .add 12 11, .cst 0 0, .cstD 858993459 0 34, .mul 14 0, .add 16 15, .cstD 0 0 34, .mul 17 0, .add 19 18, .mul 1 13, .add 9 21, .cst 1 0, .mul 2 20, .sub 23 24, .cst 0 0, .var 0, .add 22 26, .add 25 26, .var 3, .var 4, .var 5, .var 6, .var 7, .var 8, .cst 1 0, .mul 29 29, .mul 37 29, .kmul 38 0 1, .sub 36 39, .add 36 39, .mul 27 30, .mul 42 40, .add 41 43, .mul 44 44, .mul 28 40, .mul 46 46, .mul 30 30, .mul 31 31, .mul 49 31, .mul 32 32, .mul 51 32, .add 48 27, .mul 53 45, .mul 47 48, .mul 28 55, .add 54 56, .mul 52 53, .mul 27 50, .add 59 48, .sub 58 60, .mul 48 49, .mul 35 35, .sub 48 36, .sub 49 48, .mul 64 65, .mul 63 66, .sub 67 62, .mul 47 51, .mul 33 33, .mul 45 47, .sub 45 47, .sub 69 45, .mul 72 73, .mul 70 74, .sub 75 71, .mul 34 34, .mul 45 49, .mul 48 47, .sub 45 79, .mul 48 69, .sub 81 78, .mul 80 82, .mul 77 83, .mul 48 71, .mul 85 49, .sub 84 86, .mul 48 48, .mul 47 47, .mul 47 69, .mul 45 45, .mul 77 34, .mul 88 90, .mul 45 78, .sub 93 94, .mul 92 95, .mul 70 33, .sub 91 90, .mul 49 98, .mul 97 99, .add 96 100, .mul 32 101, .mul 63 35, .sub 49 88, .mul 103 104, .mul 89 105, .add 102 106]
def out1 : List Nat := [57, 61, 68, 76, 87, 107]

set_option maxHeartbeats 0 in
theorem D : FrameZ rc ra rb prog1 out1 27 := frameZ_of (by decide +kernel)

end RCSQ.Frame.NZ7

#print axioms RCSQ.Frame.NZ7.D
