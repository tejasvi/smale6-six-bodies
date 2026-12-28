import MixHoTM.V0Core

set_option autoImplicit false
set_option maxRecDepth 1000000

/-! # C7L.CsePL1T: joined program of the chart (cse_v1.py, k40Edge3): 95 instructions instead of 99 -/

namespace C7L.CsePL1T
open MixHoTM.V0

noncomputable def prog2 : List Ins := [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 6, .var 7, .var 8, .var 9, .var 10, .var 11, .var 12, .var 13, .var 14, .add 3 9, .add 4 10, .add 5 11, .add 6 12, .add 7 13, .add 8 14, .mul 0 0, .mul 21 1, .mul 21 2, .cst (1) (0), .add 24 22, .add 24 23, .kmul 21 (0) (1), .sub 24 27, .add 24 27, .mul 25 15, .mul 30 28, .add 29 31, .mul 32 32, .mul 26 28, .mul 34 34, .mul 15 15, .mul 16 16, .mul 17 17, .mul 35 38, .mul 33 37, .mul 18 18, .mul 19 19, .mul 20 20, .add 36 25, .mul 33 44, .mul 26 35, .mul 46 36, .add 45 47, .mul 38 17, .mul 49 44, .sub 50 36, .mul 37 16, .mul 25 52, .sub 51 53, .sub 36 24, .mul 41 55, .sub 37 36, .mul 56 57, .mul 36 37, .sub 58 59, .sub 33 35, .mul 42 61, .sub 39 33, .mul 62 63, .mul 39 33, .sub 64 65, .mul 35 36, .sub 33 67, .mul 43 68, .mul 36 39, .sub 70 40, .mul 69 71, .mul 36 40, .mul 73 39, .sub 72 74, .mul 35 39, .mul 36 36, .sub 37 77, .mul 76 78, .mul 41 18, .mul 79 80, .mul 33 33, .sub 76 82, .mul 37 83, .mul 42 19, .mul 84 85, .sub 81 86, .mul 33 40, .mul 77 35, .mul 89 39, .sub 88 90, .mul 43 20, .mul 91 92, .sub 87 93]

noncomputable def out2 : List Nat := [48, 54, 60, 66, 75, 94]

/-- register map, 16 bits per entry -/
noncomputable def mp : Nat := 0x5e005d005c005b005a0059004d0058005700560055005400530052004c00510050004f004e004d004c004b004a0049004800470046004500440043004200410040003f003e003d003c003b003a00390038003700360035003400330032002c00310030002f002e002d002c002b002a0029002800270026002500240023002200210020001f001c001e001d001c001b001a0019001800170016001500140013001200110010000f000e000d000c000b000a0009000800070006000500040003000200010000

end C7L.CsePL1T
