import MixHoTM.V0Core

set_option autoImplicit false
set_option maxRecDepth 1000000

/-! # FWSU.CFJ: joined program of the chart (cse_v1.py, k40Edge3): 118 instructions instead of 118 -/

namespace FWSU.CFJ
open MixHoTM.V0

noncomputable def prog2 : List Ins := [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 6, .var 7, .var 8, .var 9, .var 10, .var 11, .var 12, .var 13, .var 14, .var 15, .var 16, .var 17, .var 18, .var 19, .var 20, .var 21, .var 22, .add 3 13, .add 4 14, .add 5 15, .add 6 16, .add 7 17, .add 8 18, .add 9 19, .add 10 20, .add 11 21, .add 12 22, .mul 0 0, .cst (1) (0), .add 34 33, .mul 1 1, .mul 36 1, .kmul 37 (4) (0), .add 34 38, .mul 39 35, .mul 40 40, .mul 33 0, .mul 42 39, .mul 33 41, .mul 1 2, .mul 33 45, .kmul 33 (3) (0), .cst (2) (0), .add 48 47, .mul 46 49, .mul 43 23, .mul 44 24, .mul 41 25, .mul 50 26, .mul 26 26, .mul 55 26, .mul 52 27, .mul 53 28, .add 57 58, .mul 54 30, .add 59 60, .mul 51 27, .mul 53 29, .add 62 63, .mul 54 31, .add 64 65, .mul 51 28, .mul 52 29, .add 67 68, .mul 54 32, .add 69 70, .mul 23 24, .add 56 72, .mul 27 73, .mul 23 25, .add 56 75, .mul 28 76, .mul 24 25, .add 56 78, .mul 29 79, .add 34 23, .mul 30 81, .add 34 24, .mul 31 83, .add 34 25, .mul 32 85, .add 51 52, .add 87 53, .mul 54 55, .add 88 89, .sub 66 61, .sub 71 61, .mul 51 30, .mul 52 31, .add 93 94, .mul 53 32, .add 95 96, .mul 55 61, .sub 97 98, .mul 74 74, .mul 100 27, .sub 101 34, .mul 77 77, .mul 103 28, .sub 104 34, .mul 80 80, .mul 106 29, .sub 107 34, .mul 82 82, .mul 109 30, .sub 110 34, .mul 84 84, .mul 112 31, .sub 113 34, .mul 86 86, .mul 115 32, .sub 116 34]

noncomputable def out2 : List Nat := [90, 91, 92, 99, 102, 105, 108, 111, 114, 117]

/-- register map, 16 bits per entry -/
noncomputable def mp : Nat := 0x7500740073007200710070006f006e006d006c006b006a0069006800670066006500640063006200610060005f005e005d005c005b005a0059005800570056005500540053005200510050004f004e004d004c004b004a0049004800470046004500440043004200410040003f003e003d003c003b003a0039003800370036003500340033003200310030002f002e002d002c002b002a0029002800270026002500240023002200210020001f001e001d001c001b001a0019001800170016001500140013001200110010000f000e000d000c000b000a0009000800070006000500040003000200010000

end FWSU.CFJ
