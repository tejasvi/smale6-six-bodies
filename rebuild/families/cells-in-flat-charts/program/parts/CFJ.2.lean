import MixHoTM.V0Core

set_option autoImplicit false
set_option maxRecDepth 1000000

/-! # FWSE.CFJ: joined program of the chart (cse_v1.py, k40Edge3): 108 instructions instead of 108 -/

namespace FWSE.CFJ
open MixHoTM.V0

noncomputable def prog2 : List Ins := [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 6, .var 7, .var 8, .var 9, .var 10, .var 11, .var 12, .var 13, .var 14, .var 15, .var 16, .var 17, .var 18, .var 19, .var 20, .var 21, .var 22, .add 3 13, .add 4 14, .add 5 15, .add 6 16, .add 7 17, .add 8 18, .add 9 19, .add 10 20, .add 11 21, .add 12 22, .mul 0 0, .cst (1) (0), .add 34 33, .mul 35 35, .mul 1 36, .mul 33 0, .mul 33 37, .mul 2 39, .mul 38 23, .mul 39 24, .mul 37 25, .mul 40 26, .mul 26 26, .mul 45 26, .mul 42 27, .mul 43 28, .add 47 48, .mul 44 30, .add 49 50, .mul 41 27, .mul 43 29, .add 52 53, .mul 44 31, .add 54 55, .mul 41 28, .mul 42 29, .add 57 58, .mul 44 32, .add 59 60, .mul 23 24, .add 46 62, .mul 27 63, .mul 23 25, .add 46 65, .mul 28 66, .mul 24 25, .add 46 68, .mul 29 69, .add 34 23, .mul 30 71, .add 34 24, .mul 31 73, .add 34 25, .mul 32 75, .add 41 42, .add 77 43, .mul 44 45, .add 78 79, .sub 56 51, .sub 61 51, .mul 41 30, .mul 42 31, .add 83 84, .mul 43 32, .add 85 86, .mul 45 51, .sub 87 88, .mul 64 64, .mul 90 27, .sub 91 34, .mul 67 67, .mul 93 28, .sub 94 34, .mul 70 70, .mul 96 29, .sub 97 34, .mul 72 72, .mul 99 30, .sub 100 34, .mul 74 74, .mul 102 31, .sub 103 34, .mul 76 76, .mul 105 32, .sub 106 34]

noncomputable def out2 : List Nat := [80, 81, 82, 89, 92, 95, 98, 101, 104, 107]

/-- register map, 16 bits per entry -/
noncomputable def mp : Nat := 0x6b006a0069006800670066006500640063006200610060005f005e005d005c005b005a0059005800570056005500540053005200510050004f004e004d004c004b004a0049004800470046004500440043004200410040003f003e003d003c003b003a0039003800370036003500340033003200310030002f002e002d002c002b002a0029002800270026002500240023002200210020001f001e001d001c001b001a0019001800170016001500140013001200110010000f000e000d000c000b000a0009000800070006000500040003000200010000

end FWSE.CFJ
