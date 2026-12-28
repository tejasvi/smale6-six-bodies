import MixHoTM.V0Core

set_option autoImplicit false
set_option maxRecDepth 1000000

/-! # FWSW.CFJ: joined program of the chart (cse_v1.py, k40Edge3): 109 instructions instead of 109 -/

namespace FWSW.CFJ
open MixHoTM.V0

noncomputable def prog2 : List Ins := [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 6, .var 7, .var 8, .var 9, .var 10, .var 11, .var 12, .var 13, .var 14, .var 15, .var 16, .var 17, .var 18, .var 19, .var 20, .var 21, .var 22, .add 3 13, .add 4 14, .add 5 15, .add 6 16, .add 7 17, .add 8 18, .add 9 19, .add 10 20, .add 11 21, .add 12 22, .cst (1) (0), .sub 33 0, .mul 0 0, .mul 34 34, .mul 1 1, .mul 35 36, .mul 37 35, .mul 37 36, .mul 2 39, .mul 38 23, .mul 39 24, .mul 40 25, .mul 41 26, .mul 26 26, .mul 46 26, .mul 43 27, .mul 44 28, .add 48 49, .mul 45 30, .add 50 51, .mul 42 27, .mul 44 29, .add 53 54, .mul 45 31, .add 55 56, .mul 42 28, .mul 43 29, .add 58 59, .mul 45 32, .add 60 61, .mul 23 24, .add 47 63, .mul 27 64, .mul 23 25, .add 47 66, .mul 28 67, .mul 24 25, .add 47 69, .mul 29 70, .add 33 23, .mul 30 72, .add 33 24, .mul 31 74, .add 33 25, .mul 32 76, .add 42 43, .add 78 44, .mul 45 46, .add 79 80, .sub 57 52, .sub 62 52, .mul 42 30, .mul 43 31, .add 84 85, .mul 44 32, .add 86 87, .mul 46 52, .sub 88 89, .mul 65 65, .mul 91 27, .sub 92 33, .mul 68 68, .mul 94 28, .sub 95 33, .mul 71 71, .mul 97 29, .sub 98 33, .mul 73 73, .mul 100 30, .sub 101 33, .mul 75 75, .mul 103 31, .sub 104 33, .mul 77 77, .mul 106 32, .sub 107 33]

noncomputable def out2 : List Nat := [81, 82, 83, 90, 93, 96, 99, 102, 105, 108]

/-- register map, 16 bits per entry -/
noncomputable def mp : Nat := 0x6c006b006a0069006800670066006500640063006200610060005f005e005d005c005b005a0059005800570056005500540053005200510050004f004e004d004c004b004a0049004800470046004500440043004200410040003f003e003d003c003b003a0039003800370036003500340033003200310030002f002e002d002c002b002a0029002800270026002500240023002200210020001f001e001d001c001b001a0019001800170016001500140013001200110010000f000e000d000c000b000a0009000800070006000500040003000200010000

end FWSW.CFJ
