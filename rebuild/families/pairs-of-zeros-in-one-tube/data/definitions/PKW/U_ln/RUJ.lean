import MixHoTM.V0Core

set_option autoImplicit false
set_option maxRecDepth 1000000

/-! # PKW.U_ln.RUJ: joined program of the chart (cse_v1.py, k40Edge3): 130 instructions instead of 131 -/

namespace PKW.U_ln.RUJ
open MixHoTM.V0

noncomputable def prog2 : List Ins := [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 6, .var 7, .var 8, .add 3 6, .add 4 7, .add 5 8, .kmul 0 (1) (0), .kmul 1 (1) (0), .kmul 2 (1) (0), .cst (3) (0), .kmul 11 (1) (0), .mul 14 14, .mul 17 17, .kmul 17 (165) (0), .cst (402) (0), .sub 20 19, .kmul 18 (19) (0), .add 21 22, .mul 14 23, .cstD (1) (0) 8, .mul 24 25, .cst (1) (0), .sub 27 17, .kmul 17 (55) (0), .cst (256) (0), .sub 30 29, .mul 28 31, .mul 32 25, .kmul 26 (4) (0), .mul 34 16, .neg 35, .kmul 33 (4) (0), .mul 37 16, .mul 12 12, .mul 39 12, .mul 13 13, .mul 41 13, .mul 40 42, .mul 12 43, .mul 43 36, .neg 45, .sub 27 44, .cstD (1) (0) 1, .mul 47 48, .mul 46 48, .add 49 50, .sub 49 50, .mul 43 38, .neg 53, .add 54 27, .mul 43 43, .mul 38 38, .mul 43 57, .kmul 58 (3) (0), .kmul 38 (3) (0), .sub 59 60, .mul 57 38, .mul 56 62, .sub 61 63, .mul 43 64, .add 65 27, .mul 49 49, .mul 46 46, .mul 67 49, .kmul 69 (2) (0), .mul 49 68, .kmul 71 (3) (0), .mul 72 48, .add 70 73, .add 66 27, .mul 64 75, .mul 74 76, .kmul 67 (3) (0), .cstD (1) (0) 2, .mul 68 79, .add 78 80, .mul 36 81, .mul 66 82, .kmul 83 (2) (0), .mul 55 55, .add 85 27, .mul 86 86, .mul 87 86, .add 66 88, .cst (0) (1), .add 66 90, .sub 66 90, .mul 84 90, .add 77 93, .kmul 9 (1) (0), .kmul 10 (1) (0), .mul 51 43, .mul 91 91, .mul 97 98, .mul 51 51, .mul 92 91, .mul 100 101, .kmul 102 (2) (0), .mul 51 92, .mul 43 91, .mul 95 95, .mul 95 104, .add 107 105, .mul 106 94, .mul 95 103, .add 109 110, .add 111 99, .mul 108 108, .mul 106 113, .mul 114 40, .add 112 115, .mul 90 52, .add 51 117, .mul 64 118, .sub 27 90, .mul 120 36, .sub 119 121, .mul 52 91, .mul 123 96, .add 124 91, .mul 95 122, .add 125 126, .mul 15 11, .sub 128 27]

noncomputable def out2 : List Nat := [116, 127, 129]

/-- register map, 16 bits per entry -/
noncomputable def mp : Nat := 0x81001b0080007f007e007d007c007b007a0079007800770076007500740073007200710070006f006e006d006c006b006a0069006800670066006500640063006200610060005f005e005d005c005b005a0059005800570056005500540053005200510050004f004e004d004c004b004a0049004800470046004500440043004200410040003f003e003d003c003b003a0039003800370036003500340033003200310030002f002e002d002c002b002a0029002800270026002500240023002200210020001f001e001d001c001b001a0019001800170016001500140013001200110010000f000e000d000c000b000a0009000800070006000500040003000200010000

end PKW.U_ln.RUJ
