import K40J.FrameV2
import K40Asm.KnowV3
import HGM40C.mp6_58_36_16
import HGM40C.mp6_58_36_17
import HGM40C.mp6_58_37_16
import HGM40C.mp6_58_37_17
import HGM40C.mp6_59_36_16
import HGM40C.mp6_59_36_17
import HGM40C.mp6_59_37_16
import HGM40C.mp6_59_37_17
import K40C21.mp6_58_36_0
import K40C21.mp6_58_36_1
import K40C21.mp6_58_37_0
import K40C21.mp6_58_37_1
import K40C21.mp6_59_36_0
import K40C21.mp6_59_37_0
import K40C21.mp6_59_37_1
import K40C21.mp_29_18_1
import K40C21.mp_29_18_2
import K40C5.mp6_58_36_10
import K40C5.mp6_58_36_11
import K40C5.mp6_58_36_12
import K40C5.mp6_58_36_13
import K40C5.mp6_58_36_14
import K40C5.mp6_58_37_10
import K40C5.mp6_58_37_11
import K40C5.mp6_58_37_12
import K40C5.mp6_58_37_13
import K40C5.mp6_58_37_14
import K40C5.mp6_59_36_1
import K40C5.mp6_59_36_10
import K40C5.mp6_59_36_11
import K40C5.mp6_59_36_12
import K40C5.mp6_59_36_13
import K40C5.mp6_59_36_14
import K40C5.mp6_59_36_15
import K40C5.mp6_59_37_10
import K40C5.mp6_59_37_11
import K40C5.mp6_59_37_12
import K40C5.mp6_59_37_13
import K40C5.mp6_59_37_14
import K40C5.mp6_59_37_15
import K40C5.mp7_116_72_30
import K40C5.mp7_116_72_31
import K40C5.mp7_116_73_30
import K40C5.mp7_116_73_31
import K40C5.mp7_116_74_30
import K40C5.mp7_116_74_31
import K40C5.mp7_116_75_30
import K40C5.mp7_116_75_31
import K40C5.mp7_117_72_30
import K40C5.mp7_117_72_31
import K40C5.mp7_117_73_30
import K40C5.mp7_117_73_31
import K40C5.mp7_117_74_30
import K40C5.mp7_117_74_31
import K40C5.mp7_117_75_30
import K40C5.mp7_117_75_31
import K40C5.mp_29_18_3
import K40C5.mp_29_18_4
set_option autoImplicit false
set_option maxRecDepth 1000000
/-! finished cells of the row `i = 29`, pattern `mp` (asm_join_v6.py) -/
namespace K40Asm.L1.mp_29_70
open K40J K40W K40W.Flt K40Asm
/-- boxes that ask for the spot -/
def spotL : List MBox := [⟨6, 59, 6, 36, 6, 1⟩]
theorem c_18_0 (hS : Spots false true spotL) : CellN 5 false true 29 18 0 := (CellN.halve8 K40C21.mp6_58_36_0.cell_free K40C21.mp6_58_36_1.cell_free K40C21.mp6_58_37_0.cell_free K40C21.mp6_58_37_1.cell_free K40C21.mp6_59_36_0.cell_free (K40C5.mp6_59_36_1.cellE (knowE_sp hS 0 rfl)) K40C21.mp6_59_37_0.cell_free K40C21.mp6_59_37_1.cell_free)
theorem c_18_1 : CellN 5 false true 29 18 1 := K40C21.mp_29_18_1.cell_free
theorem c_18_2 : CellN 5 false true 29 18 2 := K40C21.mp_29_18_2.cell_free
theorem c_18_3 : CellN 5 false true 29 18 3 := K40C5.mp_29_18_3.cell_free
theorem c_18_4 : CellN 5 false true 29 18 4 := K40C5.mp_29_18_4.cell_free
theorem c_18_5 : CellN 5 false true 29 18 5 := (CellN.halve8 K40C5.mp6_58_36_10.cell_free K40C5.mp6_58_36_11.cell_free K40C5.mp6_58_37_10.cell_free K40C5.mp6_58_37_11.cell_free K40C5.mp6_59_36_10.cell_free K40C5.mp6_59_36_11.cell_free K40C5.mp6_59_37_10.cell_free K40C5.mp6_59_37_11.cell_free)
theorem c_18_6 : CellN 5 false true 29 18 6 := (CellN.halve8 K40C5.mp6_58_36_12.cell_free K40C5.mp6_58_36_13.cell_free K40C5.mp6_58_37_12.cell_free K40C5.mp6_58_37_13.cell_free K40C5.mp6_59_36_12.cell_free K40C5.mp6_59_36_13.cell_free K40C5.mp6_59_37_12.cell_free K40C5.mp6_59_37_13.cell_free)
theorem c_18_7 : CellN 5 false true 29 18 7 := (CellN.halve8 K40C5.mp6_58_36_14.cell_free (CellN.halve8 K40C5.mp7_116_72_30.cell_free K40C5.mp7_116_72_31.cell_free K40C5.mp7_116_73_30.cell_free K40C5.mp7_116_73_31.cell_free K40C5.mp7_117_72_30.cell_free K40C5.mp7_117_72_31.cell_free K40C5.mp7_117_73_30.cell_free K40C5.mp7_117_73_31.cell_free) K40C5.mp6_58_37_14.cell_free (CellN.halve8 K40C5.mp7_116_74_30.cell_free K40C5.mp7_116_74_31.cell_free K40C5.mp7_116_75_30.cell_free K40C5.mp7_116_75_31.cell_free K40C5.mp7_117_74_30.cell_free K40C5.mp7_117_74_31.cell_free K40C5.mp7_117_75_30.cell_free K40C5.mp7_117_75_31.cell_free) K40C5.mp6_59_36_14.cell_free K40C5.mp6_59_36_15.cell_free K40C5.mp6_59_37_14.cell_free K40C5.mp6_59_37_15.cell_free)
theorem c_18_8 : CellN 5 false true 29 18 8 := (CellN.halve8 HGM40.C.mp6_58_36_16.cell_free HGM40.C.mp6_58_36_17.cell_free HGM40.C.mp6_58_37_16.cell_free HGM40.C.mp6_58_37_17.cell_free HGM40.C.mp6_59_36_16.cell_free HGM40.C.mp6_59_36_17.cell_free HGM40.C.mp6_59_37_16.cell_free HGM40.C.mp6_59_37_17.cell_free)
end K40Asm.L1.mp_29_70
