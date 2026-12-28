import SlotA1.F5C48.T44i1j3D
import SlotA1.F5C48.T44i1j3C0
import SlotA1.F5C48.T44i1j3C1
import SlotA1.F5C48.T44i1j3C2
import SlotA1.F5C48.T44i1j3C3
import SlotA1.F5C48.T44i1j3C4
import SlotA1.F5C48.T44i1j3C5
import SlotA1.F5C48.T44i1j3C6
import SlotA1.F5C48.T44i1j3C7
import SlotA1.F5C48.T44i1j3C8
import SlotA1.F5C48.T44i1j3C9
import SlotA1.F5C48.T44i1j3C10
import SlotA1.F5C48.T44i1j3C11
import SlotA1.F5C48.T44i1j3C12
import SlotA1.F5C48.T44i1j3C13
import SlotA1.F5C48.T44i1j3C14
import SlotA1.F5C48.T44i1j3C15
import SlotA1.F5C48.T44i1j3C16
import SlotA1.F5C48.T44i1j3C17
import SlotA1.F5C48.T44i1j3C18
import SlotA1.F5C48.T44i1j3B
import SlotA1.FahF5All

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace SlotA1.F5C48.T44i1j3

open HA1.GK HA1.GK.ACR

theorem pieces_ok : L.all f5PieceOK = true := SlotA1.F5.all_append_of l0_ok (SlotA1.F5.all_append_of l1_ok (SlotA1.F5.all_append_of l2_ok (SlotA1.F5.all_append_of l3_ok (SlotA1.F5.all_append_of l4_ok (SlotA1.F5.all_append_of l5_ok (SlotA1.F5.all_append_of l6_ok (SlotA1.F5.all_append_of l7_ok (SlotA1.F5.all_append_of l8_ok (SlotA1.F5.all_append_of l9_ok (SlotA1.F5.all_append_of l10_ok (SlotA1.F5.all_append_of l11_ok (SlotA1.F5.all_append_of l12_ok (SlotA1.F5.all_append_of l13_ok (SlotA1.F5.all_append_of l14_ok (SlotA1.F5.all_append_of l15_ok (SlotA1.F5.all_append_of l16_ok (SlotA1.F5.all_append_of l17_ok (l18_ok))))))))))))))))))

/-- the F part of `G6Data.BaseOK` for base (44, 1, 3) -/
theorem f_ok : L.all f5PieceOK = true ∧ fBaseTreeOK L Rp (rootPcG 44 1 3) rootH4 roots = true ∧
    fRadOK Rp (rootPcG 44 1 3) rootH4 = true ∧ ∀ b < 8, fSheetOK L b (K b) Rp = true :=
  ⟨pieces_ok, tree_ok, rad_ok, fun b hb => allB_spec 8 _ sheets_ok b hb⟩

end SlotA1.F5C48.T44i1j3

#print axioms SlotA1.F5C48.T44i1j3.f_ok
