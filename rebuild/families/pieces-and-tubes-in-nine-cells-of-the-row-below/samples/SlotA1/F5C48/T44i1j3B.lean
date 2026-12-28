import SlotA1.F5C48.T44i1j3D

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace SlotA1.F5C48.T44i1j3

open HA1.GK HA1.GK.ACR

theorem tree_ok : fBaseTreeOK L Rp (rootPcG 44 1 3) rootH4 roots = true := by decide +kernel

theorem rad_ok : fRadOK Rp (rootPcG 44 1 3) rootH4 = true := by decide +kernel

theorem sheets_ok : allB 8 (fun b => fSheetOK L b (K b) Rp) = true := by decide +kernel

end SlotA1.F5C48.T44i1j3

#print axioms SlotA1.F5C48.T44i1j3.tree_ok
#print axioms SlotA1.F5C48.T44i1j3.rad_ok
#print axioms SlotA1.F5C48.T44i1j3.sheets_ok
