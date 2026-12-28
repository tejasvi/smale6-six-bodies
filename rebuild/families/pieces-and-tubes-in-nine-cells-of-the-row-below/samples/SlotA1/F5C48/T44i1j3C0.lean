import SlotA1.F5C48.T44i1j3D
import SlotA1.FahF5All
import SPSP4.SlotKV1

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace SlotA1.F5C48.T44i1j3

open HA1.GK HA1.GK.ACR

theorem ok_0 : f5PieceOK r0 = true := SPSP4.SlotK.f5PieceOK_of_K (by decide +kernel)
theorem ok_1 : f5PieceOK r1 = true := SPSP4.SlotK.f5PieceOK_of_K (by decide +kernel)
theorem ok_2 : f5PieceOK r2 = true := SPSP4.SlotK.f5PieceOK_of_K (by decide +kernel)
theorem ok_3 : f5PieceOK r3 = true := SPSP4.SlotK.f5PieceOK_of_K (by decide +kernel)
theorem ok_4 : f5PieceOK r4 = true := SPSP4.SlotK.f5PieceOK_of_K (by decide +kernel)
theorem ok_5 : f5PieceOK r5 = true := SPSP4.SlotK.f5PieceOK_of_K (by decide +kernel)
theorem ok_6 : f5PieceOK r6 = true := SPSP4.SlotK.f5PieceOK_of_K (by decide +kernel)
theorem ok_7 : f5PieceOK r7 = true := SPSP4.SlotK.f5PieceOK_of_K (by decide +kernel)
theorem ok_8 : f5PieceOK r8 = true := SPSP4.SlotK.f5PieceOK_of_K (by decide +kernel)
theorem ok_9 : f5PieceOK r9 = true := SPSP4.SlotK.f5PieceOK_of_K (by decide +kernel)

theorem l0_ok : L0.all f5PieceOK = true := SlotA1.F5.all_cons_of ok_0 (SlotA1.F5.all_cons_of ok_1 (SlotA1.F5.all_cons_of ok_2 (SlotA1.F5.all_cons_of ok_3 (SlotA1.F5.all_cons_of ok_4 (SlotA1.F5.all_cons_of ok_5 (SlotA1.F5.all_cons_of ok_6 (SlotA1.F5.all_cons_of ok_7 (SlotA1.F5.all_cons_of ok_8 (SlotA1.F5.all_cons_of ok_9 (SlotA1.F5.all_nil_of _))))))))))

end SlotA1.F5C48.T44i1j3
