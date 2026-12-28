import EJ1GC.ViaV1
import EJ1GJ.P0.F0185
import EJ1GJ.P0.F0217
import EJ1GJ.P0.NcC0004
import EJ1GJ.P0.NcC0005
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
/-! EJ1GJ.P0.NcV0000 (endJunc1, emitF.py; INPUT 33b, region A1, GROUP C round S(0;2,3), JOIN): 1 contacts through a third cell.  Standard axioms only. -/
namespace EJ1GJ.P0
open EJ1GC.RG EJ1GC.CW EJ1GC.CN EJ1GC.SL EJ1GC.TB EJ1GC.CF EJ1GC.CB EJ1ESC.Contact
theorem C19035_20215 : ∃ w, ComW w K19035.it.Z K20215.it.Z := viaW (K := K20237.it) (comS C20237_19035) C20237_20215 K19035.ck.ok K20237.ck.ok ⟨31, 15, 62, 64⟩ (by decide +kernel)
end EJ1GJ.P0
